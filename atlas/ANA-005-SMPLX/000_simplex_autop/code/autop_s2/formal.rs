//! S3 coverage adapter, not a proof of the Rust parser or compiler.
//!
//! Emits a bounded, nameless expression for the independent Lean core. Named
//! acyclic calls expand to explicit argument bindings. Unsupported shapes are
//! reported; this API never changes ordinary S2 execution or issues observations.
use crate::{
    syntax::Expr,
    types::{Kind, Module, Ty},
    value, Meter, MAX_BYTES, MAX_STEPS,
};
use serde::Serialize;
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, rc::Rc};

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct CoverageGap {
    pub reason: String,
}
type Result<T> = std::result::Result<T, CoverageGap>;
fn gap(s: impl Into<String>) -> CoverageGap {
    CoverageGap { reason: s.into() }
}

#[derive(Debug, Clone, Serialize)]
pub struct CoreExport {
    pub source_sha256: String,
    pub entry: String,
    pub expression: Json,
    pub adapter_nodes: usize,
    pub adapter_bytes_charged: usize,
}
impl CoreExport {
    pub fn request(&self, eval_fuel: u64) -> Json {
        json!({"expr": self.expression, "check_fuel": 512, "eval_fuel": eval_fuel})
    }
}

#[derive(Clone)]
struct Binding {
    name: Option<String>,
    ty: Ty,
}
type Scope = Vec<Binding>;
struct Exporter<'a> {
    module: &'a Module,
    nodes: usize,
    bytes: usize,
    calls: Vec<String>,
}

fn scalar(t: &Ty) -> Result<Json> {
    Ok(match &**t {
        Kind::Bool => json!(["bool"]),
        Kind::Nat => json!(["nat"]),
        Kind::Bits => json!(["bits"]),
        Kind::Mask => json!(["mask"]),
        Kind::Id(n) => json!(["id", n]),
        Kind::Enum(n, ms) => json!(["enum", n, ms]),
        _ => {
            return Err(gap(
                "outside S3 flat core: a row field or key is not scalar",
            ))
        }
    })
}
fn row_type(t: &Ty) -> Result<Json> {
    let Kind::Record {
        name,
        entity,
        fields,
    } = &**t
    else {
        return Err(gap("outside S3 flat core: expected a row"));
    };
    let fields = fields
        .iter()
        .map(|(n, t)| Ok(json!([n, scalar(t)?])))
        .collect::<Result<Vec<_>>>()?;
    Ok(json!({"entity": if *entity { name.as_ref() } else { None }, "fields":fields}))
}
fn covered(t: &Ty) -> Result<()> {
    match &**t {
        Kind::Record { .. } => {
            row_type(t)?;
        }
        Kind::Rel(r, _) | Kind::Option(r) => {
            row_type(r)?;
        }
        _ => {
            scalar(t)?;
        }
    }
    Ok(())
}
fn head(t: &Ty) -> Result<Ty> {
    t.row().map_err(|e| gap(e.reason))
}
fn field(t: &Ty, name: &str) -> Result<(usize, Ty)> {
    let fields = t.fields().map_err(|e| gap(e.reason))?;
    fields
        .iter()
        .enumerate()
        .find(|(_, (n, _))| n.as_str() == name)
        .map(|(i, (_, t))| (i, t.clone()))
        .ok_or_else(|| gap("missing core field"))
}
fn bind(scope: &Scope, name: Option<String>, ty: Ty) -> Scope {
    let mut next = scope.clone();
    next.insert(0, Binding { name, ty });
    next
}

impl Exporter<'_> {
    fn emit(&mut self, value: Json) -> Result<Json> {
        self.nodes += 1;
        // Count serialized subtrees conservatively, including repeated schemas
        // and copied metadata. Earlier children are already bounded before a
        // larger parent is assembled; no unbounded post-allocation check.
        self.bytes = self
            .bytes
            .checked_add(value.to_string().len())
            .ok_or_else(|| gap("core export byte limit"))?;
        if self.nodes > 32_768 || self.bytes > MAX_BYTES {
            return Err(gap("core export expansion limit"));
        }
        Ok(value)
    }
    fn op(&mut self, p: Json, args: Vec<Json>) -> Result<Json> {
        self.emit(json!(["app", p, args]))
    }
    fn guard(&mut self, e: Json, t: &Ty) -> Result<Json> {
        covered(t)?;
        if let Kind::Rel(row, keys) = &**t {
            if !keys.is_empty() {
                let indices = keys
                    .iter()
                    .map(|k| field(row, k).map(|(i, _)| i))
                    .collect::<Result<Vec<_>>>()?;
                return self.op(json!(["key", indices]), vec![e]);
            }
        }
        Ok(e)
    }
    fn input(&mut self, t: &Ty, j: &Json) -> Result<Json> {
        covered(t)?;
        let e = match &**t {
            Kind::Record { fields, .. } => {
                let obj = j
                    .as_object()
                    .ok_or_else(|| gap("input row must be an object"))?;
                if obj.len() != fields.len() {
                    return Err(gap("input row heading mismatch"));
                }
                let mut values = vec![];
                for (name, ty) in fields {
                    values.push(
                        self.input(
                            ty,
                            obj.get(name)
                                .ok_or_else(|| gap("input row field missing"))?,
                        )?,
                    );
                }
                self.op(json!(["record", row_type(t)?]), values)?
            }
            Kind::Rel(row, _) => {
                let rows = j
                    .as_array()
                    .ok_or_else(|| gap("input relation must be an array"))?;
                if rows.len() > crate::MAX_ROWS {
                    return Err(gap("input relation row limit"));
                }
                let mut values = vec![];
                for r in rows {
                    values.push(self.input(row, r)?);
                }
                self.op(json!(["set", row_type(row)?]), values)?
            }
            Kind::Option(row) => {
                let obj = j
                    .as_object()
                    .ok_or_else(|| gap("input option must be an object"))?;
                if obj.len() != 1 {
                    return Err(gap("input option must have one tag"));
                }
                if obj.get("none") == Some(&Json::Bool(true)) {
                    self.op(json!(["none", row_type(row)?]), vec![])?
                } else if let Some(v) = obj.get("some") {
                    let v = self.input(row, v)?;
                    self.op(json!(["some"]), vec![v])?
                } else {
                    return Err(gap("invalid option tag"));
                }
            }
            Kind::Bool => {
                let b = j.as_bool().ok_or_else(|| gap("input Bool required"))?;
                self.emit(json!(["lit", scalar(t)?, u8::from(b)]))?
            }
            Kind::Enum(_, ms) => {
                let s = j
                    .as_str()
                    .ok_or_else(|| gap("input enum member required"))?;
                let n = ms
                    .iter()
                    .position(|x| x == s)
                    .ok_or_else(|| gap("unknown input enum member"))?;
                self.emit(json!(["lit", scalar(t)?, n]))?
            }
            _ => {
                let n = j
                    .as_u64()
                    .ok_or_else(|| gap("input unsigned integer required"))?;
                self.emit(json!(["lit", scalar(t)?, n]))?
            }
        };
        self.guard(e, t)
    }
    fn function(
        &mut self,
        name: &str,
        args: &[Expr],
        scope: &Scope,
        depth: usize,
    ) -> Result<(Json, Ty)> {
        if self.calls.iter().any(|n| n == name) || self.calls.len() >= crate::MAX_DEPTH {
            return Err(gap("core call expansion depth"));
        }
        let f = self
            .module
            .functions
            .get(name)
            .ok_or_else(|| gap("unknown core function"))?
            .clone();
        let sig = self.module.signatures[name].clone();
        if sig.effects.is_some() {
            return Err(gap("outside S3 pure core: action call"));
        }
        if args.len() != sig.params.len() {
            return Err(gap("core call arity"));
        }
        covered(&sig.output)?;
        let mut incoming = scope.clone();
        let mut values = vec![];
        for (arg, (_, t)) in args.iter().zip(&sig.params) {
            let (e, _) = self.expr(arg, &incoming, depth + 1)?;
            values.push(self.guard(e, t)?);
            incoming = bind(&incoming, None, t.clone());
        }
        // An argument may call the same function without recursion in its
        // body (f(f(x))). Track active bodies only after arguments expand.
        self.calls.push(name.to_owned());
        let mut body_scope: Scope = scope
            .iter()
            .map(|b| Binding {
                name: None,
                ty: b.ty.clone(),
            })
            .collect();
        for (n, t) in &sig.params {
            body_scope = bind(&body_scope, Some(n.clone()), t.clone());
        }
        let (body, _) = self.expr(&f.body, &body_scope, depth + 1)?;
        let mut body = self.guard(body, &sig.output)?;
        for e in values.into_iter().rev() {
            body = self.emit(json!(["bind", e, body]))?;
        }
        self.calls.pop();
        Ok((body, sig.output))
    }
    fn expr(&mut self, e: &Expr, scope: &Scope, depth: usize) -> Result<(Json, Ty)> {
        if depth > 128 {
            return Err(gap("core expression expansion depth"));
        }
        let nat = Rc::new(Kind::Nat);
        let boolean = Rc::new(Kind::Bool);
        let (value, t) = match e {
            Expr::Nat(n) => (self.emit(json!(["lit", ["nat"], n]))?, nat),
            Expr::Bool(b) => (self.emit(json!(["lit", ["bool"], u8::from(*b)]))?, boolean),
            Expr::Var(n) => {
                let (i, b) = scope
                    .iter()
                    .enumerate()
                    .find(|(_, b)| b.name.as_ref() == Some(n))
                    .ok_or_else(|| gap("unbound core variable"))?;
                covered(&b.ty)?;
                (self.emit(json!(["var", i]))?, b.ty.clone())
            }
            Expr::Enum(n, i) => {
                let t = self.module.types[n].clone();
                (self.emit(json!(["lit", scalar(&t)?, i]))?, t)
            }
            Expr::Record(name, fields) => {
                let mut values = vec![];
                let mut types = BTreeMap::new();
                for (n, e) in fields {
                    let (v, t) = self.expr(e, scope, depth + 1)?;
                    scalar(&t)?;
                    values.push(v);
                    types.insert(n.clone(), t);
                }
                let t = if let Some(n) = name {
                    self.module.types[n].clone()
                } else {
                    Rc::new(Kind::Record {
                        name: None,
                        entity: false,
                        fields: types,
                    })
                };
                (self.op(json!(["record", row_type(&t)?]), values)?, t)
            }
            Expr::Set(ty, rows) => {
                let row = self.module.ty(ty).map_err(|e| gap(e.reason))?;
                let mut values = vec![];
                for r in rows {
                    values.push(self.expr(r, scope, depth + 1)?.0);
                }
                (
                    self.op(json!(["set", row_type(&row)?]), values)?,
                    Rc::new(Kind::Rel(row, vec![])),
                )
            }
            Expr::None(ty) => {
                let row = self.module.ty(ty).map_err(|e| gap(e.reason))?;
                (
                    self.op(json!(["none", row_type(&row)?]), vec![])?,
                    Rc::new(Kind::Option(row)),
                )
            }
            Expr::Field(e, n) => {
                let (v, t) = self.expr(e, scope, depth + 1)?;
                let (i, out) = field(&t, n)?;
                (self.op(json!(["field", i]), vec![v])?, out)
            }
            Expr::Unary(e) => {
                let (v, _) = self.expr(e, scope, depth + 1)?;
                (self.op(json!(["not"]), vec![v])?, boolean)
            }
            Expr::Binary(op, a, b) => {
                let (a, ta) = self.expr(a, scope, depth + 1)?;
                let (b, _) = self.expr(b, scope, depth + 1)?;
                if op == "&&" || op == "||" {
                    (
                        self.emit(json!([if op == "&&" { "and" } else { "or" }, a, b]))?,
                        boolean,
                    )
                } else {
                    let p = match op.as_str() {
                        "+" => "add",
                        "-" => "sub",
                        "*" => "mul",
                        "==" => "eq",
                        "!=" => "ne",
                        "<" => "lt",
                        "<=" => "le",
                        ">" => "gt",
                        ">=" => "ge",
                        _ => return Err(gap("unsupported core operator")),
                    };
                    let t = if matches!(op.as_str(), "+" | "-" | "*") {
                        ta
                    } else {
                        boolean
                    };
                    (self.op(json!([p]), vec![a, b])?, t)
                }
            }
            Expr::If(c, a, b) => {
                let (c, _) = self.expr(c, scope, depth + 1)?;
                let (a, t) = self.expr(a, scope, depth + 1)?;
                let (b, _) = self.expr(b, scope, depth + 1)?;
                (self.emit(json!(["if", c, a, b]))?, t)
            }
            Expr::Let(n, a, b) => {
                let (a, t) = self.expr(a, scope, depth + 1)?;
                let (b, t) = self.expr(b, &bind(scope, Some(n.clone()), t), depth + 1)?;
                (self.emit(json!(["bind", a, b]))?, t)
            }
            Expr::Call(n, args) if self.module.functions.contains_key(n) => {
                self.function(n, args, scope, depth + 1)?
            }
            Expr::Call(n, args) => {
                let mut values = vec![];
                let mut types = vec![];
                for a in args {
                    let (v, t) = self.expr(a, scope, depth + 1)?;
                    values.push(v);
                    types.push(t);
                }
                let (p, t) = match n.as_str() {
                    "bits4" => (json!(["cast", ["bits"]]), Rc::new(Kind::Bits)),
                    "edges" => (json!(["cast", ["mask"]]), Rc::new(Kind::Mask)),
                    "some" => {
                        row_type(&types[0])?;
                        (json!(["some"]), Rc::new(Kind::Option(types[0].clone())))
                    }
                    "is_some" => (json!(["is_some"]), boolean),
                    "unwrap_or" => (json!(["unwrap"]), types[1].clone()),
                    "union" => (
                        json!(["union"]),
                        Rc::new(Kind::Rel(head(&types[0])?, vec![])),
                    ),
                    "count" => (json!(["count"]), nat),
                    "allows" => (json!(["allows"]), boolean),
                    _ if n.starts_with("id<") => {
                        let name = &n[3..n.len() - 1];
                        (
                            json!(["cast", ["id", name]]),
                            Rc::new(Kind::Id(name.into())),
                        )
                    }
                    _ => return Err(gap("outside S3 core: unsupported builtin")),
                };
                (self.op(p, values)?, t)
            }
            Expr::Query {
                alias,
                source,
                join,
                predicate,
                select,
            } => {
                let (source, t) = self.expr(source, scope, depth + 1)?;
                let mut inner = bind(scope, Some(alias.clone()), head(&t)?);
                let mut right = None;
                let mut on = None;
                if let Some((alias, r, p)) = join {
                    let (r, t) = self.expr(r, scope, depth + 1)?;
                    inner = bind(&inner, Some(alias.clone()), head(&t)?);
                    right = Some(r);
                    on = Some(self.expr(p, &inner, depth + 1)?.0);
                }
                let pred = if let Some(p) = predicate {
                    self.expr(p, &inner, depth + 1)?.0
                } else {
                    self.emit(json!(["lit", ["bool"], 1]))?
                };
                let pred = if let Some(on) = on {
                    self.emit(json!(["and", on, pred]))?
                } else {
                    pred
                };
                let (select, t) = self.expr(select, &inner, depth + 1)?;
                row_type(&t)?;
                let e = if let Some(right) = right {
                    json!(["join", source, right, pred, select])
                } else {
                    json!(["query", source, pred, select])
                };
                (self.emit(e)?, Rc::new(Kind::Rel(t, vec![])))
            }
            Expr::Aggregate {
                kind,
                alias,
                source,
                keys,
            } => {
                let (source, t) = self.expr(source, scope, depth + 1)?;
                let row = head(&t)?;
                let inner = bind(scope, Some(alias.clone()), row.clone());
                let mut values = vec![];
                for key in keys {
                    let (v, t) = self.expr(key, &inner, depth + 1)?;
                    scalar(&t)?;
                    values.push(v);
                }
                if kind == "sum" {
                    (self.emit(json!(["sum", source, values.remove(0)]))?, nat)
                } else {
                    (
                        self.emit(json!(["minimum", source, values]))?,
                        Rc::new(Kind::Option(row)),
                    )
                }
            }
            Expr::Method(..) => return Err(gap("unlowered receiver in compiled module")),
        };
        covered(&t)?;
        Ok((value, t))
    }
    fn entry(&mut self, entry: &str, input: &Json, preparation: Option<usize>) -> Result<Json> {
        let sig = self
            .module
            .signatures
            .get(entry)
            .ok_or_else(|| gap("unknown entry"))?
            .clone();
        if preparation.is_none() && sig.effects.is_some() {
            return Err(gap("action requires export_preparation"));
        }
        let f = self.module.functions[entry].clone();
        let obj = input
            .as_object()
            .ok_or_else(|| gap("parameter object required"))?;
        let public: Vec<_> = sig
            .params
            .iter()
            .filter(|(_, t)| !matches!(&**t, Kind::Cap))
            .collect();
        if obj.len() != public.len() {
            return Err(gap("exact public parameters required"));
        }
        let mut scope = vec![];
        let mut values = vec![];
        for (name, t) in public {
            values.push(
                self.input(
                    t,
                    obj.get(name)
                        .ok_or_else(|| gap("missing public parameter"))?,
                )?,
            );
            scope = bind(&scope, Some(name.clone()), t.clone());
        }
        let body = if let Some(i) = preparation {
            let Expr::Call(n, args) = &f.body else {
                return Err(gap("terminal C5 action required"));
            };
            if n != "$c5" || sig.effects.is_none() {
                return Err(gap("terminal C5 action required"));
            }
            args.get(i).ok_or_else(|| gap("C5 argument missing"))?
        } else {
            &f.body
        };
        let (mut out, _) = self.expr(body, &scope, 0)?;
        if preparation.is_none() {
            out = self.guard(out, &sig.output)?;
        }
        for e in values.into_iter().rev() {
            out = self.emit(json!(["bind", e, out]))?;
        }
        Ok(out)
    }
}

fn export(
    module: &Module,
    entry: &str,
    input_json: &str,
    preparation: Option<usize>,
) -> Result<CoreExport> {
    let mut meter = Meter::new(MAX_STEPS).map_err(|e| gap(e.reason))?;
    let input = value::read_json(input_json, &mut meter).map_err(|e| gap(e.reason))?;
    let mut adapter = Exporter {
        module,
        nodes: 0,
        bytes: 0,
        calls: vec![],
    };
    let expression = adapter.entry(entry, &input, preparation)?;
    Ok(CoreExport {
        source_sha256: module.source_sha256().into(),
        entry: entry.into(),
        expression,
        adapter_nodes: adapter.nodes,
        adapter_bytes_charged: adapter.bytes,
    })
}
pub fn export_entry(module: &Module, entry: &str, input_json: &str) -> Result<CoreExport> {
    export(module, entry, input_json, None)
}

/// Pure preparation only: no capability, hidden bit, reading, or S1 execution.
pub fn export_preparation(
    module: &Module,
    entry: &str,
    input_json: &str,
) -> Result<[CoreExport; 3]> {
    Ok([
        export(module, entry, input_json, Some(0))?,
        export(module, entry, input_json, Some(1))?,
        export(module, entry, input_json, Some(3))?,
    ])
}
