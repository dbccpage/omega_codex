use crate::{syntax::*, Meter, Problem, Result, MAX_DEPTH, MAX_NODES, MAX_STEPS};
use std::{
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

pub(crate) type Ty = Rc<Kind>;
#[derive(Clone, Debug)]
pub(crate) enum Kind {
    Bool,
    Nat,
    Bits,
    Mask,
    Id(String),
    Enum(String, Vec<String>),
    Record {
        name: Option<String>,
        entity: bool,
        fields: BTreeMap<String, Ty>,
    },
    Rel(Ty, Vec<String>),
    Option(Ty),
    Cap,
    Outcome,
}
impl Kind {
    pub fn fields(&self) -> Result<&BTreeMap<String, Ty>> {
        if let Self::Record { fields, .. } = self {
            Ok(fields)
        } else {
            Err(Problem::compile("expected record heading"))
        }
    }
    pub fn row(&self) -> Result<Ty> {
        if let Self::Rel(t, _) = self {
            Ok(t.clone())
        } else {
            Err(Problem::compile("expected relation"))
        }
    }
}
pub(crate) fn compatible(a: &Ty, b: &Ty, m: &mut Meter) -> Result<bool> {
    m.charge(1)?;
    Ok(match (&**a, &**b) {
        (Kind::Bool, Kind::Bool)
        | (Kind::Nat, Kind::Nat)
        | (Kind::Bits, Kind::Bits)
        | (Kind::Mask, Kind::Mask)
        | (Kind::Cap, Kind::Cap)
        | (Kind::Outcome, Kind::Outcome) => true,
        (Kind::Id(a), Kind::Id(b)) | (Kind::Enum(a, _), Kind::Enum(b, _)) => a == b,
        (Kind::Option(a), Kind::Option(b)) | (Kind::Rel(a, _), Kind::Rel(b, _)) => {
            compatible(a, b, m)?
        }
        (
            Kind::Record {
                name: an,
                entity: ae,
                fields: af,
            },
            Kind::Record {
                name: bn,
                entity: be,
                fields: bf,
            },
        ) => {
            if ae != be || (*ae && an != bn) || af.len() != bf.len() {
                false
            } else {
                let mut ok = true;
                for (k, a) in af {
                    if let Some(b) = bf.get(k) {
                        ok &= compatible(a, b, m)?;
                    } else {
                        ok = false;
                    }
                }
                ok
            }
        }
        _ => false,
    })
}
pub(crate) fn require(a: &Ty, b: &Ty, m: &mut Meter) -> Result<()> {
    if compatible(a, b, m)? {
        Ok(())
    } else {
        Err(Problem::compile("incompatible types or headings"))
    }
}
fn pure(t: &Ty, m: &mut Meter) -> Result<bool> {
    m.charge(1)?;
    Ok(match &**t {
        Kind::Cap | Kind::Outcome => false,
        Kind::Option(t) | Kind::Rel(t, _) => pure(t, m)?,
        Kind::Record { fields, .. } => {
            for t in fields.values() {
                if !pure(t, m)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => true,
    })
}
fn schema_size(t: &Ty, depth: usize, m: &mut Meter) -> Result<u64> {
    m.charge(1)?;
    if depth >= MAX_DEPTH {
        return Err(Problem::compile("type nesting limit"));
    }
    let mut size = 1;
    match &**t {
        Kind::Option(t) | Kind::Rel(t, _) => size += schema_size(t, depth + 1, m)?,
        Kind::Record { fields, .. } => {
            for t in fields.values() {
                size += schema_size(t, depth + 1, m)?;
                if size > MAX_NODES {
                    return Err(Problem::compile("expanded schema limit"));
                }
            }
        }
        _ => (),
    }
    if size > MAX_NODES {
        return Err(Problem::compile("expanded schema limit"));
    }
    Ok(size)
}
struct Resolver<'a> {
    decls: &'a BTreeMap<String, TypeDecl>,
    cache: BTreeMap<String, Ty>,
    active: BTreeSet<String>,
}
impl Resolver<'_> {
    fn resolve(&mut self, t: &TypeExpr, depth: usize, m: &mut Meter) -> Result<Ty> {
        m.charge(1)?;
        if depth >= MAX_DEPTH {
            return Err(Problem::compile("type dependency depth limit"));
        }
        let TypeExpr(n, arg) = t;
        if let Some(a) = arg {
            return match n.as_str() {
                "Id" => {
                    if a.1.is_some()
                        || !matches!(
                            self.decls.get(&a.0),
                            Some(TypeDecl::Record { entity: true, .. })
                        )
                    {
                        return Err(Problem::compile("Id requires an entity name"));
                    }
                    Ok(Rc::new(Kind::Id(a.0.clone())))
                }
                "Option" | "Relation" => {
                    let t = self.resolve(a, depth + 1, m)?;
                    if !pure(&t, m)? {
                        return Err(Problem::compile("capability cannot occur inside a value"));
                    }
                    if n == "Relation" {
                        t.fields()?;
                        Ok(Rc::new(Kind::Rel(t, vec![])))
                    } else {
                        Ok(Rc::new(Kind::Option(t)))
                    }
                }
                _ => Err(Problem::compile("unknown type constructor")),
            };
        }
        if n == "BoardId" {
            return self.resolve(
                &TypeExpr("Id".into(), Some(Box::new(TypeExpr("Board".into(), None)))),
                depth,
                m,
            );
        }
        if let Some(t) = self.cache.get(n) {
            return Ok(t.clone());
        }
        if !self.active.insert(n.clone()) {
            return Err(Problem::compile("recursive type declaration"));
        }
        let decl = self
            .decls
            .get(n)
            .ok_or_else(|| Problem::compile(format!("unknown type {n}")))?
            .clone();
        let k = match decl {
            TypeDecl::Enum(members) => Kind::Enum(n.clone(), members),
            TypeDecl::Record { entity, fields } => {
                let mut fs = BTreeMap::new();
                for (k, t) in fields {
                    let t = self.resolve(&t, depth + 1, m)?;
                    if !pure(&t, m)? {
                        return Err(Problem::compile(
                            "record cannot contain a capability or outcome",
                        ));
                    }
                    fs.insert(k, t);
                }
                if entity {
                    if !matches!(fs.get("id").map(|x|&**x),Some(Kind::Id(e)) if e==n)
                        || !matches!(fs.get("version").map(|x| &**x), Some(Kind::Nat))
                    {
                        return Err(Problem::compile(
                            "entity requires id: Id<Self> and version: Nat64",
                        ));
                    }
                }
                Kind::Record {
                    name: Some(n.clone()),
                    entity,
                    fields: fs,
                }
            }
            TypeDecl::Relation(row, keys) => {
                let row = self.resolve(&row, depth + 1, m)?;
                let fs = row.fields()?;
                for k in &keys {
                    let t = fs
                        .get(k)
                        .ok_or_else(|| Problem::compile("unknown key field"))?;
                    if !scalar(t) {
                        return Err(Problem::compile("keys must be scalar"));
                    }
                }
                Kind::Rel(row, keys)
            }
        };
        let t = Rc::new(k);
        schema_size(&t, 0, m)?;
        self.active.remove(n);
        self.cache.insert(n.clone(), t.clone());
        Ok(t)
    }
}
pub(crate) fn scalar(t: &Ty) -> bool {
    matches!(
        &**t,
        Kind::Bool | Kind::Nat | Kind::Bits | Kind::Mask | Kind::Id(_) | Kind::Enum(..)
    )
}
#[derive(Clone, Debug)]
pub(crate) struct Signature {
    pub params: Vec<(String, Ty)>,
    pub output: Ty,
    pub effects: Option<(String, String)>,
}
pub struct Module {
    pub(crate) source_hash: String,
    pub(crate) types: BTreeMap<String, Ty>,
    pub(crate) functions: BTreeMap<String, Function>,
    pub(crate) signatures: BTreeMap<String, Signature>,
    pub(crate) compile_steps: u64,
}
impl Module {
    pub fn source_sha256(&self) -> &str {
        &self.source_hash
    }
}
struct Checker<'a, 'b> {
    resolver: &'a mut Resolver<'b>,
    sigs: &'a BTreeMap<String, Signature>,
    m: &'a mut Meter,
    calls: BTreeSet<String>,
}
type Env = BTreeMap<String, Ty>;
impl Checker<'_, '_> {
    fn infer(&mut self, e: &mut Expr, env: &Env) -> Result<Ty> {
        let t = self.infer_inner(e, env)?;
        // Inferred anonymous records and let-bound types need the same bounds
        // as declarations. Sharing a type DAG must not hide its expansion.
        schema_size(&t, 0, self.m)?;
        Ok(t)
    }
    fn infer_inner(&mut self, e: &mut Expr, env: &Env) -> Result<Ty> {
        self.m.charge(1)?;
        let boolt = Rc::new(Kind::Bool);
        let nat = Rc::new(Kind::Nat);
        match e {
            Expr::Nat(_) => Ok(nat),
            Expr::Bool(_) => Ok(boolt),
            Expr::Var(n) => {
                let t = env
                    .get(n)
                    .cloned()
                    .ok_or_else(|| Problem::compile(format!("unknown value {n}")))?;
                if !pure(&t, self.m)? {
                    return Err(Problem::compile(
                        "host effect token may appear only in the terminal action slot",
                    ));
                }
                Ok(t)
            }
            Expr::Enum(n, _) => Ok(self.resolver.cache[n].clone()),
            Expr::None(t) => {
                let t = self.resolver.resolve(t, 0, self.m)?;
                if !pure(&t, self.m)? {
                    return Err(Problem::compile("Option cannot contain an effect type"));
                }
                Ok(Rc::new(Kind::Option(t)))
            }
            Expr::Record(name, fields) => {
                let mut fs = BTreeMap::new();
                for (n, e) in fields {
                    fs.insert(n.clone(), self.infer(e, env)?);
                }
                let actual = Rc::new(Kind::Record {
                    name: None,
                    entity: false,
                    fields: fs.clone(),
                });
                if let Some(n) = name {
                    let expected = self
                        .resolver
                        .resolve(&TypeExpr(n.clone(), None), 0, self.m)?;
                    let ef = expected.fields()?;
                    if ef.len() != fs.len() {
                        return Err(Problem::compile("wrong record fields"));
                    }
                    for (k, t) in &fs {
                        require(
                            t,
                            ef.get(k)
                                .ok_or_else(|| Problem::compile("unknown record field"))?,
                            self.m,
                        )?;
                    }
                    Ok(expected)
                } else {
                    Ok(actual)
                }
            }
            Expr::Set(t, rows) => {
                let row = self.resolver.resolve(t, 0, self.m)?;
                row.fields()?;
                for e in rows {
                    let t = self.infer(e, env)?;
                    require(&t, &row, self.m)?;
                }
                Ok(Rc::new(Kind::Rel(row, vec![])))
            }
            Expr::Field(base, field) => {
                if let Expr::Var(n) = &**base {
                    if !env.contains_key(n) {
                        if let Some(t) = self.resolver.cache.get(n) {
                            if let Kind::Enum(_, ms) = &**t {
                                let i = ms
                                    .iter()
                                    .position(|x| x == field)
                                    .ok_or_else(|| Problem::compile("unknown enum member"))?;
                                let ty = t.clone();
                                *e = Expr::Enum(n.clone(), i);
                                return Ok(ty);
                            }
                        }
                    }
                }
                let t = self.infer(base, env)?;
                t.fields()?
                    .get(field)
                    .cloned()
                    .ok_or_else(|| Problem::compile("unknown record field"))
            }
            Expr::Method(base, method, args) => {
                if let Expr::Var(n) = &**base {
                    if !env.contains_key(n) {
                        let name = format!("{n}.{method}");
                        if self.sigs.contains_key(&name) {
                            *e = Expr::Call(name, std::mem::take(args));
                            return self.infer(e, env);
                        }
                    }
                }
                let t = self.infer(base, env)?;
                let name = if let Kind::Record { name: Some(n), .. } = &*t {
                    format!("{n}.{method}")
                } else {
                    return Err(Problem::compile(
                        "method receiver needs a declared record/entity type",
                    ));
                };
                let mut all = vec![(**base).clone()];
                all.append(args);
                *e = Expr::Call(name, all);
                self.infer(e, env)
            }
            Expr::Unary(a) => {
                let t = self.infer(a, env)?;
                require(&t, &boolt, self.m)?;
                Ok(boolt)
            }
            Expr::Binary(op, a, b) => {
                let a = self.infer(a, env)?;
                let b = self.infer(b, env)?;
                require(&a, &b, self.m)?;
                match op.as_str() {
                    "+" | "-" | "*" => {
                        require(&a, &nat, self.m)?;
                        Ok(nat)
                    }
                    "&&" | "||" => {
                        require(&a, &boolt, self.m)?;
                        Ok(boolt)
                    }
                    "==" | "!=" => {
                        if !pure(&a, self.m)? {
                            return Err(Problem::compile("effects are not comparable"));
                        }
                        Ok(boolt)
                    }
                    _ => {
                        if !scalar(&a) {
                            return Err(Problem::compile("ordered comparison requires scalars"));
                        }
                        Ok(boolt)
                    }
                }
            }
            Expr::If(c, a, b) => {
                let c = self.infer(c, env)?;
                require(&c, &boolt, self.m)?;
                let a = self.infer(a, env)?;
                let b = self.infer(b, env)?;
                require(&a, &b, self.m)?;
                Ok(a)
            }
            Expr::Let(n, a, b) => {
                if env.contains_key(n) {
                    return Err(Problem::compile("variable shadowing is not admitted"));
                }
                let t = self.infer(a, env)?;
                let mut local = env.clone();
                local.insert(n.clone(), t);
                self.infer(b, &local)
            }
            Expr::Call(n, args) => {
                let mut ts = vec![];
                for a in args {
                    ts.push(self.infer(a, env)?);
                }
                match n.as_str() {
                    "bits4" | "edges" => {
                        self.arg_types(&ts, &[nat])?;
                        Ok(Rc::new(if n == "bits4" { Kind::Bits } else { Kind::Mask }))
                    }
                    "some" => {
                        if ts.len() != 1 || !pure(&ts[0], self.m)? {
                            return Err(Problem::compile("some takes one ordinary value"));
                        }
                        Ok(Rc::new(Kind::Option(ts[0].clone())))
                    }
                    "is_some" => {
                        if ts.len() != 1 || !matches!(&*ts[0], Kind::Option(_)) {
                            return Err(Problem::compile("is_some requires Option"));
                        }
                        Ok(boolt)
                    }
                    "unwrap_or" => {
                        if ts.len() != 2 {
                            return Err(Problem::compile("unwrap_or arity"));
                        }
                        if let Kind::Option(t) = &*ts[0] {
                            require(t, &ts[1], self.m)?;
                            Ok(t.clone())
                        } else {
                            Err(Problem::compile("unwrap_or requires Option"))
                        }
                    }
                    "count" => {
                        if ts.len() != 1 {
                            return Err(Problem::compile("count arity"));
                        }
                        ts[0].row()?;
                        Ok(nat)
                    }
                    "union" => {
                        if ts.len() != 2 {
                            return Err(Problem::compile("union arity"));
                        }
                        let a = ts[0].row()?;
                        let b = ts[1].row()?;
                        require(&a, &b, self.m)?;
                        Ok(Rc::new(Kind::Rel(a, vec![])))
                    }
                    "allows" => {
                        let edge = self.resolver.cache["Edge"].clone();
                        self.arg_types(&ts, &[Rc::new(Kind::Mask), edge])?;
                        Ok(boolt)
                    }
                    _ if n.starts_with("id<") => {
                        self.arg_types(&ts, &[nat])?;
                        let entity = &n[3..n.len() - 1];
                        self.resolver.resolve(
                            &TypeExpr("Id".into(), Some(Box::new(TypeExpr(entity.into(), None)))),
                            0,
                            self.m,
                        )
                    }
                    _ => {
                        let sig = self.sigs.get(n).ok_or_else(|| {
                            Problem::compile(format!("unknown pure function {n}"))
                        })?;
                        if sig.effects.is_some() {
                            return Err(Problem::compile(
                                "actions cannot be called by source expressions",
                            ));
                        }
                        self.arg_types(
                            &ts,
                            &sig.params
                                .iter()
                                .map(|(_, t)| t.clone())
                                .collect::<Vec<_>>(),
                        )?;
                        self.calls.insert(n.clone());
                        Ok(sig.output.clone())
                    }
                }
            }
            Expr::Query {
                alias,
                source,
                join,
                predicate,
                select,
            } => {
                let row = self.infer(source, env)?.row()?;
                let mut local = env.clone();
                if local.insert(alias.clone(), row).is_some() {
                    return Err(Problem::compile("query alias shadows a value"));
                }
                if let Some((name, s, on)) = join {
                    let row = self.infer(s, env)?.row()?;
                    if local.insert(name.clone(), row).is_some() {
                        return Err(Problem::compile("duplicate join alias"));
                    }
                    // Explicit equality of a left field and right field. Additional
                    // filtering belongs in where, making the join key inspectable.
                    let valid = matches!(&**on,Expr::Binary(op,a,b) if op=="==" && ((field_owner(a)==Some(alias.as_str())&&field_owner(b)==Some(name.as_str()))||(field_owner(b)==Some(alias.as_str())&&field_owner(a)==Some(name.as_str()))));
                    if !valid {
                        return Err(Problem::compile(
                            "join on requires explicit left.field == right.field",
                        ));
                    }
                    let t = self.infer(on, &local)?;
                    require(&t, &boolt, self.m)?;
                }
                if let Some(p) = predicate {
                    let t = self.infer(p, &local)?;
                    require(&t, &boolt, self.m)?;
                }
                let t = self.infer(select, &local)?;
                t.fields()?;
                Ok(Rc::new(Kind::Rel(t, vec![])))
            }
            Expr::Aggregate {
                kind,
                alias,
                source,
                keys,
            } => {
                let row = self.infer(source, env)?.row()?;
                let mut local = env.clone();
                if local.insert(alias.clone(), row.clone()).is_some() {
                    return Err(Problem::compile("aggregate alias shadows a value"));
                }
                for key in keys {
                    let t = self.infer(key, &local)?;
                    if kind == "sum" {
                        require(&t, &nat, self.m)?;
                    } else if !scalar(&t) {
                        return Err(Problem::compile("choose_min keys must be scalar"));
                    }
                }
                Ok(if kind == "sum" {
                    nat
                } else {
                    Rc::new(Kind::Option(row))
                })
            }
        }
    }
    fn arg_types(&mut self, got: &[Ty], want: &[Ty]) -> Result<()> {
        if got.len() != want.len() {
            return Err(Problem::compile("argument count mismatch"));
        }
        for (a, b) in got.iter().zip(want) {
            require(a, b, self.m)?;
        }
        Ok(())
    }
}
fn field_owner(e: &Expr) -> Option<&str> {
    if let Expr::Field(b, _) = e {
        if let Expr::Var(n) = &**b {
            return Some(n);
        }
    }
    None
}

pub fn compile(source: &str) -> Result<Module> {
    let ast = parse(source)?;
    let mut m = Meter::new(MAX_STEPS)?;
    compile_ast(source, ast, &mut m).map_err(|mut e| {
        e.work = m.work;
        e
    })
}

fn compile_ast(source: &str, mut ast: Ast, m: &mut Meter) -> Result<Module> {
    m.charge(source.len() as u64 + ast.tokens)?;
    let mut cache = BTreeMap::new();
    for (n, k) in [
        ("Bool", Kind::Bool),
        ("Nat64", Kind::Nat),
        ("Bits4", Kind::Bits),
        ("EdgeMask", Kind::Mask),
        ("ObserveCap", Kind::Cap),
        ("C5Outcome", Kind::Outcome),
        (
            "Instrument",
            Kind::Enum(
                "Instrument".into(),
                vec![
                    "chord".into(),
                    "left_face".into(),
                    "right_face".into(),
                    "outer_parity".into(),
                ],
            ),
        ),
        (
            "Edge",
            Kind::Enum(
                "Edge".into(),
                omega_autop_s1::EDGE_NAMES
                    .iter()
                    .map(|s| s.to_string())
                    .collect(),
            ),
        ),
    ] {
        cache.insert(n.into(), Rc::new(k));
    }
    let builtins = [
        "bits4",
        "edges",
        "some",
        "is_some",
        "unwrap_or",
        "count",
        "union",
        "allows",
        "id",
        "c5",
        "sum",
        "choose_min",
        "true",
        "false",
        "none",
        "set",
        "if",
        "let",
        "from",
    ];
    for n in ast.types.keys() {
        if cache.contains_key(n)
            || ["BoardId", "Id", "Option", "Relation"].contains(&n.as_str())
            || builtins.contains(&n.as_str())
        {
            return Err(Problem::compile("reserved type name"));
        }
    }
    let mut r = Resolver {
        decls: &ast.types,
        cache,
        active: BTreeSet::new(),
    };
    for n in ast.types.keys() {
        r.resolve(&TypeExpr(n.clone(), None), 0, m)?;
    }
    let mut sigs = BTreeMap::new();
    for (n, f) in &ast.functions {
        if ast.types.contains_key(n) || r.cache.contains_key(n) || builtins.contains(&n.as_str()) {
            return Err(Problem::compile("reserved function name"));
        }
        let mut params = vec![];
        for (n, t) in &f.params {
            let t = r.resolve(t, 0, m)?;
            schema_size(&t, 0, m)?;
            params.push((n.clone(), t));
        }
        let output = r.resolve(&f.output, 0, m)?;
        schema_size(&output, 0, m)?;
        if f.effects.is_none() {
            for t in params
                .iter()
                .map(|(_, t)| t)
                .chain(std::iter::once(&output))
            {
                if !pure(t, m)? {
                    return Err(Problem::compile("pure signatures cannot contain effects"));
                }
            }
        }
        if let Some(receiver) = &f.receiver {
            if !matches!(
                &*r.resolve(&TypeExpr(receiver.clone(), None), 0, m)?,
                Kind::Record { .. }
            ) {
                return Err(Problem::compile("receiver must be record/entity"));
            }
        }
        sigs.insert(
            n.clone(),
            Signature {
                params,
                output,
                effects: f.effects.clone(),
            },
        );
    }
    let mut edges = BTreeMap::new();
    for (n, f) in &mut ast.functions {
        let sig = &sigs[n];
        let env = sig.params.iter().cloned().collect();
        let mut checker = Checker {
            resolver: &mut r,
            sigs: &sigs,
            m,
            calls: BTreeSet::new(),
        };
        if let Some((cap, budget)) = &sig.effects {
            let caps: Vec<_> = sig
                .params
                .iter()
                .filter(|(_, t)| matches!(&**t, Kind::Cap))
                .collect();
            if caps.len() != 1
                || caps[0].0 != *cap
                || !matches!(&*sig.output, Kind::Outcome)
                || !sig
                    .params
                    .iter()
                    .any(|(n, t)| n == budget && matches!(&**t, Kind::Nat))
                || sig
                    .params
                    .iter()
                    .any(|(_, t)| matches!(&**t, Kind::Outcome))
            {
                return Err(Problem::compile("invalid action effect signature"));
            }
            let args = match &mut f.body {
                Expr::Method(base, name, args)
                    if matches!(&**base,Expr::Var(n) if n=="c5") && name == "resolve" =>
                {
                    args
                }
                _ => return Err(Problem::compile("action must have one terminal c5.resolve")),
            };
            if args.len() != 4
                || !matches!(&args[2],Expr::Var(n) if n==cap)
                || !matches!(&args[3],Expr::Var(n) if n==budget)
            {
                return Err(Problem::compile(
                    "c5.resolve must use declared capability and budget",
                ));
            }
            let board = checker.infer(&mut args[0], &env)?;
            let offers = checker.infer(&mut args[1], &env)?;
            crate::bridge::check_boundary_types(&board, &offers, checker.m)?;
            f.body = Expr::Call("$c5".into(), std::mem::take(args));
        } else {
            let t = checker.infer(&mut f.body, &env)?;
            require(&t, &sig.output, checker.m)?;
        }
        edges.insert(n.clone(), checker.calls);
    }
    fn visit(
        n: &str,
        edges: &BTreeMap<String, BTreeSet<String>>,
        active: &mut BTreeSet<String>,
        done: &mut BTreeSet<String>,
        depth: usize,
        meter: &mut Meter,
    ) -> Result<()> {
        meter.charge(1)?;
        if depth >= MAX_DEPTH {
            return Err(Problem::compile("call graph depth limit"));
        }
        if active.contains(n) {
            return Err(Problem::compile("recursive function cycle"));
        }
        if done.contains(n) {
            return Ok(());
        }
        active.insert(n.into());
        for next in &edges[n] {
            visit(next, edges, active, done, depth + 1, meter)?;
        }
        active.remove(n);
        done.insert(n.into());
        Ok(())
    }
    for n in edges.keys() {
        visit(n, &edges, &mut BTreeSet::new(), &mut BTreeSet::new(), 0, m)?;
    }
    Ok(Module {
        source_hash: omega_autop_s1::digest(source.as_bytes()),
        types: r.cache,
        functions: ast.functions,
        signatures: sigs,
        compile_steps: m.work.steps,
    })
}

impl Module {
    pub(crate) fn ty(&self, t: &TypeExpr) -> Result<Ty> {
        if let Some(a) = &t.1 {
            return match t.0.as_str() {
                "Id" => Ok(Rc::new(Kind::Id(a.0.clone()))),
                "Option" => Ok(Rc::new(Kind::Option(self.ty(a)?))),
                "Relation" => Ok(Rc::new(Kind::Rel(self.ty(a)?, vec![]))),
                _ => Err(Problem::refused("unknown type constructor")),
            };
        }
        if t.0 == "BoardId" {
            return Ok(Rc::new(Kind::Id("Board".into())));
        }
        self.types
            .get(&t.0)
            .cloned()
            .ok_or_else(|| Problem::refused("unknown compiled type"))
    }
}
