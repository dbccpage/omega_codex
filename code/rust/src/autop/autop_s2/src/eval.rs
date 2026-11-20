use crate::{
    syntax::Expr,
    types::{Kind, Module},
    value::{self, Val, Value},
    Meter, Problem, Result, MAX_DEPTH,
};
use std::{cmp::Ordering, collections::BTreeMap};
pub(crate) type Env = BTreeMap<String, Val>;
pub(crate) struct Evaluator<'a> {
    pub module: &'a Module,
    pub meter: &'a mut Meter,
}
impl Evaluator<'_> {
    fn local(&mut self, env: &Env) -> Result<Env> {
        self.meter.charge(env.len() as u64)?;
        Ok(env.clone())
    }
    pub fn call(&mut self, name: &str, args: Vec<Val>, depth: usize) -> Result<Val> {
        if depth >= MAX_DEPTH {
            return Err(Problem::stopped("call depth limit"));
        }
        let sig = &self.module.signatures[name];
        let f = &self.module.functions[name];
        if sig.effects.is_some() {
            return Err(Problem::refused("pure evaluator cannot invoke actions"));
        }
        let mut env = Env::new();
        for ((n, t), v) in sig.params.iter().zip(args) {
            value::validate(&v, t, 0, self.meter)?;
            env.insert(n.clone(), v);
        }
        let v = self.eval(&f.body, &env, depth + 1)?;
        value::validate(&v, &sig.output, 0, self.meter)?;
        Ok(v)
    }
    pub fn eval(&mut self, e: &Expr, env: &Env, depth: usize) -> Result<Val> {
        self.meter.charge(1)?;
        self.meter.work.expression_visits += 1;
        let v = match e {
            Expr::Nat(n) => Value::Nat(*n),
            Expr::Bool(b) => Value::Bool(*b),
            Expr::Var(n) => {
                return env
                    .get(n)
                    .cloned()
                    .ok_or_else(|| Problem::refused("unbound runtime variable"))
            }
            Expr::Enum(n, i) => {
                let Kind::Enum(_, ms) = &*self.module.types[n] else {
                    unreachable!()
                };
                Value::Enum(n.clone(), *i, ms[*i].clone())
            }
            Expr::None(_) => Value::Option(None),
            Expr::Record(name, fs) => {
                let mut fields = BTreeMap::new();
                for (k, e) in fs {
                    fields.insert(k.clone(), self.eval(e, env, depth)?);
                }
                let entity = name
                    .as_ref()
                    .filter(|n| {
                        matches!(&*self.module.types[*n], Kind::Record { entity: true, .. })
                    })
                    .cloned();
                let v = value::node(Value::Record(entity, fields), self.meter)?;
                if let Some(n) = name {
                    value::validate(&v, &self.module.types[n], 0, self.meter)?;
                }
                return Ok(v);
            }
            Expr::Set(t, rs) => {
                let mut rows = vec![];
                for e in rs {
                    let r = self.eval(e, env, depth)?;
                    value::validate(&r, &self.module.ty(t)?, 0, self.meter)?;
                    value::insert(&mut rows, r, self.meter)?;
                }
                Value::Relation(rows)
            }
            Expr::Field(e, n) => return self.eval(e, env, depth)?.field(n),
            Expr::Method(..) => return Err(Problem::refused("unlowered method")),
            Expr::Unary(e) => Value::Bool(!self.eval(e, env, depth)?.boolean()?),
            Expr::Binary(op, a, b) => {
                let a = self.eval(a, env, depth)?;
                if op == "&&" && !a.boolean()? {
                    return value::node(Value::Bool(false), self.meter);
                }
                if op == "||" && a.boolean()? {
                    return value::node(Value::Bool(true), self.meter);
                }
                let b = self.eval(b, env, depth)?;
                match op.as_str() {
                    "+" | "-" | "*" => {
                        let a = a.nat()?;
                        let b = b.nat()?;
                        let n = match op.as_str() {
                            "+" => a.checked_add(b),
                            "-" => a.checked_sub(b),
                            _ => a.checked_mul(b),
                        }
                        .ok_or_else(|| {
                            Problem::stopped("Nat64 arithmetic overflow or underflow")
                        })?;
                        Value::Nat(n)
                    }
                    "&&" | "||" => Value::Bool(b.boolean()?),
                    _ => {
                        let c = value::compare(&a, &b, self.meter)?;
                        Value::Bool(match op.as_str() {
                            "==" => c == Ordering::Equal,
                            "!=" => c != Ordering::Equal,
                            "<" => c == Ordering::Less,
                            ">" => c == Ordering::Greater,
                            "<=" => c != Ordering::Greater,
                            _ => c != Ordering::Less,
                        })
                    }
                }
            }
            Expr::If(c, a, b) => {
                let c = self.eval(c, env, depth)?.boolean()?;
                return self.eval(if c { a } else { b }, env, depth);
            }
            Expr::Let(n, a, b) => {
                let v = self.eval(a, env, depth)?;
                let mut local = self.local(env)?;
                local.insert(n.clone(), v);
                return self.eval(b, &local, depth);
            }
            Expr::Call(n, args) => {
                let mut vs = vec![];
                for a in args {
                    vs.push(self.eval(a, env, depth)?);
                }
                match n.as_str() {
                    "bits4" | "edges" => {
                        let x = vs[0].nat()?;
                        let max = if n == "bits4" { 15 } else { 31 };
                        if x > max {
                            return Err(Problem::refused("finite bit mask out of range"));
                        }
                        if n == "bits4" {
                            Value::Bits(x as u8)
                        } else {
                            Value::Mask(x as u8)
                        }
                    }
                    "some" => Value::Option(Some(vs.remove(0))),
                    "is_some" => Value::Bool(matches!(&*vs[0], Value::Option(Some(_)))),
                    "unwrap_or" => {
                        return Ok(if let Value::Option(Some(v)) = &*vs[0] {
                            v.clone()
                        } else {
                            vs[1].clone()
                        })
                    }
                    "count" => Value::Nat(vs[0].rows()?.len() as u64),
                    "union" => {
                        let mut rows = vec![];
                        for r in vs[0].rows()?.iter().chain(vs[1].rows()?) {
                            value::insert(&mut rows, r.clone(), self.meter)?;
                        }
                        Value::Relation(rows)
                    }
                    "allows" => {
                        let (Value::Mask(mask), Value::Enum(_, edge, _)) = (&*vs[0], &*vs[1])
                        else {
                            unreachable!()
                        };
                        Value::Bool(mask & (1 << edge) != 0)
                    }
                    _ if n.starts_with("id<") => Value::Id(n[3..n.len() - 1].into(), vs[0].nat()?),
                    _ => return self.call(n, vs, depth),
                }
            }
            Expr::Query {
                alias,
                source,
                join,
                predicate,
                select,
            } => {
                let left = self.eval(source, env, depth)?;
                let right = if let Some((_, s, _)) = join {
                    Some(self.eval(s, env, depth)?)
                } else {
                    None
                };
                let mut rows = vec![];
                for l in left.rows()? {
                    let mut local = self.local(env)?;
                    local.insert(alias.clone(), l.clone());
                    if let (Some((name, _, on)), Some(right)) = (join, &right) {
                        for r in right.rows()? {
                            self.meter.charge(1)?;
                            self.meter.work.join_pairs += 1;
                            local.insert(name.clone(), r.clone());
                            if self.eval(on, &local, depth)?.boolean()? {
                                self.project(&local, predicate, select, depth, &mut rows)?;
                            }
                        }
                    } else {
                        self.project(&local, predicate, select, depth, &mut rows)?;
                    }
                }
                Value::Relation(rows)
            }
            Expr::Aggregate {
                kind,
                alias,
                source,
                keys,
            } => {
                let relation = self.eval(source, env, depth)?;
                let mut total = 0u64;
                let mut keyed: Vec<(Vec<Val>, Val)> = vec![];
                for row in relation.rows()? {
                    let mut local = self.local(env)?;
                    local.insert(alias.clone(), row.clone());
                    if kind == "sum" {
                        let n = self.eval(&keys[0], &local, depth)?.nat()?;
                        total = total
                            .checked_add(n)
                            .ok_or_else(|| Problem::stopped("sum overflow"))?;
                    } else {
                        let mut key = vec![];
                        for e in keys {
                            key.push(self.eval(e, &local, depth)?);
                        }
                        let (mut lo, mut hi) = (0, keyed.len());
                        while lo < hi {
                            let mid = (lo + hi) / 2;
                            match value::compare_tuple(&keyed[mid].0, &key, self.meter)? {
                                Ordering::Less => lo = mid + 1,
                                Ordering::Greater => hi = mid,
                                Ordering::Equal => {
                                    return Err(Problem::refused(
                                        "choose_min key does not distinguish all rows",
                                    ))
                                }
                            }
                        }
                        self.meter.charge((keyed.len() - lo + key.len()) as u64)?;
                        keyed.insert(lo, (key, row.clone()));
                    }
                }
                if kind == "sum" {
                    Value::Nat(total)
                } else {
                    Value::Option(keyed.first().map(|(_, r)| r.clone()))
                }
            }
        };
        value::node(v, self.meter)
    }
    fn project(
        &mut self,
        env: &Env,
        predicate: &Option<Box<Expr>>,
        select: &Expr,
        depth: usize,
        rows: &mut Vec<Val>,
    ) -> Result<()> {
        if let Some(p) = predicate {
            if !self.eval(p, env, depth)?.boolean()? {
                return Ok(());
            }
        }
        let row = self.eval(select, env, depth)?;
        value::insert(rows, row, self.meter)
    }
}
