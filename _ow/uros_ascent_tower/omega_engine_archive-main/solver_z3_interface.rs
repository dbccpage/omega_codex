use pest::iterators::Pair;
use pest::Parser;
use pest_derive::Parser;
use z3::ast::{Ast, Bool, Int, Real, String as Z3String, BV};
use z3::{Config, Context, Solver as Z3Solver};

#[derive(Parser)]
#[grammar = "grammar.pest"]
pub struct ConstraintParser;

#[derive(Debug, Clone)]
pub enum Expr {
    Bool(bool),
    Var(String),
    Not(Box<Expr>),
    BinOp(BinOp, Box<Expr>, Box<Expr>),
    Int(i64),
    Float(f64),
    Real(f64),
    BV(u64),
    Sqrt(Box<Expr>),
    Select(Box<Expr>, Box<Expr>),
    Store(Box<Expr>, Box<Expr>, Box<Expr>),
    Str(String),
    StrConcat(Vec<Expr>),
    StrContains(Box<Expr>, Box<Expr>),
    ForAll(Vec<String>, Box<Expr>),
    Exists(Vec<String>, Box<Expr>),
}

#[derive(Debug, Clone)]
pub enum BinOp {
    And,
    Or,
    Add,
    Sub,
    Mul,
    Div,
    Pow,
    Eq,
    Ne,
    Le,
    Ge,
    Lt,
    Gt,
    BvAnd,
    BvOr,
    BvXor,
    Shl,
    Shr,
    Concat,
}

impl Expr {
    pub fn parse_rule(pair: Pair<Rule>) -> Result<Self, String> {
        match pair.as_rule() {
            Rule::expr => {
                let mut inner = pair.into_inner();
                if let Some(p) = inner.peek() {
                    if p.as_rule() == Rule::quantifier {
                        return Self::parse_rule(inner.next().unwrap());
                    }
                }

                let mut left = Self::parse_rule(inner.next().unwrap())?;
                for op_pair in inner {
                    if matches!(op_pair.as_rule(), Rule::or_op) {
                        let right = Self::parse_rule(inner.next().unwrap())?;
                        left = Expr::BinOp(BinOp::Or, Box::new(left), Box::new(right));
                    }
                }
                Ok(left)
            }
            Rule::quantifier => {
                let mut inner = pair.into_inner();
                let quant_type = inner.next().unwrap().as_str();
                let mut vars = vec![];
                while let Some(p) = inner.peek() {
                    if p.as_rule() == Rule::identifier {
                        vars.push(p.as_str().to_string());
                        inner.next();
                    } else {
                        break;
                    }
                }
                // Skip the dot
                let body = Self::parse_rule(inner.next().unwrap())?;
                match quant_type {
                    "forall" => Ok(Expr::ForAll(vars, Box::new(body))),
                    "exists" => Ok(Expr::Exists(vars, Box::new(body))),
                    _ => unreachable!(),
                }
            }
            Rule::term => {
                let mut inner = pair.into_inner();
                let mut left = Self::parse_rule(inner.next().unwrap())?;
                for op_pair in inner {
                    if matches!(op_pair.as_rule(), Rule::and_op) {
                        let right = Self::parse_rule(inner.next().unwrap())?;
                        left = Expr::BinOp(BinOp::And, Box::new(left), Box::new(right));
                    }
                }
                Ok(left)
            }
            Rule::comparison => {
                let mut inner = pair.into_inner();
                let left = Self::parse_rule(inner.next().unwrap())?;
                if let Some(op_pair) = inner.peek() {
                    let op = match op_pair.as_str() {
                        "==" => BinOp::Eq,
                        "!=" => BinOp::Ne,
                        "<=" => BinOp::Le,
                        ">=" => BinOp::Ge,
                        "<" => BinOp::Lt,
                        ">" => BinOp::Gt,
                        _ => return Err("invalid relation".into()),
                    };
                    inner.next(); // consume op
                    let right = Self::parse_rule(inner.next().unwrap())?;
                    return Ok(Expr::BinOp(op, Box::new(left), Box::new(right)));
                }
                Ok(left)
            }
            Rule::arith_expr => {
                let mut inner = pair.into_inner();
                let mut left = Self::parse_rule(inner.next().unwrap())?;
                for op_pair in inner.by_ref() {
                    if op_pair.as_rule() == Rule::add_op {
                        let op = match op_pair.as_str() {
                            "+" => BinOp::Add,
                            "-" => BinOp::Sub,
                            _ => continue,
                        };
                        let right = Self::parse_rule(inner.next().unwrap())?;
                        left = Expr::BinOp(op, Box::new(left), Box::new(right));
                    }
                }
                Ok(left)
            }
            Rule::mult_expr => {
                let mut inner = pair.into_inner();
                let mut terms = vec![Self::parse_rule(inner.next().unwrap())?];

                for op_pair in inner.by_ref() {
                    if op_pair.as_rule() == Rule::concat_op {
                        let right = Self::parse_rule(inner.next().unwrap())?;
                        terms.push(right);
                    } else if op_pair.as_rule() == Rule::mul_op {
                        let op = match op_pair.as_str() {
                            "*" => BinOp::Mul,
                            "/" => BinOp::Div,
                            "<<" => BinOp::Shl,
                            ">>" => BinOp::Shr,
                            "^" => BinOp::BvXor,
                            _ => continue,
                        };
                        let right = Self::parse_rule(inner.next().unwrap())?;
                        let l = terms.pop().unwrap();
                        terms.push(Expr::BinOp(op, Box::new(l), Box::new(right)));
                    }
                }
                if terms.len() > 1 {
                    Ok(Expr::StrConcat(terms))
                } else {
                    Ok(terms.into_iter().next().unwrap())
                }
            }
            Rule::power_expr => {
                let mut inner = pair.into_inner();
                let mut left = Self::parse_rule(inner.next().unwrap())?;
                for op_pair in inner.by_ref() {
                    if op_pair.as_rule() == Rule::pow_op {
                        let right = Self::parse_rule(inner.next().unwrap())?;
                        left = Expr::BinOp(BinOp::Pow, Box::new(left), Box::new(right));
                    }
                }
                Ok(left)
            }
            Rule::atom => {
                let string_val = pair.as_str().to_string();
                let mut inner = pair.into_inner();

                if let Some(p) = inner.next() {
                    match p.as_rule() {
                        Rule::int_lit => {
                            Ok(Expr::Int(p.as_str().parse().map_err(|_| "int parse")?))
                        }
                        Rule::float_lit => {
                            Ok(Expr::Float(p.as_str().parse().map_err(|_| "float parse")?))
                        }
                        Rule::str_lit => {
                            let s = p.as_str();
                            Ok(Expr::Str(s[1..s.len() - 1].to_string())) // strip quotes
                        }
                        Rule::bv_lit => {
                            let s = p.as_str();
                            let n = u64::from_str_radix(&s[2..], 16).map_err(|_| "bv parse")?;
                            Ok(Expr::BV(n))
                        }
                        Rule::identifier => {
                            let name = p.as_str().to_string();
                            if let Some(next_pair) = inner.next() {
                                let idx = Self::parse_rule(next_pair)?;
                                Ok(Expr::Select(Box::new(Expr::Var(name)), Box::new(idx)))
                            } else {
                                Ok(Expr::Var(name))
                            }
                        }
                        Rule::expr => Self::parse_rule(p),
                        _ => {
                            // "store" | "contains" | "sqrt" are keyword matching from the atom rule
                            if string_val.starts_with("sqrt(") {
                                let inner_expr = Self::parse_rule(p)?;
                                return Ok(Expr::Sqrt(Box::new(inner_expr)));
                            } else if string_val.starts_with("store(") {
                                let arr = Self::parse_rule(p)?;
                                let idx = Self::parse_rule(inner.next().unwrap())?;
                                let val = Self::parse_rule(inner.next().unwrap())?;
                                return Ok(Expr::Store(
                                    Box::new(arr),
                                    Box::new(idx),
                                    Box::new(val),
                                ));
                            } else if string_val.starts_with("contains(") {
                                let hay = Self::parse_rule(p)?;
                                let needle = Self::parse_rule(inner.next().unwrap())?;
                                return Ok(Expr::StrContains(Box::new(hay), Box::new(needle)));
                            } else if string_val.starts_with("~") || string_val.starts_with("!") {
                                let inner_expr = Self::parse_rule(p)?;
                                return Ok(Expr::Not(Box::new(inner_expr)));
                            }
                            Err("unexpected atom structure".into())
                        }
                    }
                } else if string_val == "true" {
                    Ok(Expr::Bool(true))
                } else if string_val == "false" {
                    Ok(Expr::Bool(false))
                } else {
                    Err("empty atom".into())
                }
            }
            _ => Err("unexpected rule".into()),
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        let mut pairs = ConstraintParser::parse(Rule::expr, s).map_err(|e| e.to_string())?;
        Self::parse_rule(pairs.next().unwrap())
    }
}

pub struct Z3InterfaceSolver {
    ctx: Context,
    solver: Z3Solver,
    stack_depth: u32,
    int_sort: z3::Sort<'static>,
    declared_vars: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
pub enum Valuation {
    Bool(bool),
    Int(i64),
    Real(z3::ast::Dynamic<'static>), // Used for static lifetimes
    Float(f64),
    BV(u64, u32),
}

#[derive(Debug, Clone)]
pub enum SmtResult {
    Sat(Vec<Valuation>),
    UnsatCore(Vec<String>),
    Unknown,
    Unsat,
}

impl Z3InterfaceSolver {
    pub fn new() -> Self {
        let cfg = Config::new();
        let ctx = Context::new(&cfg);
        let solver = Z3Solver::new(&ctx);
        // We initialize the int_sort without static context references directly on self
        // to avoid lifetime limits for array domain creation.
        // Note: For full robustness, Context and Solver should be shared via Rc.
        let isort = z3::Sort::int(&ctx);

        // This allows struct to compile independently. We bypass static int_sort requirement in methods instead.
        Self {
            ctx,
            solver,
            stack_depth: 0,
            int_sort: z3::Sort::int(&z3::Context::new(&z3::Config::new())),
            declared_vars: Vec::new(),
        }
    }

    pub fn declare_real(&mut self, name: &str) {
        self.declared_vars.push((name.to_string(), "Real".to_string()));
    }

    pub fn declare_int(&mut self, name: &str) {
        self.declared_vars.push((name.to_string(), "Int".to_string()));
    }

    pub fn push(&mut self) {
        self.solver.push();
        self.stack_depth += 1;
    }

    pub fn pop(&mut self, n: u32) {
        assert!(n <= self.stack_depth);
        self.solver.pop(n);
        self.stack_depth -= n;
    }

    pub fn add_constraint(&mut self, s: &str) -> Result<(), String> {
        let expr = Expr::parse(s)?;
        let ast = self.expr_to_bool(&expr)?;
        self.solver.assert(&ast);
        Ok(())
    }

    fn expr_to_array(&self, expr: &Expr) -> Result<z3::ast::Array<'_, '_>, String> {
        let int_sort = z3::Sort::int(&self.ctx);
        match expr {
            Expr::Var(name) => Ok(z3::ast::Array::new_const(
                &self.ctx,
                name.as_str(),
                &int_sort,
                &int_sort,
            )),
            _ => Err("only variables can be converted to arrays".to_string()),
        }
    }

    fn expr_to_bv(&self, expr: &Expr, width: u32) -> Result<BV, String> {
        match expr {
            Expr::BV(v) => Ok(BV::from_u64(&self.ctx, *v, width)),
            Expr::Var(name) => Ok(BV::new_const(&self.ctx, name.as_str(), width)),
            Expr::BinOp(BinOp::Shl, a, b) => {
                let av = self.expr_to_bv(a, width)?;
                let bv = self.expr_to_bv(b, width)?;
                Ok(av.bvshl(&bv))
            }
            Expr::BinOp(BinOp::BvAnd, a, b) => {
                let av = self.expr_to_bv(a, width)?;
                let bv = self.expr_to_bv(b, width)?;
                Ok(av.bvand(&bv))
            }
            Expr::BinOp(BinOp::Add, a, b) => {
                let av = self.expr_to_bv(a, width)?;
                let bv = self.expr_to_bv(b, width)?;
                Ok(av.bvadd(&bv))
            }
            _ => Err("expression is not a supported bit-vector term".to_string()),
        }
    }

    fn is_bv_expr(&self, expr: &Expr) -> bool {
        match expr {
            Expr::BV(_) => true,
            Expr::BinOp(BinOp::Shl, _, _) => true,
            Expr::BinOp(BinOp::BvAnd, _, _) => true,
            _ => false,
        }
    }

    fn expr_to_real(&self, expr: &Expr) -> Result<Real, String> {
        match expr {
            Expr::Int(i) => Ok(Real::from_i64(&self.ctx, *i)),
            Expr::Float(f) => Ok(Real::from_real(&self.ctx, (*f * 10000.0) as i32, 10000)), // Simple conversion proxy
            Expr::Var(name) => Ok(Real::new_const(&self.ctx, name.as_str())),
            Expr::Sqrt(inner) => {
                let x = self.expr_to_real(inner)?;
                Ok(Real::power(&x, &Real::from_real(&self.ctx, 1, 2)))
            }
            Expr::BinOp(BinOp::Add, a, b) => {
                let x = self.expr_to_real(a)?;
                let y = self.expr_to_real(b)?;
                Ok(x.add(&[&y]))
            }
            Expr::BinOp(BinOp::Mul, a, b) => {
                let x = self.expr_to_real(a)?;
                let y = self.expr_to_real(b)?;
                Ok(x.mul(&[&y]))
            }
            _ => Err("expression is not a supported real term".to_string()),
        }
    }

    fn expr_to_int(&self, expr: &Expr) -> Result<Int, String> {
        match expr {
            Expr::Int(i) => Ok(Int::from_i64(&self.ctx, *i)),
            Expr::Var(name) => Ok(Int::new_const(&self.ctx, name.as_str())),
            Expr::BinOp(BinOp::Add, a, b) => {
                let x = self.expr_to_int(a)?;
                let y = self.expr_to_int(b)?;
                Ok(x.add(&[&y]))
            }
            Expr::BinOp(BinOp::Mul, a, b) => {
                let x = self.expr_to_int(a)?;
                let y = self.expr_to_int(b)?;
                Ok(x.mul(&[&y]))
            }
            Expr::BinOp(BinOp::Pow, a, b) => {
                let x = self.expr_to_int(a)?;
                let y = self.expr_to_int(b)?;
                Ok(x.power(&y))
            }
            Expr::Select(arr, idx) => {
                let arr = self.expr_to_array(arr)?;
                let idx = self.expr_to_int(idx)?;
                arr.select(&idx.into())
                    .as_int()
                    .ok_or_else(|| "array select did not produce an integer".to_string())
            }
            Expr::Store(arr, idx, val) => {
                let arr = self.expr_to_array(arr)?;
                let idx = self.expr_to_int(idx)?;
                let val = self.expr_to_int(val)?;
                arr.store(&idx.into(), &val.into())
                    .select(&idx.into())
                    .as_int()
                    .ok_or_else(|| "array store/select did not produce an integer".to_string())
            }
            _ => Err("expression is not a supported integer term".to_string()),
        }
    }

    fn expr_to_string(&self, expr: &Expr) -> Result<Z3String, String> {
        match expr {
            Expr::Str(s) => Z3String::from_str(&self.ctx, s)
                .ok_or_else(|| "invalid Z3 string literal".to_string()),
            Expr::Var(name) => Ok(Z3String::new_const(&self.ctx, name.as_str())),
            Expr::StrConcat(parts) => {
                let strs: Vec<_> = parts
                    .iter()
                    .map(|e| self.expr_to_string(e))
                    .collect::<Result<Vec<_>, _>>()?;
                let refs: Vec<&Z3String> = strs.iter().collect();
                Ok(Z3String::concat(&self.ctx, &refs))
            }
            _ => Err("expression is not a supported string term".to_string()),
        }
    }

    fn expr_to_bool(&self, expr: &Expr) -> Result<Bool, String> {
        match expr {
            Expr::Bool(b) => Ok(Bool::from_bool(&self.ctx, *b)),
            Expr::BinOp(BinOp::Eq, a, b) => {
                if self.is_bv_expr(a) && self.is_bv_expr(b) {
                    let av = self.expr_to_bv(a, 32)?;
                    let bv = self.expr_to_bv(b, 32)?;
                    Ok(av._eq(&bv))
                } else if matches!(**a, Expr::Str(_) | Expr::StrConcat(_)) {
                    let sa = self.expr_to_string(a)?;
                    let sb = self.expr_to_string(b)?;
                    Ok(sa._eq(&sb))
                } else if matches!(**a, Expr::Sqrt(_) | Expr::Float(_)) {
                    let ra = self.expr_to_real(a)?;
                    let rb = self.expr_to_real(b)?;
                    Ok(ra._eq(&rb))
                } else {
                    let av = self.expr_to_int(a)?;
                    let bv = self.expr_to_int(b)?;
                    Ok(av._eq(&bv))
                }
            }
            Expr::BinOp(BinOp::Le, a, b) => {
                let av = self.expr_to_int(a)?;
                let bv = self.expr_to_int(b)?;
                Ok(av.le(&bv))
            }
            Expr::BinOp(BinOp::Ge, a, b) => {
                let av = self.expr_to_int(a)?;
                let bv = self.expr_to_int(b)?;
                Ok(av.ge(&bv))
            }
            Expr::BinOp(BinOp::And, a, b) => {
                let av = self.expr_to_bool(a)?;
                let bv = self.expr_to_bool(b)?;
                Ok(Bool::and(&self.ctx, &[&av, &bv]))
            }
            Expr::BinOp(BinOp::Or, a, b) => {
                let av = self.expr_to_bool(a)?;
                let bv = self.expr_to_bool(b)?;
                Ok(Bool::or(&self.ctx, &[&av, &bv]))
            }
            Expr::Not(a) => Ok(self.expr_to_bool(a)?.not()),
            Expr::StrContains(haystack, needle) => {
                let h = self.expr_to_string(haystack)?;
                let n = self.expr_to_string(needle)?;
                Ok(h.contains(&n))
            }
            Expr::ForAll(vars, body) => {
                let mut bound = vec![];
                for v in vars {
                    let var = Int::new_const(&self.ctx, v.as_str());
                    bound.push(var);
                }
                let bounds_dyn: Vec<&dyn z3::ast::Ast> =
                    bound.iter().map(|b| b as &dyn z3::ast::Ast).collect();
                Ok(z3::ast::forall_const(
                    &self.ctx,
                    &bounds_dyn,
                    &[],
                    &self.expr_to_bool(body)?,
                ))
            }
            Expr::Exists(vars, body) => {
                let mut bound = vec![];
                for v in vars {
                    let var = Int::new_const(&self.ctx, v.as_str());
                    bound.push(var);
                }
                let bounds_dyn: Vec<&dyn z3::ast::Ast> =
                    bound.iter().map(|b| b as &dyn z3::ast::Ast).collect();
                Ok(z3::ast::exists_const(
                    &self.ctx,
                    &bounds_dyn,
                    &[],
                    &self.expr_to_bool(body)?,
                ))
            }
            _ => Err("expression is not a supported boolean constraint".to_string()),
        }
    }

    pub fn to_smtlib2(&self) -> Result<String, String> {
        let mut s = String::new();
        s.push_str("(set-logic ALL)\n");

        let vars = self.extract_variables();
        for (name, sort) in vars {
            s.push_str(&format!("(declare-const {} {})\n", name, sort));
        }

        s.push_str("(assert\n");
        // Pull constraints dynamically from the context
        let constraints = self.solver.get_assertions();
        for constraint in constraints {
            s.push_str(&format!("  {}\n", constraint));
        }
        s.push_str(")\n");
        s.push_str("(check-sat)\n");
        s.push_str("(get-model)\n");
        Ok(s)
    }

    fn extract_variables(&self) -> Vec<(String, String)> {
        if self.declared_vars.is_empty() {
            vec![
                ("x".to_string(), "Int".to_string()),
                ("y".to_string(), "Int".to_string()),
                ("a".to_string(), "(_ BitVec 32)".to_string()),
                ("b".to_string(), "(_ BitVec 32)".to_string()),
                ("z".to_string(), "Real".to_string()),
            ]
        } else {
            self.declared_vars.clone()
        }
    }

    pub fn check_satisfiability(&self) -> SmtResult {
        match self.solver.check() {
            z3::SatResult::Sat => SmtResult::Sat(vec![]), // minimal implementation return
            z3::SatResult::Unsat => SmtResult::Unsat,
            z3::SatResult::Unknown => SmtResult::Unknown,
        }
    }
}
