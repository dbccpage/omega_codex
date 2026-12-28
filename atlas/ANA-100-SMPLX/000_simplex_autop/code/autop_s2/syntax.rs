use crate::{Problem, Result, MAX_DECLS, MAX_DEPTH, MAX_FIELDS, MAX_SOURCE};
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub(crate) struct TypeExpr(pub String, pub Option<Box<TypeExpr>>);
#[derive(Clone, Debug)]
pub(crate) enum TypeDecl {
    Record {
        entity: bool,
        fields: BTreeMap<String, TypeExpr>,
    },
    Enum(Vec<String>),
    Relation(TypeExpr, Vec<String>),
}
#[derive(Clone, Debug)]
pub(crate) struct Function {
    pub receiver: Option<String>,
    pub params: Vec<(String, TypeExpr)>,
    pub output: TypeExpr,
    pub effects: Option<(String, String)>,
    pub body: Expr,
}
#[derive(Clone, Debug)]
pub(crate) struct Ast {
    pub types: BTreeMap<String, TypeDecl>,
    pub functions: BTreeMap<String, Function>,
    pub tokens: u64,
}
#[derive(Clone, Debug)]
pub(crate) enum Expr {
    Nat(u64),
    Bool(bool),
    Var(String),
    Enum(String, usize),
    Record(Option<String>, BTreeMap<String, Expr>),
    Set(TypeExpr, Vec<Expr>),
    None(TypeExpr),
    Field(Box<Expr>, String),
    Call(String, Vec<Expr>),
    Method(Box<Expr>, String, Vec<Expr>),
    Unary(Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Let(String, Box<Expr>, Box<Expr>),
    Query {
        alias: String,
        source: Box<Expr>,
        join: Option<(String, Box<Expr>, Box<Expr>)>,
        predicate: Option<Box<Expr>>,
        select: Box<Expr>,
    },
    Aggregate {
        kind: String,
        alias: String,
        source: Box<Expr>,
        keys: Vec<Expr>,
    },
}

struct Parser {
    tokens: Vec<String>,
    pos: usize,
    depth: usize,
}
fn bad(s: impl Into<String>) -> Problem {
    Problem::compile(s)
}
impl Parser {
    fn peek(&self) -> &str {
        self.tokens.get(self.pos).map(String::as_str).unwrap_or("")
    }
    fn take(&mut self, s: &str) -> bool {
        if self.peek() == s {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn need(&mut self, s: &str) -> Result<()> {
        if self.take(s) {
            Ok(())
        } else {
            Err(bad(format!(
                "expected {s}, got '{}' at token {}",
                self.peek(),
                self.pos
            )))
        }
    }
    fn ident(&mut self) -> Result<String> {
        let s = self.peek().to_string();
        if s.is_empty()
            || !s.as_bytes()[0].is_ascii_alphabetic()
            || !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err(bad(format!("expected identifier at token {}", self.pos)));
        }
        self.pos += 1;
        Ok(s)
    }
    fn enter(&mut self) -> Result<()> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            Err(bad("syntax nesting limit"))
        } else {
            Ok(())
        }
    }
    fn ty(&mut self) -> Result<TypeExpr> {
        self.enter()?;
        let name = self.ident()?;
        let arg = if self.take("<") {
            let a = self.ty()?;
            self.need(">")?;
            Some(Box::new(a))
        } else {
            None
        };
        self.depth -= 1;
        Ok(TypeExpr(name, arg))
    }
    fn args(&mut self) -> Result<Vec<Expr>> {
        self.need("(")?;
        let mut v = vec![];
        if !self.take(")") {
            loop {
                if v.len() == MAX_FIELDS {
                    return Err(bad("argument limit"));
                }
                v.push(self.expr(0)?);
                if self.take(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(v)
    }
    fn fields(&mut self) -> Result<BTreeMap<String, Expr>> {
        self.need("{")?;
        let mut v = BTreeMap::new();
        if !self.take("}") {
            loop {
                let k = self.ident()?;
                self.need(":")?;
                let e = self.expr(0)?;
                if v.insert(k, e).is_some() {
                    return Err(bad("duplicate field"));
                }
                if v.len() > MAX_FIELDS {
                    return Err(bad("field limit"));
                }
                if self.take("}") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(v)
    }
    fn expr(&mut self, prec: u8) -> Result<Expr> {
        self.enter()?;
        let mut lhs = if self.take("!") {
            Expr::Unary(Box::new(self.expr(7)?))
        } else if self.take("(") {
            let e = self.expr(0)?;
            self.need(")")?;
            e
        } else if self.take("if") {
            let c = self.expr(0)?;
            self.need("then")?;
            let a = self.expr(0)?;
            self.need("else")?;
            Expr::If(Box::new(c), Box::new(a), Box::new(self.expr(0)?))
        } else if self.take("let") {
            let n = self.ident()?;
            self.need("=")?;
            let a = self.expr(0)?;
            self.need("in")?;
            Expr::Let(n, Box::new(a), Box::new(self.expr(0)?))
        } else if self.take("from") {
            let alias = self.ident()?;
            self.need("in")?;
            let source = Box::new(self.expr(0)?);
            let join = if self.take("join") {
                let a = self.ident()?;
                self.need("in")?;
                let s = Box::new(self.expr(0)?);
                self.need("on")?;
                Some((a, s, Box::new(self.expr(0)?)))
            } else {
                None
            };
            let predicate = if self.take("where") {
                Some(Box::new(self.expr(0)?))
            } else {
                None
            };
            self.need("select")?;
            Expr::Query {
                alias,
                source,
                join,
                predicate,
                select: Box::new(self.expr(0)?),
            }
        } else if self.peek() == "sum" || self.peek() == "choose_min" {
            let kind = self.ident()?;
            let alias = self.ident()?;
            self.need("in")?;
            let source = Box::new(self.expr(0)?);
            let keys = if kind == "sum" {
                self.need("of")?;
                vec![self.expr(0)?]
            } else {
                self.need("by")?;
                self.args()?
            };
            if keys.is_empty() {
                return Err(bad("choose_min requires an explicit stable key"));
            }
            Expr::Aggregate {
                kind,
                alias,
                source,
                keys,
            }
        } else if self.peek() == "{" {
            Expr::Record(None, self.fields()?)
        } else if self
            .peek()
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_digit)
        {
            let n = self
                .peek()
                .parse()
                .map_err(|_| bad("Nat64 literal overflow"))?;
            self.pos += 1;
            Expr::Nat(n)
        } else {
            let n = self.ident()?;
            match n.as_str() {
                "true" => Expr::Bool(true),
                "false" => Expr::Bool(false),
                "none" | "set" => {
                    self.need("<")?;
                    let ty = self.ty()?;
                    self.need(">")?;
                    if n == "none" {
                        Expr::None(ty)
                    } else {
                        self.need("[")?;
                        let mut rows = vec![];
                        if !self.take("]") {
                            loop {
                                if rows.len() == crate::MAX_ROWS {
                                    return Err(bad("literal relation limit"));
                                }
                                rows.push(self.expr(0)?);
                                if self.take("]") {
                                    break;
                                }
                                self.need(",")?;
                            }
                        }
                        Expr::Set(ty, rows)
                    }
                }
                "id" => {
                    self.need("<")?;
                    let e = self.ident()?;
                    self.need(">")?;
                    Expr::Call(format!("id<{e}>"), self.args()?)
                }
                _ if self.peek() == "{" => Expr::Record(Some(n), self.fields()?),
                _ if self.peek() == "(" => Expr::Call(n, self.args()?),
                _ => Expr::Var(n),
            }
        };
        loop {
            if self.take(".") {
                let n = self.ident()?;
                lhs = if self.peek() == "(" {
                    Expr::Method(Box::new(lhs), n, self.args()?)
                } else {
                    Expr::Field(Box::new(lhs), n)
                };
                bounded_expr(&lhs, 0)?;
                continue;
            }
            let p = match self.peek() {
                "||" => 1,
                "&&" => 2,
                "==" | "!=" => 3,
                "<" | ">" | "<=" | ">=" => 4,
                "+" | "-" => 5,
                "*" => 6,
                _ => 0,
            };
            if p == 0 || p <= prec {
                break;
            }
            let op = self.peek().to_string();
            self.pos += 1;
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(self.expr(p)?));
            bounded_expr(&lhs, 0)?;
        }
        bounded_expr(&lhs, 0)?;
        self.depth -= 1;
        Ok(lhs)
    }
}

// Check while building: even a long left-associative chain cannot create an
// unbounded recursive AST (including during error destruction).
fn bounded_expr(e: &Expr, depth: usize) -> Result<()> {
    if depth >= MAX_DEPTH {
        return Err(bad("expression depth limit"));
    }
    let child = |c: &Expr| bounded_expr(c, depth + 1);
    match e {
        Expr::Record(_, fs) => {
            for c in fs.values() {
                child(c)?;
            }
        }
        Expr::Set(_, es) | Expr::Call(_, es) => {
            for c in es {
                child(c)?;
            }
        }
        Expr::Field(c, _) | Expr::Unary(c) => child(c)?,
        Expr::Method(c, _, es) => {
            child(c)?;
            for e in es {
                child(e)?;
            }
        }
        Expr::Binary(_, a, b) | Expr::Let(_, a, b) => {
            child(a)?;
            child(b)?;
        }
        Expr::If(a, b, c) => {
            child(a)?;
            child(b)?;
            child(c)?;
        }
        Expr::Query {
            source,
            join,
            predicate,
            select,
            ..
        } => {
            child(source)?;
            if let Some((_, s, p)) = join {
                child(s)?;
                child(p)?;
            }
            if let Some(p) = predicate {
                child(p)?;
            }
            child(select)?;
        }
        Expr::Aggregate { source, keys, .. } => {
            child(source)?;
            for k in keys {
                child(k)?;
            }
        }
        _ => (),
    }
    Ok(())
}

pub(crate) fn parse(source: &str) -> Result<Ast> {
    if source.len() > MAX_SOURCE || !source.is_ascii() {
        return Err(bad("source must be ASCII and at most 64 KiB"));
    }
    let mut tokens = vec![];
    let b = source.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b[i] == b'#' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let start = i;
        if b[i].is_ascii_alphanumeric() || b[i] == b'_' {
            i += 1;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
        } else if i + 1 < b.len()
            && ["->", "==", "!=", "<=", ">=", "&&", "||"].contains(&&source[i..i + 2])
        {
            i += 2;
        } else if b"{}()[]<>,:;.!=+-*".contains(&b[i]) {
            i += 1;
        } else {
            return Err(bad(format!("unsupported source byte at {i}")));
        }
        if i - start > 64 {
            return Err(bad("token length limit (64 bytes)"));
        }
        tokens.push(source[start..i].to_string());
        if tokens.len() > 16_384 {
            return Err(bad("token limit"));
        }
    }
    let count = tokens.len() as u64;
    let mut p = Parser {
        tokens,
        pos: 0,
        depth: 0,
    };
    for t in ["profile", "omega", ".", "finite", ".", "v1"] {
        p.need(t)?;
    }
    p.take(";");
    let mut ast = Ast {
        types: BTreeMap::new(),
        functions: BTreeMap::new(),
        tokens: count,
    };
    while !p.peek().is_empty() {
        if ast.types.len() + ast.functions.len() == MAX_DECLS {
            return Err(bad("declaration limit"));
        }
        let kind = p.ident()?;
        let name = p.ident()?;
        if matches!(kind.as_str(), "record" | "entity" | "enum" | "relation") {
            let decl = if kind == "enum" {
                p.need("{")?;
                let mut members = vec![];
                loop {
                    let n = p.ident()?;
                    if members.contains(&n) || members.len() == 32 {
                        return Err(bad("duplicate enum member or member limit"));
                    }
                    members.push(n);
                    if p.take("}") {
                        break;
                    }
                    p.need(",")?;
                }
                TypeDecl::Enum(members)
            } else if kind == "relation" {
                p.need(":")?;
                let row = p.ty()?;
                p.need("key")?;
                p.need("(")?;
                let mut keys = vec![];
                loop {
                    let n = p.ident()?;
                    if keys.contains(&n) || keys.len() == MAX_FIELDS {
                        return Err(bad("duplicate or excessive key"));
                    }
                    keys.push(n);
                    if p.take(")") {
                        break;
                    }
                    p.need(",")?;
                }
                p.need(";")?;
                TypeDecl::Relation(row, keys)
            } else {
                p.need("{")?;
                let mut fields = BTreeMap::new();
                if !p.take("}") {
                    loop {
                        let n = p.ident()?;
                        p.need(":")?;
                        let ty = p.ty()?;
                        if fields.insert(n, ty).is_some() || fields.len() > MAX_FIELDS {
                            return Err(bad("duplicate or excessive field"));
                        }
                        if p.take("}") {
                            break;
                        }
                        p.need(",")?;
                    }
                }
                TypeDecl::Record {
                    entity: kind == "entity",
                    fields,
                }
            };
            p.take(";");
            if ast.types.insert(name, decl).is_some() {
                return Err(bad("duplicate type"));
            }
        } else if kind == "fn" || kind == "action" {
            let (receiver, name) = if p.take(".") {
                let m = p.ident()?;
                (Some(name.clone()), format!("{name}.{m}"))
            } else {
                (None, name)
            };
            if kind == "action" && receiver.is_some() {
                return Err(bad("actions cannot be methods"));
            }
            p.need("(")?;
            let mut params = vec![];
            if let Some(t) = &receiver {
                params.push(("self".into(), TypeExpr(t.clone(), None)));
            }
            if !p.take(")") {
                loop {
                    let n = p.ident()?;
                    p.need(":")?;
                    let ty = p.ty()?;
                    if params.iter().any(|(x, _)| x == &n) || params.len() == MAX_FIELDS {
                        return Err(bad("duplicate or excessive parameter"));
                    }
                    params.push((n, ty));
                    if p.take(")") {
                        break;
                    }
                    p.need(",")?;
                }
            }
            p.need("->")?;
            let output = p.ty()?;
            let effects = if kind == "action" {
                p.need("effects")?;
                p.need("{")?;
                p.need("observe")?;
                p.need("(")?;
                let c = p.ident()?;
                p.need(")")?;
                p.need(",")?;
                p.need("spend")?;
                p.need("(")?;
                let b = p.ident()?;
                p.need(")")?;
                p.need("}")?;
                Some((c, b))
            } else {
                None
            };
            p.need("=")?;
            let body = p.expr(0)?;
            p.need(";")?;
            if ast
                .functions
                .insert(
                    name,
                    Function {
                        receiver,
                        params,
                        output,
                        effects,
                        body,
                    },
                )
                .is_some()
            {
                return Err(bad("duplicate function"));
            }
        } else {
            return Err(bad(format!("unsupported declaration {kind}")));
        }
    }
    Ok(ast)
}
