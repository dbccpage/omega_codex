#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Input(usize),
    Const(f64),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Abs(Box<Expr>),
    DigitSum(Box<Expr>),
    DigitRev(Box<Expr>),
    DigitZipAdd(Box<Expr>, Box<Expr>),
    DigitZipDiff(Box<Expr>, Box<Expr>),
    Greater(Box<Expr>, Box<Expr>),
    If {
        cond: Box<Expr>,
        then_branch: Box<Expr>,
        else_branch: Box<Expr>,
    },
}
