
use std::marker::PhantomData;

pub trait Category {
    type Obj: Eq + Clone + std::fmt::Debug;
    type Mor: Eq + Clone + std::fmt::Debug;

    fn id(&self, a: &Self::Obj) -> Self::Mor;
    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor>;
    fn source(&self, m: &Self::Mor) -> Self::Obj;
    fn target(&self, m: &Self::Mor) -> Self::Obj;

    fn objects(&self) -> Vec<Self::Obj>;
    fn hom_set(&self, src: &Self::Obj, tgt: &Self::Obj) -> Vec<Self::Mor>;
}

pub trait Diagram<J: Category, E: Category> {
    fn map_obj(&self, j: &J::Obj) -> E::Obj;
    fn map_mor(&self, m: &J::Mor) -> E::Mor;
}

pub trait CompleteCategory: Category + Sized {
    fn compute_limit<J: Category, Diag: Diagram<J, Self>>(
        &self,
        j_cat: &J,
        diagram: &Diag,
    ) -> Self::Obj;
}

pub trait Functor<C: Category, D: Category> {
    fn map_obj(&self, a: &C::Obj) -> D::Obj;
    fn map_mor(&self, f: &C::Mor) -> D::Mor;
}

pub trait FaithfulFunctor<C: Category, D: Category>: Functor<C, D> {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommaObj<QObj, QMor> {
    pub q: QObj,
    pub f: QMor, // f: K(p) -> q
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommaMor<QMor> {
    pub h: QMor,   // h: q1 -> q2, where h ∘ f1 = f2
    pub src: QMor, // the morphism f1
    pub tgt: QMor, // the morphism f2
}

pub struct KpCommaCategory<'a, Q: Category> {
    pub q_cat: &'a Q,
    pub kp: Q::Obj,
}

impl<'a, Q: Category> Category for KpCommaCategory<'a, Q> {
    type Obj = CommaObj<Q::Obj, Q::Mor>;
    type Mor = CommaMor<Q::Mor>;

    fn id(&self, a: &Self::Obj) -> Self::Mor {
        CommaMor {
            h: self.q_cat.id(&a.q),
            src: a.f.clone(),
            tgt: a.f.clone(),
        }
    }

    fn compose(&self, m1: &Self::Mor, m2: &Self::Mor) -> Option<Self::Mor> {
        if m1.tgt != m2.src {
            return None;
        }
        let h_comp = self.q_cat.compose(&m1.h, &m2.h)?;
        Some(CommaMor {
            h: h_comp,
            src: m1.src.clone(),
            tgt: m2.tgt.clone(),
        })
    }

    fn source(&self, m: &Self::Mor) -> Self::Obj {
        CommaObj {
            q: self.q_cat.source(&m.h),
            f: m.src.clone(),
        }
    }

    fn target(&self, m: &Self::Mor) -> Self::Obj {
        CommaObj {
            q: self.q_cat.target(&m.h),
            f: m.tgt.clone(),
        }
    }

    fn objects(&self) -> Vec<Self::Obj> {
        let mut objs = Vec::new();
        {
            let mut __iter = (self.q_cat.objects()).into_iter();
            loop {
                match __iter.next() {
                    Some(q) => {
                        let mut __iter = (self.q_cat.hom_set(&self.kp, &q)).into_iter();
                        loop {
                            match __iter.next() {
                                Some(f) => {
                                    objs.push(CommaObj { q: q.clone(), f });
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        objs
    }

    fn hom_set(&self, o1: &Self::Obj, o2: &Self::Obj) -> Vec<Self::Mor> {
        let mut mors = Vec::new();
        {
            let mut __iter = (self.q_cat.hom_set(&o1.q, &o2.q)).into_iter();
            loop {
                match __iter.next() {
                    Some(h) => {
                        if let Some(comp) = self.q_cat.compose(&o1.f, &h) {
                            if comp == o2.f {
                                mors.push(CommaMor {
                                    h,
                                    src: o1.f.clone(),
                                    tgt: o2.f.clone(),
                                });
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        mors
    }
}

pub struct EvalProjection<'a, Q, D, Eval>
where
    Q: Category,
    D: Category,
    Eval: Functor<Q, D>,
{
    pub eval: &'a Eval,
    pub _q: PhantomData<Q>,
    pub _d: PhantomData<D>,
}

impl<'a, Q, D, Eval> Diagram<KpCommaCategory<'a, Q>, D> for EvalProjection<'a, Q, D, Eval>
where
    Q: Category,
    D: Category,
    Eval: Functor<Q, D>,
{
    fn map_obj(&self, j: &<KpCommaCategory<'a, Q> as Category>::Obj) -> D::Obj {
        self.eval.map_obj(&j.q)
    }

    fn map_mor(&self, m: &<KpCommaCategory<'a, Q> as Category>::Mor) -> D::Mor {
        self.eval.map_mor(&m.h)
    }
}

pub fn right_kan_at<'a, P, Q, D, KFunctor, EvalFunctor>(
    p: &P::Obj,
    q_cat: &'a Q,
    k_functor: &KFunctor,
    eval_functor: &'a EvalFunctor,
    d_cat: &D,
) -> D::Obj
where
    P: Category,
    Q: Category,
    D: CompleteCategory,
    KFunctor: Functor<P, Q>,
    EvalFunctor: Functor<Q, D>,
{
    let kp = k_functor.map_obj(p);
    let comma_cat = KpCommaCategory { q_cat, kp };

    let diagram = EvalProjection {
        eval: eval_functor,
        _q: PhantomData,
        _d: PhantomData,
    };

    d_cat.compute_limit(&comma_cat, &diagram)
}

pub trait TotalCostFunctor<D: Category> {
    fn cost(&self, obj: &D::Obj) -> Result<f64, String>;
}

pub fn optimize_plan<P, Q, D, KFunctor, EvalFunctor, Cost>(
    plans: &[P::Obj],
    q_cat: &Q,
    k: &KFunctor,
    eval: &EvalFunctor,
    d_cat: &D,
    cost: &Cost,
) -> Result<Option<P::Obj>, String>
where
    P: Category,
    Q: Category,
    D: CompleteCategory,
    P::Obj: Clone,
    KFunctor: FaithfulFunctor<P, Q>, // The constraint generating tight topological bounds
    EvalFunctor: Functor<Q, D>,
    Cost: TotalCostFunctor<D>,
{
    if plans.is_empty() {
        return Ok(None);
    }

    let mut optimal_plan = None;
    let mut min_cost = f64::INFINITY;

    {
        let mut __iter = (plans).into_iter();
        loop {
            match __iter.next() {
                Some(plan) => {
                    let end_evaluation =
                        right_kan_at::<P, Q, D, KFunctor, EvalFunctor>(plan, q_cat, k, eval, d_cat);

                    let plan_cost = cost.cost(&end_evaluation)?;
                    if plan_cost.is_nan() {
                        return Err("Total order violation: Cost returned NaN".into());
                    }

                    if plan_cost < min_cost {
                        min_cost = plan_cost;
                        optimal_plan = Some(plan.clone());
                    }
                }
                None => break,
            }
        }
    }

    Ok(optimal_plan)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, PartialEq, Eq, Debug)]
    pub enum SqlPlan {
        HashJoinAB,
        NestedLoopAB,
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    pub enum SqlPlanMor {
        Id(SqlPlan),
    }

    pub struct SqlPlanCategory;
    impl Category for SqlPlanCategory {
        type Obj = SqlPlan;
        type Mor = SqlPlanMor;

        fn id(&self, a: &Self::Obj) -> Self::Mor {
            SqlPlanMor::Id(a.clone())
        }
        fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
            if f == g {
                Some(f.clone())
            } else {
                None
            } // Valid definition of discrete category composition
        }
        fn source(&self, m: &Self::Mor) -> Self::Obj {
            match m {
                SqlPlanMor::Id(a) => a.clone(),
            }
        }
        fn target(&self, m: &Self::Mor) -> Self::Obj {
            match m {
                SqlPlanMor::Id(a) => a.clone(),
            }
        }

        fn objects(&self) -> Vec<Self::Obj> {
            vec![SqlPlan::HashJoinAB, SqlPlan::NestedLoopAB]
        }
        fn hom_set(&self, src: &Self::Obj, tgt: &Self::Obj) -> Vec<Self::Mor> {
            if src == tgt {
                vec![SqlPlanMor::Id(src.clone())]
            } else {
                vec![]
            }
        }
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    pub enum SqlQuery {
        JoinAB,
        JoinBA,
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    pub enum SqlQueryMor {
        Id(SqlQuery),
        CommuteABtoBA,
        CommuteBAtoAB,
    }

    pub struct SqlQueryCategory;
    impl Category for SqlQueryCategory {
        type Obj = SqlQuery;
        type Mor = SqlQueryMor;

        fn id(&self, a: &Self::Obj) -> Self::Mor {
            SqlQueryMor::Id(a.clone())
        }
        fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
            match (f, g) {
                (SqlQueryMor::Id(_), m) => Some(m.clone()),
                (m, SqlQueryMor::Id(_)) => Some(m.clone()),
                (SqlQueryMor::CommuteABtoBA, SqlQueryMor::CommuteBAtoAB) => {
                    Some(SqlQueryMor::Id(SqlQuery::JoinBA))
                }
                (SqlQueryMor::CommuteBAtoAB, SqlQueryMor::CommuteABtoBA) => {
                    Some(SqlQueryMor::Id(SqlQuery::JoinAB))
                }
                _ => None,
            }
        }
        fn source(&self, m: &Self::Mor) -> Self::Obj {
            match m {
                SqlQueryMor::Id(a) => a.clone(),
                SqlQueryMor::CommuteABtoBA => SqlQuery::JoinAB,
                SqlQueryMor::CommuteBAtoAB => SqlQuery::JoinBA,
            }
        }
        fn target(&self, m: &Self::Mor) -> Self::Obj {
            match m {
                SqlQueryMor::Id(a) => a.clone(),
                SqlQueryMor::CommuteABtoBA => SqlQuery::JoinBA,
                SqlQueryMor::CommuteBAtoAB => SqlQuery::JoinAB,
            }
        }

        fn objects(&self) -> Vec<Self::Obj> {
            vec![SqlQuery::JoinAB, SqlQuery::JoinBA]
        }
        fn hom_set(&self, src: &Self::Obj, tgt: &Self::Obj) -> Vec<Self::Mor> {
            match (src, tgt) {
                (SqlQuery::JoinAB, SqlQuery::JoinAB) => vec![SqlQueryMor::Id(SqlQuery::JoinAB)],
                (SqlQuery::JoinBA, SqlQuery::JoinBA) => vec![SqlQueryMor::Id(SqlQuery::JoinBA)],
                (SqlQuery::JoinAB, SqlQuery::JoinBA) => vec![SqlQueryMor::CommuteABtoBA],
                (SqlQuery::JoinBA, SqlQuery::JoinAB) => vec![SqlQueryMor::CommuteBAtoAB],
            }
        }
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct SqlData {
        pub bound: usize, // e.g. computational limit representing metric intersection
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct SqlDataMor {
        pub name: String,
        pub src: SqlData,
        pub tgt: SqlData,
    }

    pub struct SqlDataCategory;
    impl Category for SqlDataCategory {
        type Obj = SqlData;
        type Mor = SqlDataMor;

        fn id(&self, a: &Self::Obj) -> Self::Mor {
            SqlDataMor {
                name: "id".into(),
                src: a.clone(),
                tgt: a.clone(),
            }
        }
        fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
            if f.tgt == g.src {
                Some(SqlDataMor {
                    name: format!("{}∘{}", g.name, f.name),
                    src: f.src.clone(),
                    tgt: g.tgt.clone(),
                })
            } else {
                None
            }
        }
        fn source(&self, m: &Self::Mor) -> Self::Obj {
            m.src.clone()
        }
        fn target(&self, m: &Self::Mor) -> Self::Obj {
            m.tgt.clone()
        }

        fn objects(&self) -> Vec<Self::Obj> {
            vec![]
        }
        fn hom_set(&self, _src: &Self::Obj, _tgt: &Self::Obj) -> Vec<Self::Mor> {
            vec![]
        }
    }

    impl CompleteCategory for SqlDataCategory {
        fn compute_limit<J: Category, Diag: Diagram<J, Self>>(
            &self,
            j_cat: &J,
            diagram: &Diag,
        ) -> Self::Obj {
            let mut min_bound = usize::MAX;
            {
                let mut __iter = (j_cat.objects()).into_iter();
                loop {
                    match __iter.next() {
                        Some(j) => {
                            let d_val = diagram.map_obj(&j);
                            if d_val.bound < min_bound {
                                min_bound = d_val.bound;
                            }
                        }
                        None => break,
                    }
                }
            }
            SqlData {
                bound: if min_bound == usize::MAX {
                    0
                } else {
                    min_bound
                },
            }
        }
    }

    pub struct SqlPlanInclusion;
    impl Functor<SqlPlanCategory, SqlQueryCategory> for SqlPlanInclusion {
        fn map_obj(
            &self,
            plan: &<SqlPlanCategory as Category>::Obj,
        ) -> <SqlQueryCategory as Category>::Obj {
            match plan {
                SqlPlan::HashJoinAB => SqlQuery::JoinAB,
                SqlPlan::NestedLoopAB => SqlQuery::JoinAB,
            }
        }
        fn map_mor(
            &self,
            f: &<SqlPlanCategory as Category>::Mor,
        ) -> <SqlQueryCategory as Category>::Mor {
            match f {
                SqlPlanMor::Id(_) => SqlQueryMor::Id(SqlQuery::JoinAB), // Perfectly injects discrete hom-sets.
            }
        }
    }
    impl FaithfulFunctor<SqlPlanCategory, SqlQueryCategory> for SqlPlanInclusion {}

    pub struct SqlEvaluationFunctor;
    impl Functor<SqlQueryCategory, SqlDataCategory> for SqlEvaluationFunctor {
        fn map_obj(
            &self,
            q: &<SqlQueryCategory as Category>::Obj,
        ) -> <SqlDataCategory as Category>::Obj {
            match q {
                SqlQuery::JoinAB => SqlData { bound: 100 },
                SqlQuery::JoinBA => SqlData { bound: 100 }, // same topological data limit
            }
        }
        fn map_mor(
            &self,
            f: &<SqlQueryCategory as Category>::Mor,
        ) -> <SqlDataCategory as Category>::Mor {
            match f {
                SqlQueryMor::Id(SqlQuery::JoinAB) => SqlDataMor {
                    name: "id".into(),
                    src: SqlData { bound: 100 },
                    tgt: SqlData { bound: 100 },
                },
                SqlQueryMor::Id(SqlQuery::JoinBA) => SqlDataMor {
                    name: "id".into(),
                    src: SqlData { bound: 100 },
                    tgt: SqlData { bound: 100 },
                },
                SqlQueryMor::CommuteABtoBA => SqlDataMor {
                    name: "commute_iso".into(),
                    src: SqlData { bound: 100 },
                    tgt: SqlData { bound: 100 },
                },
                SqlQueryMor::CommuteBAtoAB => SqlDataMor {
                    name: "commute_iso".into(),
                    src: SqlData { bound: 100 },
                    tgt: SqlData { bound: 100 },
                },
            }
        }
    }

    pub struct SqlCostFunctor;
    impl TotalCostFunctor<SqlDataCategory> for SqlCostFunctor {
        fn cost(&self, obj: &<SqlDataCategory as Category>::Obj) -> Result<f64, String> {
            Ok(obj.bound as f64)
        }
    }

    #[test]
    fn test_perfect_kan_extension_optimizer() {
        let plans = vec![SqlPlan::HashJoinAB, SqlPlan::NestedLoopAB];
        let q_cat = SqlQueryCategory;
        let k = SqlPlanInclusion;
        let eval = SqlEvaluationFunctor;
        let d_cat = SqlDataCategory;
        let cost = SqlCostFunctor;

        let optimal = optimize_plan::<SqlPlanCategory, SqlQueryCategory, SqlDataCategory, _, _, _>(
            &plans, &q_cat, &k, &eval, &d_cat, &cost,
        )
        .unwrap()
        .unwrap();

        assert_eq!(optimal, SqlPlan::HashJoinAB); // Mins are sorted first by default

        let end_evaluation = right_kan_at::<SqlPlanCategory, SqlQueryCategory, SqlDataCategory, _, _>(
            &SqlPlan::HashJoinAB,
            &q_cat,
            &k,
            &eval,
            &d_cat,
        );

        assert_eq!(end_evaluation.bound, 100);
    }
}
