
use crate::ascent::lambdas::l202::kripke_model::KripkeModel;
use std::collections::HashSet;

pub fn necessity(model: &KripkeModel, prop: &str) -> HashSet<usize> {
    let ext = model.extension(prop);
    model
        .frame
        .worlds
        .iter()
        .filter(|&&w| model.frame.accessible(w).iter().all(|v| ext.contains(v)))
        .copied()
        .collect()
}

pub fn necessity_n(model: &KripkeModel, prop: &str, n: usize) -> HashSet<usize> {
    if n == 0 {
        return model.extension(prop);
    }
    let mut ext = model.extension(prop);
    for _ in 0..n {
        ext = model
            .frame
            .worlds
            .iter()
            .filter(|&&w| model.frame.accessible(w).iter().all(|v| ext.contains(v)))
            .copied()
            .collect();
    }
    ext
}

pub fn common_knowledge(model: &KripkeModel, prop: &str) -> HashSet<usize> {
    let mut current = model.extension(prop);
    loop {
        let next: HashSet<usize> = model
            .frame
            .worlds
            .iter()
            .filter(|&&w| {
                current.contains(&w)
                    && model
                        .frame
                        .accessible(w)
                        .iter()
                        .all(|v| current.contains(v))
            })
            .copied()
            .collect();
        if next == current {
            return current;
        }
        current = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l201::kripke_frame::s5_frame;

    #[test]
    fn test_necessity_s5() {
        let mut m = KripkeModel::new(s5_frame(3));
        m.set_true("p", 0);
        m.set_true("p", 1);
        m.set_true("p", 2);
        let nec = necessity(&m, "p");
        assert_eq!(nec.len(), 3);
    }

    #[test]
    fn test_necessity_fails_when_not_universal() {
        let mut m = KripkeModel::new(s5_frame(3));
        m.set_true("p", 0);
        m.set_true("p", 1); // p false at 2
        let nec = necessity(&m, "p");
        assert!(nec.is_empty()); // No world sees p everywhere
    }

    #[test]
    fn test_common_knowledge() {
        let mut m = KripkeModel::new(s5_frame(2));
        m.set_true("p", 0);
        m.set_true("p", 1);
        let ck = common_knowledge(&m, "p");
        assert_eq!(ck.len(), 2); // Both worlds know p
    }
}
