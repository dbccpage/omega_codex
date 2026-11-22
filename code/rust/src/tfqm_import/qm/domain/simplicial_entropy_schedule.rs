//! TFQM public entry point for the shared simplicial area and Page schedule.
pub use engine_quantum_physics::simplicial_entropy_schedule::{
    area_model, page_curve, AreaModel, PageStep,
};

#[cfg(test)]
mod tests {
    use super::*;
    use engine_number_theory::rational::{ri, rq};

    #[test]
    fn area_count_and_page_schedule_match_the_declared_arithmetic() {
        let model = area_model(2, &[[(0, 1), (1, 0)]], 2).unwrap();
        assert_eq!(
            (model.tetrahedra, model.internal_faces, model.boundary_area),
            (2, 1, 6)
        );
        assert_eq!(
            (
                model.bulk_states.as_str(),
                model.boundary_states.as_str(),
                model.reduction.as_str(),
                model.entropy_convention.as_str()
            ),
            ("256", "64", "4", "3/2")
        );
        assert!(area_model(2, &[[(0, 0), (1, 0)], [(0, 0), (1, 1)]], 2).is_err());
        let page = page_curve(12, 6, 2, &rq(1, 2), &rq(1, 4)).unwrap();
        let entropies: Vec<&str> = page.iter().map(|s| s.entropy.as_str()).collect();
        assert_eq!(entropies, vec!["0", "1/2", "1", "3/2", "1", "1/2", "0"]);
        assert_eq!((page[6].black_hole_area, page[6].radiation_area), (0, 12));
        assert_eq!(
            (page[6].clock.as_str(), page[6].rate_ratio.as_str()),
            ("2/9", "4/9")
        );
        assert!(page_curve(12, 6, 2, &rq(1, 4), &rq(1, 2)).is_err());
        assert!(page_curve(3, 2, 2, &ri(1), &ri(0)).is_err());
    }
}
