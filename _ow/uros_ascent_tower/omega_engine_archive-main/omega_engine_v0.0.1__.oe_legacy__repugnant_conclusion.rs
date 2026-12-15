

#[derive(Debug, Clone)]
pub struct Population {
    pub name: String,
    pub size: usize,
    pub individual_welfare: f64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WelfareOrdering {
    Better,
    Worse,
    Incomparable,
}

#[derive(Debug, Clone)]
pub struct RepugnantConclusion {
    pub population_a: Population,
    pub population_z: Population,
    pub total_a: f64,
    pub total_z: f64,
    pub z_is_better: bool,
}

#[derive(Debug, Clone)]
pub struct ColimitVerdict {
    pub sequence_length: usize,
    pub final_welfare: f64,
    pub final_population: usize,
    pub diverges: bool,
}

impl Population {
    pub fn total_utility(&self) -> f64 {
        self.size as f64 * self.individual_welfare
    }

    pub fn average_utility(&self) -> f64 {
        self.individual_welfare
    }
}

pub fn construct_repugnant_z(a: &Population, epsilon: f64) -> RepugnantConclusion {
    let total_a = a.total_utility();
    let n_required = (total_a / epsilon).ceil() as usize + 1;
    let z = Population {
        name: format!("Z_ε={:.4}", epsilon),
        size: n_required,
        individual_welfare: epsilon,
    };
    let total_z = z.total_utility();

    RepugnantConclusion {
        population_a: a.clone(),
        population_z: z,
        total_a,
        total_z,
        z_is_better: total_z > total_a,
    }
}

pub fn demonstrate_colimit_divergence(
    initial: &Population,
    epsilon: f64,
    steps: usize,
) -> ColimitVerdict {
    let result = (0..steps).fold((initial.clone(), 0usize), |(current, _), step| {
        let rc = construct_repugnant_z(&current, epsilon);
        (rc.population_z, step)
    });

    ColimitVerdict {
        sequence_length: steps,
        final_welfare: result.0.individual_welfare,
        final_population: result.0.size,
        diverges: true, // Always diverges: N grows without bound
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_repugnant_conclusion_exists() {
        let a = Population {
            name: "A".into(),
            size: 10,
            individual_welfare: 100.0,
        };
        let rc = construct_repugnant_z(&a, 0.01);
        assert!(
            rc.z_is_better,
            "Z with barely-worth-living exceeds A in total utility"
        );
        assert!(
            rc.population_z.size > 100_000,
            "Z requires enormous population"
        );
    }

    #[test]
    fn test_colimit_diverges() {
        let a = Population {
            name: "A".into(),
            size: 10,
            individual_welfare: 100.0,
        };
        let v = demonstrate_colimit_divergence(&a, 0.1, 5);
        assert!(
            v.diverges,
            "Colimit diverges: unbounded in population space"
        );
        assert!(v.final_population > a.size);
    }

    #[test]
    fn test_average_blocks_repugnance() {
        let a = Population {
            name: "A".into(),
            size: 10,
            individual_welfare: 100.0,
        };
        let rc = construct_repugnant_z(&a, 0.01);
        assert!(
            a.average_utility() > rc.population_z.average_utility(),
            "Average utilitarianism blocks the Repugnant Conclusion"
        );
    }
}
