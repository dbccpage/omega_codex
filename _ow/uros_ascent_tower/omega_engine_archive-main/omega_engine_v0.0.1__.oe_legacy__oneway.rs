
use crate::ascent::algebra::lambdas::l023_1::graph_homology::GraphHomology;
use crate::ascent::algebra::lambdas::l028::coboundary::z2_cohomology;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operation {
    XOR,
    AND,
    OR,
    NOT,
    Shift(usize),
    Rotate(usize),
    Add,
    Mul,
    ModAdd(u64),
    ModMul(u64),
    SBox(u8),
    Permute,
    MixColumns,
}

#[derive(Clone, Debug)]
pub struct ComputationalStep {
    pub inputs: Vec<usize>,
    pub output: usize,
    pub operation: Operation,
}

#[derive(Clone, Debug)]
pub struct InversionProblem {
    pub function_name: String,
    pub input_bits: usize,
    pub output_bits: usize,
    pub intermediate_nodes: usize,
    pub computation_graph: Vec<(usize, usize)>,
    pub steps: Vec<ComputationalStep>,
}

impl InversionProblem {
    pub fn new(
        function_name: &str,
        input_bits: usize,
        output_bits: usize,
        intermediate_nodes: usize,
        computation_graph: Vec<(usize, usize)>,
    ) -> Self {
        Self {
            function_name: function_name.to_string(),
            input_bits,
            output_bits,
            intermediate_nodes,
            computation_graph,
            steps: Vec::new(),
        }
    }

    pub fn total_vertices(&self) -> usize {
        self.input_bits + self.intermediate_nodes + self.output_bits
    }

    pub fn homological_complexity(&self) -> HomologicalClassification {
        let n_vertices = self.total_vertices();

        let homology = GraphHomology::compute(n_vertices, &self.computation_graph);

        let z2_result = z2_cohomology(n_vertices, &self.computation_graph);

        let is_one_way = homology.betti_1 > 0 || z2_result.h1_dimension > 0;

        let classification = if homology.betti_1 > 0 {
            OneWayClassification::HomologicallyHard
        } else if z2_result.h1_dimension > 0 {
            OneWayClassification::Z2CohomologicallyHard
        } else {
            OneWayClassification::PotentiallyInvertible
        };

        HomologicalClassification {
            betti_0: homology.betti_0,
            betti_1: homology.betti_1,
            euler_characteristic: homology.euler_characteristic,
            h1_z2_dimension: z2_result.h1_dimension,
            is_bipartite: z2_result.is_bipartite,
            h_of_l_f: homology.betti_1.max(z2_result.h1_dimension),
            is_one_way,
            classification,
        }
    }

    pub fn is_dag(&self) -> bool {
        use crate::ascent::algebra::lambdas::l023_1::graph_homology::DirectedCycleAnalysis;
        let analysis =
            DirectedCycleAnalysis::compute(self.total_vertices(), &self.computation_graph);
        analysis.is_dag
    }
}

#[derive(Clone, Debug)]
pub struct HomologicalClassification {
    pub betti_0: usize,

    pub betti_1: usize,

    pub euler_characteristic: isize,

    pub h1_z2_dimension: usize,

    pub is_bipartite: bool,

    pub h_of_l_f: usize,

    pub is_one_way: bool,

    pub classification: OneWayClassification,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OneWayClassification {
    HomologicallyHard,

    Z2CohomologicallyHard,

    PotentiallyInvertible,
}

impl std::fmt::Display for HomologicalClassification {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "h(L_f)={} [beta_0={}, beta_1={}, H^1(Z_2)={}] -> {:?}",
            self.h_of_l_f, self.betti_0, self.betti_1, self.h1_z2_dimension, self.classification
        )
    }
}

pub fn example_mixing_hash() -> InversionProblem {

    let mut edges = Vec::new();

    for i in 0..16 {
        edges.push((i, 16 + i * 2));
        edges.push((i, 16 + i * 2 + 1));
    }

    for i in 0..32 {
        let target = 16 + ((i + 7) % 32);
        edges.push((16 + i, target));
    }

    for i in 0..8 {
        edges.push((16 + i * 4, 48 + i));
        edges.push((16 + i * 4 + 1, 48 + i));
        edges.push((16 + i * 4 + 2, 48 + i));
        edges.push((16 + i * 4 + 3, 48 + i));
    }

    InversionProblem::new("MixingHash16to8", 16, 8, 32, edges)
}

pub fn example_bijection() -> InversionProblem {

    let edges: Vec<(usize, usize)> = (0..8).map(|i| (i, 8 + i)).collect();

    InversionProblem::new("SimpleBijection", 8, 8, 0, edges)
}

pub fn example_odd_cycle_compression() -> InversionProblem {

    let edges = vec![
        (0, 6),
        (1, 6),
        (2, 7),
        (3, 7),
        (4, 8),
        (5, 8),
        (6, 7),
        (7, 8),
        (8, 6),
        (6, 9),
        (7, 10),
        (8, 11),
    ];

    InversionProblem::new("OddCycleCompress", 6, 3, 3, edges)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mixing_hash_is_one_way() {
        let problem = example_mixing_hash();
        let classification = problem.homological_complexity();

        assert!(
            classification.betti_1 > 0,
            "Expected beta_1 > 0 for mixing hash, got {}",
            classification.betti_1
        );
        assert!(
            classification.is_one_way,
            "Expected mixing hash to be classified as one-way"
        );
        assert_eq!(
            classification.classification,
            OneWayClassification::HomologicallyHard
        );
    }

    #[test]
    fn test_bijection_is_invertible() {
        let problem = example_bijection();
        let classification = problem.homological_complexity();

        assert_eq!(
            classification.betti_1, 0,
            "Expected beta_1 = 0 for bijection"
        );
        assert_eq!(
            classification.h1_z2_dimension, 0,
            "Expected H^1(Z_2) = 0 for bijection"
        );
        assert!(!classification.is_one_way);
        assert_eq!(
            classification.classification,
            OneWayClassification::PotentiallyInvertible
        );
    }

    #[test]
    fn test_odd_cycle_is_z2_hard() {
        let problem = example_odd_cycle_compression();
        let classification = problem.homological_complexity();

        assert!(
            !classification.is_bipartite,
            "Expected non-bipartite graph for odd cycle"
        );
        assert!(
            classification.is_one_way,
            "Expected odd cycle compression to be one-way"
        );
    }

    #[test]
    fn test_h_of_l_f_is_max() {
        let problem = example_mixing_hash();
        let c = problem.homological_complexity();

        assert_eq!(
            c.h_of_l_f,
            c.betti_1.max(c.h1_z2_dimension),
            "h(L_f) should be max of beta_1 and H^1(Z_2) dimension"
        );
    }

    #[test]
    fn test_connected_function() {
        let problem = example_bijection();
        let c = problem.homological_complexity();

        assert_eq!(c.betti_0, 8, "Expected 8 decoupled components");
    }
}
