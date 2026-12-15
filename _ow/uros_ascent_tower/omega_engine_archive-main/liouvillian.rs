//! Algebraic Lindblad operator construction.
//!
//! This module is not a reasoning engine, generator, evaluator, or acceptance
//! layer. It builds Liouvillian evolution data from physical parameters and
//! returns an evolution operator. The resulting dynamics must remain
//! observational with respect to the structural `Phi/Xi` truth path.

use super::operators::{JumpAlgebra, LindbladParams};
use crate::obstruction_engine::algebra::quip::evolution::LiouvillianEvolution;
use crate::obstruction_engine::algebra::quip::monoidal::Monoidal;
use crate::obstruction_engine::algebra::quip::monoidal::{CMatrix, C64};

pub struct Hamiltonian;

impl Hamiltonian {
    pub fn diagonal(dim: usize, params: &LindbladParams) -> CMatrix {
        if params.detuning != 0.0 {
            let mut h = CMatrix::zeros(dim, dim);
            (0..dim).for_each(|i| h[(i, i)] = C64::new(params.detuning * i as f64, 0.0));
            h
        } else {
            CMatrix::zeros(dim, dim)
        }
    }
}

pub struct Liouvillian {
    generator: CMatrix,
}

impl Liouvillian {
    pub fn from_params(dim: usize, params: &LindbladParams) -> Self {
        let h = Hamiltonian::diagonal(dim, params);
        let jumps = JumpAlgebra::build(dim, params);
        Self {
            generator: Self::build(dim, &h, &jumps),
        }
    }

    pub fn build(dim: usize, h: &CMatrix, jumps: &[CMatrix]) -> CMatrix {
        let id = CMatrix::identity(dim, dim);
        let iunit = C64::new(0.0, 1.0);

        let commutator = (id.tensor(h) - h.transpose().tensor(&id)) * (-iunit);

        let dissipator = jumps
            .iter()
            .fold(CMatrix::zeros(dim * dim, dim * dim), |acc, l| {
                let l_dag = l.adjoint();
                let l_star = l.conjugate();
                let l_dag_l = &l_dag * l;

                acc + l_star.tensor(l)
                    + id.tensor(&l_dag_l) * C64::new(-0.5, 0.0)
                    + l_dag_l.transpose().tensor(&id) * C64::new(-0.5, 0.0)
            });

        commutator + dissipator
    }

    pub fn evolution(&self, dt: f64) -> LiouvillianEvolution {
        LiouvillianEvolution {
            generator: self.generator.clone(),
            dt,
        }
    }
}
