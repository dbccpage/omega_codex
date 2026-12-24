use super::monoidal::{CMatrix, C64};
use super::project::ProjectNormalized;

fn mat_to_vec(mat: &CMatrix) -> nalgebra::DVector<C64> {
    let d = mat.nrows();
    let mut v = nalgebra::DVector::zeros(d * d);
    for j in 0..d {
        for i in 0..d {
            v[i + j * d] = mat[(i, j)];
        }
    }
    v
}

fn vec_to_mat(vec: &nalgebra::DVector<C64>, d: usize) -> CMatrix {
    let mut mat = CMatrix::zeros(d, d);
    for j in 0..d {
        for i in 0..d {
            mat[(i, j)] = vec[i + j * d];
        }
    }
    mat
}

pub trait Step<A> {
    fn step(&self, a: &A) -> A;
}

pub trait Iterate<A>: Step<A> {
    fn iterate(&self, init: A, steps: usize) -> A
    where
        A: Clone,
    {
        (0..steps).fold(init, |state, _| self.step(&state))
    }

    fn trajectory(&self, init: A, steps: usize) -> Trajectory<A>
    where
        A: Clone,
    {
        let states = (0..steps)
            .scan(init, |state, _| {
                let current = state.clone();
                *state = self.step(state);
                Some(current)
            })
            .collect();

        Trajectory { states }
    }
}

impl<T, A> Iterate<A> for T where T: Step<A> {}

pub struct LiouvillianEvolution {
    pub generator: CMatrix,
    pub dt: f64,
}

impl Step<CMatrix> for LiouvillianEvolution {
    fn step(&self, rho: &CMatrix) -> CMatrix {
        let d = rho.nrows();
        let rho_vec = mat_to_vec(rho);
        let exp_l = self.generator.map(|z| z * self.dt).exp();
        let next = vec_to_mat(&(exp_l * rho_vec), d);
        next.project_normalized()
    }
}

pub struct Trajectory<A> {
    pub states: Vec<A>,
}
