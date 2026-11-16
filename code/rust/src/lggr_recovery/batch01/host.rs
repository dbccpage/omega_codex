//! Host elimination rule over a finite hypothesis table.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    Accept,
    Reject,
    Defer,
    ModelMismatch,
}

pub struct Space {
    pub predicted: Vec<Vec<u8>>,
    pub verdict: Vec<bool>,
}

impl Space {
    pub fn alive(&self, obs: &[(usize, u8)]) -> Vec<usize> {
        (0..self.verdict.len())
            .filter(|h| obs.iter().all(|(c, r)| self.predicted[*h][*c] == *r))
            .collect()
    }

    pub fn host_rule(&self, obs: &[(usize, u8)]) -> Decision {
        let live = self.alive(obs);
        if live.is_empty() {
            return Decision::ModelMismatch;
        }
        let pass = live.iter().filter(|h| self.verdict[**h]).count();
        if pass == live.len() {
            Decision::Accept
        } else if pass == 0 {
            Decision::Reject
        } else {
            Decision::Defer
        }
    }

    pub fn verdict_pairs(&self, live: &[usize]) -> usize {
        let p = live.iter().filter(|h| self.verdict[**h]).count();
        p * (live.len() - p)
    }
}
