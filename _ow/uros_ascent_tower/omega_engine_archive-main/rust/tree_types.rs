use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RecursiveTree<T> {
    pub value: T,
    pub children: Vec<RecursiveTree<T>>,
}
