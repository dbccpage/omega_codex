/// A task sheaf edge: two configurations that a process cannot distinguish.
/// The coboundary map checks whether their assigned outputs agree.
#[derive(Debug, Clone)]
pub struct SheafEdge {
    /// Index of configuration g (column in coboundary matrix)
    pub config_g: usize,
    /// Index of configuration h (column in coboundary matrix)
    pub config_h: usize,
    /// Process ID that cannot distinguish g from h
    pub process_id: usize,
}
