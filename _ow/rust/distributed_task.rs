use serde::{Deserialize, Serialize};
use crate::obstruction_engine::types::distributed::TaskId;
use crate::obstruction_engine::engine::distributed_action::DistributedAction;
// use crate::obstruction_engine::types::distributed::MultiScaleSystem;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DistributedTask {
    pub task_id: TaskId,
    // pub base_state: MultiScaleSystem, // Stripped unresolved legacy
    pub action: DistributedAction,
}
