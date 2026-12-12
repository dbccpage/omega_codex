//! Skill-operad decisions through the runtime seam. AuthorityEffect: None.
//!
//! `operad_compose` answers the smallest typed op tree from ordered inputs to a
//! goal port (`omega_operads::compose`); a refusal is a decided result with
//! `status: REFUSED`. `skill_listing_check` judges the model skill listing
//! (`omega_operads::skill_listing`). `op_inventory_check` runs the op inventory
//! checks OI2 to OI7 (`omega_operads::op_inventory`). None grants execution authority.

use super::*;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    let answer = match action {
        "operad_compose" => omega_operads::compose::compose_request(&req.payload),
        "skill_listing_check" => omega_operads::skill_listing::check_request(&req.payload),
        "op_inventory_check" => omega_operads::op_inventory::check_request(&req.payload),
        _ => return outcome_err(action, format!("unsupported runtime action: {action}")),
    };
    match answer {
        Ok(value) => outcome_ok(action, value),
        Err(error) => outcome_err(action, error),
    }
}
