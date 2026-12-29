//! Skill-operad decisions through the runtime seam. AuthorityEffect: None.
//!
//! `operad_compose` answers the smallest typed op tree from ordered inputs to a
//! goal port (`operads::compose`); a refusal is a decided result with
//! `status: REFUSED`. `skill_listing_check` judges the model skill listing
//! (`operads::skill_listing`). `op_inventory_check` runs the op inventory
//! checks OI2 to OI7 (`operads::op_inventory`). None grants execution authority.

use super::*;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    let answer = match action {
        "operad_compose" => operads::compose::compose_request(&req.payload),
        "skill_listing_check" => operads::skill_listing::check_request(&req.payload),
        "op_inventory_check" => operads::op_inventory::check_request(&req.payload),
        _ => return outcome_err(action, format!("unsupported runtime action: {action}")),
    };
    match answer {
        Ok(value) => outcome_ok(action, value),
        Err(error) => outcome_err(action, error),
    }
}
