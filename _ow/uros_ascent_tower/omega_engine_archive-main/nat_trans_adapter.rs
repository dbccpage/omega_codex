use std::collections::HashMap;

use crate::obstruction_engine::types::NatTrans;

pub fn identity(functor_name: &str, objects: &[&str]) -> NatTrans {
    let components: HashMap<String, String> = objects
        .iter()
        .map(|object| (object.to_string(), format!("id_{object}")))
        .collect();

    NatTrans::new(
        &format!("id_{functor_name}"),
        functor_name,
        functor_name,
        components,
    )
}
