#![forbid(unsafe_code)]

use serde_json::{json, Value};

fn success(row: Value) -> Value {
    json!({
        "ok": true, "row": row, "authority_effect": "None", "authorized_by": null,
        "historical_rows_updated": false, "socket_opened": false, "env_read": false,
        "prompt_template_loaded": false, "model_called": false,
        "cross_version_mining_equivalence": false, "next_w_1": "OPEN"
    })
}

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    if cmd != "collapse" {
        return Err(format!("unknown command: {cmd}"));
    }
    let items = body.as_array().ok_or("body must be an array")?;
    if items.is_empty() {
        return Err("EMPTY_LABEL_LIST".into());
    }
    let mut labels = Vec::with_capacity(items.len());
    for item in items {
        let label = item
            .as_str()
            .filter(|text| !text.is_empty())
            .ok_or("NONEMPTY_LABEL_REQUIRED")?;
        labels.push(label);
    }
    labels.dedup();
    Ok(success(json!({"labels":labels})))
}

#[cfg(test)]
mod tests;
