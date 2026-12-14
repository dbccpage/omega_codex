#![forbid(unsafe_code)]

mod demand;
use serde_json::{json, Map, Value};

fn exact(map: &Map<String, Value>, keys: &[&str]) -> Result<(), String> {
    for key in keys {
        if !map.contains_key(*key) {
            return Err(format!("missing property: {key}"));
        }
    }
    for key in map.keys() {
        if !keys.contains(&key.as_str()) {
            return Err(format!("extra property: {key}"));
        }
    }
    Ok(())
}

fn success(row: Value) -> Value {
    json!({
        "ok": true, "row": row, "authority_effect": "None", "authorized_by": null,
        "historical_rows_updated": false, "socket_opened": false, "env_read": false,
        "prompt_template_loaded": false, "model_called": false,
        "cross_version_mining_equivalence": false, "next_w_1": "OPEN"
    })
}

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    if cmd != "tower" {
        return Err(format!("unknown command: {cmd}"));
    }
    let map = body.as_object().ok_or("body must be an object")?;
    exact(map, &["op", "move", "change", "s", "d", "b"])?;
    let op = map["op"].as_str().ok_or("op must be a string")?;
    if op != "move" {
        return Err(format!("unknown op: {op}"));
    }
    let requested = map["move"].as_str().ok_or("move must be a string")?;
    if !matches!(requested, "discharge" | "build" | "enlarge" | "refuse") {
        return Err("UNKNOWN_MOVE".into());
    }
    let actual = match map["change"].as_str() {
        Some("none") => requested,
        Some("xrx") => "refuse",
        _ => return Err("UNKNOWN_CHANGE".into()),
    };
    let s = demand::parse(&map["s"])?;
    let d = demand::parse(&map["d"])?;
    let b = demand::parse(&map["b"])?;
    let write = matches!(actual, "discharge" | "build");
    let next = if write {
        let rational = ["s", "d", "b"].iter().any(|key| map[*key].is_object());
        demand::encode(&(s - d + b), rational)?
    } else {
        map["s"].clone()
    };
    Ok(success(
        json!({"requested_move":requested, "move":actual, "change":map["change"],
        "s":map["s"],"d":map["d"],"b":map["b"],"demand":next,"demand_step_written":write}),
    ))
}

#[cfg(test)]
mod tests;
