//! --- yaml
//! title: optic
//! file_name: optic.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/optic.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use pyo3::prelude::*;
use serde_json::{Value, json};
use std::str::FromStr;

/// Λ_optic: Master Bi-Directional Access Kernel
/// Implements basic Lens/Prism operations for JSON structures.
#[pyclass]
pub struct JsonOptic {
    path: String,
}

#[pymethods]
impl JsonOptic {
    #[new]
    fn new(path: String) -> Self {
        JsonOptic { path }
    }

    /// Focus on a value (Lens Get)
    fn get(&self, json_str: String) -> PyResult<Option<String>> {
        let v: Value = serde_json::from_str(&json_str)
            .map_err(|e| PyErr::new::<pyo3::exceptions::PyValueError, _>(e.to_string()))?;

        let parts: Vec<&str> = self.path.split('.').collect();
        let mut current = &v;

        for part in parts {
            if part.is_empty() { continue; }
            match current {
                Value::Object(map) => {
                    if let Some(val) = map.get(part) {
                        current = val;
                    } else {
                        return Ok(None);
                    }
                }
                Value::Array(arr) => {
                    if let Ok(idx) = part.parse::<usize>() {
                        if let Some(val) = arr.get(idx) {
                            current = val;
                        } else {
                            return Ok(None);
                        }
                    } else {
                        return Ok(None);
                    }
                }
                _ => return Ok(None),
            }
        }

        Ok(Some(current.to_string()))
    }

    /// Modify a value (Lens Set)
    fn set(&self, json_str: String, value_json: String) -> PyResult<String> {
        let mut root: Value = serde_json::from_str(&json_str)
            .map_err(|e| PyErr::new::<pyo3::exceptions::PyValueError, _>(format!("Invalid root JSON: {}", e)))?;
        
        // If value_json is valid JSON, parse it; otherwise treat as string?
        // Let's assume input is a JSON string representation of the value.
        let new_val: Value = serde_json::from_str(&value_json)
             .unwrap_or_else(|_| Value::String(value_json));

        let parts: Vec<&str> = self.path.split('.').collect();
        if parts.is_empty() {
            return Ok(new_val.to_string());
        }

        self.recursive_set(&mut root, &parts, new_val)?;

        Ok(root.to_string())
    }
}

impl JsonOptic {
    fn recursive_set(&self, current: &mut Value, parts: &[&str], new_val: Value) -> PyResult<()> {
        if parts.is_empty() {
            *current = new_val;
            return Ok(());
        }

        let key = parts[0];
        let rest = &parts[1..];

        match current {
            Value::Object(map) => {
                if !map.contains_key(key) {
                    // Auto-vivify object structure if missing? 
                    // For a Lens, strictness suggests failure, but for "Prism building", maybe creation.
                    // Let's create an object or null placeholder.
                    // simpler: just insert null/object
                    // If rest is not empty, we need an object/array at 'key'.
                    // If prompt implies strict lens, we should error or return original.
                    // "zoom in... modify... reassemble" usually implies the structure exists.
                    // But "build" implies Prism.
                    // Let's implement auto-vivify for Object keys.
                     map.insert(key.to_string(), json!({}));
                }
                
                if let Some(next) = map.get_mut(key) {
                    self.recursive_set(next, rest, new_val)?;
                }
            }
            Value::Array(arr) => {
                if let Ok(idx) = key.parse::<usize>() {
                    if idx < arr.len() {
                        self.recursive_set(&mut arr[idx], rest, new_val)?;
                    } else {
                         // Cannot auto-expand array easily without filling gaps
                         return Err(PyErr::new::<pyo3::exceptions::PyIndexError, _>(
                             format!("Index {} out of bounds", idx)
                         ));
                    }
                } else {
                    return Err(PyErr::new::<pyo3::exceptions::PyValueError, _>(
                        format!("Invalid array index: {}", key)
                    ));
                }
            }
            _ => {
                 // We are trying to traverse into a primitive.
                 // This acts as a Prism failure or we overwrite?
                 // Let's error for now.
                 return Err(PyErr::new::<pyo3::exceptions::PyTypeError, _>(
                     format!("Cannot traverse into primitive at key '{}'", key)
                 ));
            }
        }
        Ok(())
    }
}
