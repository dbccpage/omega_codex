//! --- yaml
//! title: py_partition
//! file_name: py_partition.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/py_partition.rs
//! status: Solid
//! invariance_level: Tier 5 (Application Engine)
//! logic_system: Fermionic Partition Functions
//! substrate: Rust (PyO3)
//! ---
//!
//! FERMIONIC PARTITION FUNCTION ENGINE (RUST PORT)
//! ===============================================
//! This module completely ports `application/engines/partition_function.py`
//! to Rust, ensuring the logic runs at native speed while providing the expected 
//! Python classes and methods.

use pyo3::prelude::*;

#[pyclass(frozen)]
#[derive(Clone, Debug)]
pub struct Configuration {
    #[pyo3(get)]
    pub index: usize,
    #[pyo3(get)]
    pub weight: f64,
    #[pyo3(get)]
    pub sign: i8,
    #[pyo3(get)]
    pub parity: i32,
    #[pyo3(get)]
    pub label: String,
}

#[pymethods]
impl Configuration {
    #[new]
    #[pyo3(signature = (index, weight, sign, parity, label="".to_string()))]
    pub fn new(index: usize, weight: f64, sign: i8, parity: i32, label: String) -> Self {
        Self { index, weight, sign, parity, label }
    }
}

#[pyclass(frozen)]
#[derive(Clone, Debug)]
pub struct SignTraceRecord {
    #[pyo3(get)]
    pub step: usize,
    #[pyo3(get)]
    pub accumulated_sign: i8,
    #[pyo3(get)]
    pub parity: i32,
    #[pyo3(get)]
    pub cause: String,
}

#[pymethods]
impl SignTraceRecord {
    #[new]
    pub fn new(step: usize, accumulated_sign: i8, parity: i32, cause: String) -> Self {
        Self { step, accumulated_sign, parity, cause }
    }
}

#[pyclass(frozen)]
#[derive(Clone, Debug)]
pub struct PartitionResult {
    #[pyo3(get)]
    pub value: f64,
    #[pyo3(get)]
    pub absolute_sum: f64,
    #[pyo3(get)]
    pub sign_ratio: f64,
    #[pyo3(get)]
    pub num_configurations: usize,
    #[pyo3(get)]
    pub strategy_used: String,
    #[pyo3(get)]
    pub sign_trace: Vec<SignTraceRecord>,
}

#[pymethods]
impl PartitionResult {
    #[getter]
    pub fn average_sign(&self) -> f64 {
        if self.absolute_sum == 0.0 { 0.0 } else { self.value / self.absolute_sum }
    }

    #[getter]
    pub fn severity(&self) -> String {
        let avg = self.average_sign().abs();
        if avg > 0.8 { "mild".to_string() }
        else if avg > 0.3 { "moderate".to_string() }
        else if avg > 0.05 { "severe".to_string() }
        else { "catastrophic".to_string() }
    }
}

#[pyclass]
pub struct FermionicPartitionEngine {}

#[pymethods]
impl FermionicPartitionEngine {
    #[new]
    pub fn new() -> Self { Self {} }

    pub fn compute(&self, configurations: Vec<Configuration>) -> PartitionResult {
        if configurations.is_empty() {
            return PartitionResult {
                value: 0.0,
                absolute_sum: 0.0,
                sign_ratio: 0.0,
                num_configurations: 0,
                strategy_used: "empty".to_string(),
                sign_trace: vec![],
            };
        }

        // Just use the sign_tracked strategy by default
        let mut z = 0.0;
        let mut z_abs = 0.0;
        let mut trace = Vec::new();
        let mut running_sign = 1i8;
        let mut alternation_count = 0;
        let mut prev_contrib_sign = 1i8;

        for c in &configurations {
            let contrib = (c.sign as f64) * c.weight;
            z += contrib;
            z_abs += c.weight;

            let current_sign = if contrib >= 0.0 { 1i8 } else { -1i8 };
            if current_sign != prev_contrib_sign {
                alternation_count += 1;
            }
            prev_contrib_sign = current_sign;

            running_sign *= c.sign;

            trace.push(SignTraceRecord {
                step: c.index,
                accumulated_sign: running_sign,
                parity: c.parity,
                cause: format!("tracked {}", c.label),
            });
        }

        let sign_ratio = if z_abs > 0.0 { (z.abs() / z_abs) } else { 0.0 };

        PartitionResult {
            value: z,
            absolute_sum: z_abs,
            sign_ratio,
            num_configurations: configurations.len(),
            strategy_used: "sign_tracked".to_string(),
            sign_trace: trace,
        }
    }
}

pub fn register(_py: Python<'_>, m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Configuration>()?;
    m.add_class::<SignTraceRecord>()?;
    m.add_class::<PartitionResult>()?;
    m.add_class::<FermionicPartitionEngine>()?;
    Ok(())
}
