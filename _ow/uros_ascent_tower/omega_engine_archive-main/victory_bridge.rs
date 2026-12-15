use pyo3::prelude::*;
use pyo3::types::{PyAny, PyDict, PyList};
use serde_json::json;
use crate::obstruction_engine::policies::hypothesis::{Observation, Query};
use crate::obstruction_engine::policies::eval_engine::{query_from_sequence_tail, sliding_window_observations};
use crate::obstruction_engine::policies::search;
#[pyclass(frozen, name = "HypothesisResult")]
#[derive(Debug, Clone)]
pub struct PyHypothesisResult {
    #[pyo3(get)]
    pub answer: f64,
    #[pyo3(get)]
    pub hypothesis_name: String,
    #[pyo3(get)]
    pub phi_score: f64,
    #[pyo3(get)]
    pub is_diamond: bool,
    #[pyo3(get)]
    pub total_hypotheses: usize,
}
#[pymethods]
impl PyHypothesisResult {
    fn __repr__(&self) -> String {
        let verdict = if self.is_diamond { "DIAMOND" } else { "COAL" };
        format!(
            "HypothesisResult({}: {} → {:.1}, Φ={:.2})",
            verdict, self.hypothesis_name, self.answer, self.phi_score
        )
    }
}
fn extract_observations(any: &Bound<'_, PyAny>) -> PyResult<Vec<Observation>> {
    if let Ok(triples) = any.extract::<Vec<(f64, f64, f64)>>() {
        return Ok(triples
            .into_iter()
            .map(|(a, b, output)| Observation {
                inputs: vec![a, b],
                output,
            })
            .collect());
    }
    if let Ok(pairs) = any.extract::<Vec<(Vec<f64>, f64)>>() {
        return Ok(pairs
            .into_iter()
            .map(|(inputs, output)| Observation { inputs, output })
            .collect());
    }
    let list = any.downcast::<PyList>()?;
    let mut observations = Vec::with_capacity(list.len());
    for item in list.iter() {
        if let Ok(dict) = item.downcast::<PyDict>() {
            let inputs = dict
                .get_item("inputs")?
                .ok_or_else(|| {
                    pyo3::exceptions::PyValueError::new_err("observation missing `inputs`")
                })?
                .extract::<Vec<f64>>()?;
            let output = dict
                .get_item("output")?
                .ok_or_else(|| {
                    pyo3::exceptions::PyValueError::new_err("observation missing `output`")
                })?
                .extract::<f64>()?;
            observations.push(Observation { inputs, output });
        } else if let Ok((inputs, output)) = item.extract::<(Vec<f64>, f64)>() {
            observations.push(Observation { inputs, output });
        } else if let Ok((a, b, output)) = item.extract::<(f64, f64, f64)>() {
            observations.push(Observation {
                inputs: vec![a, b],
                output,
            });
        } else {
            return Err(pyo3::exceptions::PyValueError::new_err(
                "unsupported observation format",
            ));
        }
    }
    Ok(observations)
}
fn extract_query(dict: &Bound<'_, PyDict>) -> PyResult<Option<Query>> {
    let Some(query_obj) = dict.get_item("query")? else {
        return Ok(None);
    };
    if let Ok(inputs) = query_obj.extract::<Vec<f64>>() {
        return Ok(Some(Query { inputs }));
    }
    if let Ok((a, b)) = query_obj.extract::<(f64, f64)>() {
        return Ok(Some(Query { inputs: vec![a, b] }));
    }
    Err(pyo3::exceptions::PyValueError::new_err(
        "`query` must be a sequence of floats",
    ))
}
#[pyfunction]
#[pyo3(name = "hypothesis_solve")]
pub fn py_hypothesis_solve(
    examples: Vec<(f64, f64, f64)>,
    query_a: f64,
    query_b: f64,
) -> PyResult<PyHypothesisResult> {
    let observations: Vec<Observation> = examples
        .iter()
        .map(|&(a, b, r)| Observation {
            inputs: vec![a, b],
            output: r,
        })
        .collect();
    let query = Query {
        inputs: vec![query_a, query_b],
    };
    let space_size = search::generate_exprs(3).len();
    let (answer, name, phi_score) = search::solve(&observations, &query);
    Ok(PyHypothesisResult {
        answer,
        hypothesis_name: name,
        phi_score,
        is_diamond: search::is_diamond(phi_score),
        total_hypotheses: space_size,
    })
}
#[pyfunction]
#[pyo3(name = "hypothesis_rank")]
pub fn py_hypothesis_rank(examples: Vec<(f64, f64, f64)>) -> PyResult<Vec<(String, f64)>> {
    let observations: Vec<Observation> = examples
        .iter()
        .map(|&(a, b, r)| Observation {
            inputs: vec![a, b],
            output: r,
        })
        .collect();
    Ok(search::rank_hypotheses(&observations, 5, 64))
}
#[pyfunction]
#[pyo3(name = "synthesize_expr")]
pub fn py_synthesize_expr(data: PyObject) -> PyResult<String> {
    Python::with_gil(|py| {
        let bound = data.bind(py);
        let dict = bound.downcast::<PyDict>()?;
        let max_size = dict
            .get_item("max_size")?
            .map(|value| value.extract::<usize>())
            .transpose()?
            .unwrap_or(5);
        let beam_width = dict
            .get_item("beam_width")?
            .map(|value| value.extract::<usize>())
            .transpose()?
            .unwrap_or(64);
        let region_mask = dict
            .get_item("region_mask")?
            .map(|value| value.extract::<u64>())
            .transpose()?
            .unwrap_or(0);
        let (observations, query) = if let Some(observations_obj) = dict.get_item("observations")? {
            (
                extract_observations(&observations_obj)?,
                extract_query(dict)?,
            )
        } else if let Some(sequence_obj) = dict.get_item("sequence")? {
            let sequence = sequence_obj.extract::<Vec<f64>>()?;
            let window = dict
                .get_item("window")?
                .map(|value| value.extract::<usize>())
                .transpose()?
                .unwrap_or(2);
            (
                sliding_window_observations(&sequence, window),
                extract_query(dict)?.or_else(|| query_from_sequence_tail(&sequence, window)),
            )
        } else {
            return Err(pyo3::exceptions::PyValueError::new_err(
                "expected `observations` or `sequence`",
            ));
        };
        if observations.is_empty() {
            return Err(pyo3::exceptions::PyValueError::new_err(
                "no observations available for synthesis",
            ));
        }
        let result = search::synthesize_scored(&observations, max_size, beam_width, region_mask)
            .ok_or_else(|| {
                pyo3::exceptions::PyValueError::new_err("failed to synthesize expression")
            })?;
        let prediction = query.as_ref().map(|query| result.expr.eval(&query.inputs));
        Ok(json!({
            "expr": result.expr.to_string(),
            "prediction": prediction,
            "phi": result.phi,
            "phi_total": result.phi_total,
            "complexity": result.expr.complexity(),
        })
        .to_string())
    })
}
pub fn register(m: &Bound<'_, pyo3::types::PyModule>) -> PyResult<()> {
    m.add_class::<PyHypothesisResult>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_hypothesis_solve, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_hypothesis_rank, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_synthesize_expr, m)?)?;
    Ok(())
}
