//! --- yaml
//! title: hott_kernel_v3
//! file_name: hott_kernel_v3.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/hott_kernel_v3.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use pyo3::prelude::*;
use pyo3::exceptions::PyValueError;
use std::collections::VecDeque;

#[derive(Debug, Clone, PartialEq)]
pub enum PathTag {
    Refl,
    Loop,
    Concat,
    Inv,
    Ap,
}

impl IntoPy<PyObject> for PathTag {
    fn into_py(self, py: Python) -> PyObject {
        match self {
            PathTag::Refl => "refl".into_py(py),
            PathTag::Loop => "loop".into_py(py),
            PathTag::Concat => "concat".into_py(py),
            PathTag::Inv => "inv".into_py(py),
            PathTag::Ap => "ap".into_py(py),
        }
    }
}

impl<'a> FromPyObject<'a> for PathTag {
    fn extract(ob: &'a PyAny) -> PyResult<Self> {
        let tag_str: String = ob.extract()?;
        match tag_str.as_str() {
            "refl" => Ok(PathTag::Refl),
            "loop" => Ok(PathTag::Loop),
            "concat" => Ok(PathTag::Concat),
            "inv" => Ok(PathTag::Inv),
            "ap" => Ok(PathTag::Ap),
            _ => Err(PyValueError::new_err(format!("Unknown path tag: {}", tag_str))),
        }
    }
}

#[derive(Debug, Clone)]
#[pyclass]
pub struct HottPath {
    #[pyo3(get)]
    pub src: String,
    #[pyo3(get)]
    pub tgt: String,
    #[pyo3(get)]
    pub tag: PathTag,
    pub data: Option<Box<HottPath>>, // For Inv
    pub sub_paths: Vec<HottPath>,    // For Concat, Ap
}

impl HottPath {
    fn new(src: String, tgt: String, tag: PathTag) -> Self {
        HottPath {
            src,
            tgt,
            tag,
            data: None,
            sub_paths: Vec::new(),
        }
    }
}

#[pymethods]
impl HottPath {
    #[new]
    pub fn new_py(src: String, tgt: String, tag: PathTag, data: Option<PyObject>, sub_paths: Vec<HottPath>) -> PyResult<Self> {
        let mut path = HottPath::new(src, tgt, tag);

        match path.tag {
            PathTag::Inv => {
                if let Some(d) = data {
                    let inner_path: HottPath = d.extract()?;
                    path.data = Some(Box::new(inner_path));
                } else {
                    return Err(PyValueError::new_err("PathTag::Inv requires data"));
                }
            }
            PathTag::Concat => {
                if sub_paths.len() != 2 {
                    return Err(PyValueError::new_err("PathTag::Concat requires exactly two sub-paths"));
                }
                path.sub_paths = sub_paths;
            }
            PathTag::Ap => {
                if sub_paths.len() != 2 {
                    return Err(PyValueError::new_err("PathTag::Ap requires exactly two sub-paths (f, p)"));
                }
                path.sub_paths = sub_paths;
            }
            _ => {}
        }
        Ok(path)
    }

    pub fn __repr__(&self) -> String {
        match self.tag {
            PathTag::Refl => format!("refl({})", self.src),
            PathTag::Loop => "loop".to_string(),
            PathTag::Concat => {
                format!("({} · {})", self.sub_paths[0].__repr__(), self.sub_paths[1].__repr__())
            }
            PathTag::Inv => format!("({})⁻¹", self.data.as_ref().unwrap().__repr__()),
            PathTag::Ap => "ap(...)".to_string(), // Simplified representation
        }
    }

    pub fn __str__(&self) -> String {
        self.__repr__()
    }
}

pub const BASE: &str = "base";

#[pyfunction]
pub fn refl(a: String) -> HottPath {
    HottPath::new(a.clone(), a, PathTag::Refl)
}

#[pyfunction]
pub fn concat(p: &HottPath, q: &HottPath) -> PyResult<HottPath> {
    if p.tgt != q.src {
        return Err(PyValueError::new_err(format!("Cannot compose: {} != {}", p.tgt, q.src)));
    }

    match (&p.tag, &q.tag) {
        (PathTag::Refl, _) => Ok(q.clone()),
        (_, PathTag::Refl) => Ok(p.clone()),
        _ => Ok(HottPath {
            src: p.src.clone(),
            tgt: q.tgt.clone(),
            tag: PathTag::Concat,
            data: None,
            sub_paths: vec![p.clone(), q.clone()],
        }),
    }
}

#[pyfunction]
pub fn inv(p: &HottPath) -> HottPath {
    match p.tag {
        PathTag::Refl => refl(p.src.clone()),
        PathTag::Inv => *p.data.as_ref().unwrap().clone(), // (p⁻¹)⁻¹ = p
        _ => HottPath {
            src: p.tgt.clone(),
            tgt: p.src.clone(),
            tag: PathTag::Inv,
            data: Some(Box::new(p.clone())),
            sub_paths: Vec::new(),
        },
    }
}

#[pyfunction]
pub fn loop_power(n: i32, base_pt: String, loop_path: &HottPath) -> PyResult<HottPath> {
    if loop_path.tag != PathTag::Loop || loop_path.src != base_pt || loop_path.tgt != base_pt {
        return Err(PyValueError::new_err("loop_path must be a valid loop at base_pt"));
    }

    if n == 0 {
        Ok(refl(base_pt))
    } else if n > 0 {
        let mut result = loop_path.clone();
        for _ in 0..(n - 1) {
            result = concat(&result, loop_path)?;
        }
        Ok(result)
    } else {
        let l_inv = inv(loop_path);
        let mut result = l_inv.clone();
        for _ in 0..(-n - 1) {
            result = concat(&result, &l_inv)?;
        }
        Ok(result)
    }
}

#[pyfunction]
pub fn s1_base() -> String {
    BASE.to_string()
}

#[pyfunction]
pub fn s1_loop() -> HottPath {
    Path::new(BASE.to_string(), BASE.to_string(), PathTag::Loop)
}

// Helper for transport_cover
fn _transport_inv(p: &HottPath, n: i32) -> PyResult<i32> {
    match p.tag {
        PathTag::Refl => Ok(n),
        PathTag::Loop => Ok(n - 1),
        PathTag::Inv => transport_cover(&p.data.as_ref().unwrap(), n),
        PathTag::Concat => {
            let p1 = &p.sub_paths[0];
            let p2 = &p.sub_paths[1];
            _transport_inv(p1, _transport_inv(p2, n)?)
        }
        PathTag::Ap => Err(PyValueError::new_err("Cannot invert transport for ap paths")),
    }
}

#[pyfunction]
pub fn transport_cover(p: &HottPath, n: i32) -> PyResult<i32> {
    match p.tag {
        PathTag::Refl => Ok(n),
        PathTag::Loop => Ok(n + 1),
        PathTag::Inv => {
            let inner = p.data.as_ref().unwrap();
            if inner.tag == PathTag::Loop {
                Ok(n - 1)
            } else {
                _transport_inv(inner, n)
            }
        }
        PathTag::Concat => {
            let p1 = &p.sub_paths[0];
            let p2 = &p.sub_paths[1];
            transport_cover(p2, transport_cover(p1, n)?)
        }
        PathTag::Ap => Err(PyValueError::new_err("ap paths not directly transportable on cover")),
    }
}

#[pyfunction]
pub fn encode(p: &HottPath) -> PyResult<i32> {
    if p.src != BASE || p.tgt != BASE {
        return Err(PyValueError::new_err("encode requires a loop at base"));
    }
    transport_cover(p, 0)
}

#[pyfunction]
pub fn decode(n: i32) -> PyResult<HottPath> {
    loop_power(n, BASE.to_string(), &s1_loop())
}

#[pyfunction]
pub fn verify_encode_decode_roundtrip(n: i32) -> PyResult<bool> {
    let decoded_path = decode(n)?;
    let encoded_back = encode(&decoded_path)?;
    Ok(encoded_back == n)
}

#[pyfunction]
pub fn verify_decode_encode_roundtrip(p: &HottPath) -> PyResult<bool> {
    if p.src != BASE || p.tgt != BASE {
        return Err(PyValueError::new_err("Path must be a loop at base for verification"));
    }
    let n = encode(p)?;
    let q = decode(n)?;
    let encoded_q = encode(&q)?;
    Ok(encoded_q == n)
}

#[pymodule]
pub fn hott_kernel(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<HottPath>()?;
    m.add_function(wrap_pyfunction!(refl, m)?)?;
    m.add_function(wrap_pyfunction!(concat, m)?)?;
    m.add_function(wrap_pyfunction!(inv, m)?)?;
    m.add_function(wrap_pyfunction!(loop_power, m)?)?;
    m.add_function(wrap_pyfunction!(s1_base, m)?)?;
    m.add_function(wrap_pyfunction!(s1_loop, m)?)?;
    m.add_function(wrap_pyfunction!(transport_cover, m)?)?;
    m.add_function(wrap_pyfunction!(encode, m)?)?;
    m.add_function(wrap_pyfunction!(decode, m)?)?;
    m.add_function(wrap_pyfunction!(verify_encode_decode_roundtrip, m)?)?;
    m.add_function(wrap_pyfunction!(verify_decode_encode_roundtrip, m)?)?;

    // Add constants
    m.add("BASE", BASE)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_refl() {
        let p = refl("a".to_string());
        assert_eq!(p.src, "a");
        assert_eq!(p.tgt, "a");
        assert_eq!(p.tag, PathTag::Refl);
    }

    #[test]
    fn test_concat_refl_left() {
        let p = refl("a".to_string());
        let q = loop_power(1, "a".to_string(), &s1_loop()).unwrap();
        let r = concat(&p, &q).unwrap();
        assert_eq!(r.tag, PathTag::Loop);
        assert_eq!(r.src, "a");
        assert_eq!(r.tgt, "a");
    }

    #[test]
    fn test_concat_refl_right() {
        let p = loop_power(1, "a".to_string(), &s1_loop()).unwrap();
        let q = refl("a".to_string());
        let r = concat(&p, &q).unwrap();
        assert_eq!(r.tag, PathTag::Loop);
        assert_eq!(r.src, "a");
        assert_eq!(r.tgt, "a");
    }

    #[test]
    fn test_concat_loops() {
        let loop_a = s1_loop();
        let loop_a_inv = inv(&loop_a);
        let concat_loop = concat(&loop_a, &loop_a).unwrap();
        let concat_inv_loop = concat(&loop_a_inv, &loop_a_inv).unwrap();

        assert_eq!(concat_loop.tag, PathTag::Concat);
        assert_eq!(concat_loop.sub_paths.len(), 2);
        assert_eq!(concat_loop.sub_paths[0].tag, PathTag::Loop);
        assert_eq!(concat_loop.sub_paths[1].tag, PathTag::Loop);

        assert_eq!(concat_inv_loop.tag, PathTag::Concat);
        assert_eq!(concat_inv_loop.sub_paths.len(), 2);
        assert_eq!(concat_inv_loop.sub_paths[0].tag, PathTag::Inv);
        assert_eq!(concat_inv_loop.sub_paths[1].tag, PathTag::Inv);
    }

    #[test]
    fn test_inv() {
        let p = loop_power(1, BASE.to_string(), &s1_loop()).unwrap();
        let p_inv = inv(&p);
        assert_eq!(p_inv.tag, PathTag::Inv);
        assert_eq!(p_inv.src, BASE);
        assert_eq!(p_inv.tgt, BASE);
        assert_eq!(p_inv.data.as_ref().unwrap().tag, PathTag::Loop);

        let p_inv_inv = inv(&p_inv);
        assert_eq!(p_inv_inv, p);
    }

    #[test]
    fn test_loop_power_positive() {
        let loop_a = s1_loop();
        let loop2 = loop_power(2, BASE.to_string(), &loop_a).unwrap();
        assert_eq!(loop2.tag, PathTag::Concat);
        assert_eq!(loop2.sub_paths.len(), 2);
        assert_eq!(loop2.sub_paths[0].tag, PathTag::Loop);
        assert_eq!(loop2.sub_paths[1].tag, PathTag::Loop);
    }

    #[test]
    fn test_loop_power_negative() {
        let loop_a = s1_loop();
        let loop_neg2 = loop_power(-2, BASE.to_string(), &loop_a).unwrap();
        assert_eq!(loop_neg2.tag, PathTag::Concat);
        assert_eq!(loop_neg2.sub_paths.len(), 2);
        assert_eq!(loop_neg2.sub_paths[0].tag, PathTag::Inv);
        assert_eq!(loop_neg2.sub_paths[1].tag, PathTag::Inv);
        if let PathTag::Inv = loop_neg2.sub_paths[0].tag {
            assert_eq!(loop_neg2.sub_paths[0].data.as_ref().unwrap().tag, PathTag::Loop);
        }
    }

    #[test]
    fn test_transport_cover_refl() {
        let p = refl(BASE.to_string());
        assert_eq!(transport_cover(&p, 5).unwrap(), 5);
    }

    #[test]
    fn test_transport_cover_loop() {
        let p = s1_loop();
        assert_eq!(transport_cover(&p, 5).unwrap(), 6);
    }

    #[test]
    fn test_transport_cover_inv_loop() {
        let p = inv(&s1_loop());
        assert_eq!(transport_cover(&p, 5).unwrap(), 4);
    }

    #[test]
    fn test_transport_cover_loop_power_2() {
        let p = loop_power(2, BASE.to_string(), &s1_loop()).unwrap();
        assert_eq!(transport_cover(&p, 5).unwrap(), 7);
    }
    
    #[test]
    fn test_transport_cover_loop_power_neg_2() {
        let p = loop_power(-2, BASE.to_string(), &s1_loop()).unwrap();
        assert_eq!(transport_cover(&p, 5).unwrap(), 3);
    }

    #[test]
    fn test_encode_decode_roundtrip_0() {
        assert!(verify_encode_decode_roundtrip(0).unwrap());
    }

    #[test]
    fn test_encode_decode_roundtrip_1() {
        assert!(verify_encode_decode_roundtrip(1).unwrap());
    }

    #[test]
    fn test_encode_decode_roundtrip_5() {
        assert!(verify_encode_decode_roundtrip(5).unwrap());
    }

    #[test]
    fn test_encode_decode_roundtrip_neg_3() {
        assert!(verify_encode_decode_roundtrip(-3).unwrap());
    }

    #[test]
    fn test_decode_encode_roundtrip_refl() {
        let p = refl(BASE.to_string());
        assert!(verify_decode_encode_roundtrip(&p).unwrap());
    }

    #[test]
    fn test_decode_encode_roundtrip_loop() {
        let p = s1_loop();
        assert!(verify_decode_encode_roundtrip(&p).unwrap());
    }
    
    #[test]
    fn test_decode_encode_roundtrip_loop_power_3() {
        let p = loop_power(3, BASE.to_string(), &s1_loop()).unwrap();
        assert!(verify_decode_encode_roundtrip(&p).unwrap());
    }

    #[test]
    fn test_decode_encode_roundtrip_loop_power_neg_2() {
        let p = loop_power(-2, BASE.to_string(), &s1_loop()).unwrap();
        assert!(verify_decode_encode_roundtrip(&p).unwrap());
    }

    #[test]
    fn test_repr_refl() {
        let p = refl("a".to_string());
        assert_eq!(p.__repr__(), "refl(a)");
    }

    #[test]
    fn test_repr_loop() {
        let p = s1_loop();
        assert_eq!(p.__repr__(), "loop");
    }

    #[test]
    fn test_repr_concat() {
        let p = loop_power(1, BASE.to_string(), &s1_loop()).unwrap();
        let q = loop_power(1, BASE.to_string(), &s1_loop()).unwrap();
        let r = concat(&p, &q).unwrap();
        assert_eq!(r.__repr__(), "(loop · loop)");
    }

    #[test]
    fn test_repr_inv() {
        let p = loop_power(1, BASE.to_string(), &s1_loop()).unwrap();
        let r = inv(&p);
        assert_eq!(r.__repr__(), "(loop)⁻¹");
    }

     #[test]
    fn test_inv_inv() {
        let p = loop_power(1, BASE.to_string(), &s1_loop()).unwrap();
        let p_inv = inv(&p);
        let p_inv_inv = inv(&p_inv);
        assert_eq!(p_inv_inv, p);
    }

    #[test]
    fn test_concat_three_loops() {
        let loop_path = s1_loop();
        let p1 = loop_power(1, BASE.to_string(), &loop_path).unwrap();
        let p2 = loop_power(1, BASE.to_string(), &loop_path).unwrap();
        let p3 = loop_power(1, BASE.to_string(), &loop_path).unwrap();

        let p12 = concat(&p1, &p2).unwrap();
        let p123 = concat(&p12, &p3).unwrap();

        assert_eq!(p123.tag, PathTag::Concat);
        assert_eq!(p123.sub_paths.len(), 2);
        assert_eq!(p123.sub_paths[0].tag, PathTag::Concat);
        assert_eq!(p123.sub_paths[1].tag, PathTag::Loop);
        assert_eq!(p123.sub_paths[0].sub_paths.len(), 2);
        assert_eq!(p123.sub_paths[0].sub_paths[0].tag, PathTag::Loop);
        assert_eq!(p123.sub_paths[0].sub_paths[1].tag, PathTag::Loop);
    }
}