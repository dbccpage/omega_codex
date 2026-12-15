use pyo3::create_exception;
use pyo3::exceptions::PyException;
use pyo3::prelude::*;

use crate::infrastructure::error_types::OmegaError;

create_exception!(anomalon_core, OmegaException, PyException);
create_exception!(anomalon_core, ResourceLimitError, OmegaException);
create_exception!(anomalon_core, MathPreconditionError, OmegaException);
create_exception!(anomalon_core, CategoryInvariantError, OmegaException);
create_exception!(anomalon_core, PhysicsConstraintError, OmegaException);
create_exception!(anomalon_core, InternalError, OmegaException);
create_exception!(anomalon_core, OmegaIoError, OmegaException);
create_exception!(anomalon_core, SerializationError, OmegaException);

pub fn register_exceptions(m: &Bound<'_, pyo3::types::PyModule>) -> PyResult<()> {
    m.add("OmegaException", m.py().get_type::<OmegaException>())?;
    m.add(
        "ResourceLimitError",
        m.py().get_type::<ResourceLimitError>(),
    )?;
    m.add(
        "MathPreconditionError",
        m.py().get_type::<MathPreconditionError>(),
    )?;
    m.add(
        "CategoryInvariantError",
        m.py().get_type::<CategoryInvariantError>(),
    )?;
    m.add(
        "PhysicsConstraintError",
        m.py().get_type::<PhysicsConstraintError>(),
    )?;
    m.add("InternalError", m.py().get_type::<InternalError>())?;
    m.add("OmegaIoError", m.py().get_type::<OmegaIoError>())?;
    m.add(
        "SerializationError",
        m.py().get_type::<SerializationError>(),
    )?;
    Ok(())
}

impl From<OmegaError> for pyo3::PyErr {
    fn from(err: OmegaError) -> pyo3::PyErr {
        let msg = err.to_string();
        match err {
            OmegaError::ResourceLimit { .. } => ResourceLimitError::new_err(msg),
            OmegaError::MathPrecondition { .. } => MathPreconditionError::new_err(msg),
            OmegaError::CategoryInvariant { .. } => CategoryInvariantError::new_err(msg),
            OmegaError::PhysicsConstraint { .. } => PhysicsConstraintError::new_err(msg),
            OmegaError::Internal { .. } => InternalError::new_err(msg),
            OmegaError::Io { .. } => OmegaIoError::new_err(msg),
            OmegaError::Serialization { .. } => SerializationError::new_err(msg),
        }
    }
}
