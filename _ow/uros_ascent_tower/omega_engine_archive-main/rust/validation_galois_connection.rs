// --- begin source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_galois_connection.rs bytes=2382 sha256=28a1ba579f9af318c85b2733155c126eaf732aa605652ed78674f60fc9b0b69d
// Validation: GaloisConnection â€” validates unit/counit laws.

use crate::algebra::category_theory::galois_connection::GaloisConnection;

#[derive(Debug, Clone, PartialEq)]
pub enum GaloisViolation {
    UnitFailed,
    CounitFailed,
}

pub fn validate_galois_laws<G: GaloisConnection>(
    gc: &G,
    lefts: &[G::Left],
    rights: &[G::Right],
) -> Result<(), GaloisViolation> {
    lefts.iter().try_for_each(|l| {
        gc.check_unit(l)
            .then_some(())
            .ok_or(GaloisViolation::UnitFailed)
    })?;

    rights.iter().try_for_each(|r| {
        gc.check_counit(r)
            .then_some(())
            .ok_or(GaloisViolation::CounitFailed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::category_theory::galois_connection::GaloisConnection;

    struct FloorGC;
    impl GaloisConnection for FloorGC {
        type Left = i64;
        type Right = f64;
        fn lower(&self, l: &i64) -> f64 {
            *l as f64
        }
        fn upper(&self, r: &f64) -> i64 {
            r.floor() as i64
        }
    }

    #[test]
    fn floor_galois_passes_all_laws() {
        let gc = FloorGC;
        let lefts = vec![0, 5, -3, 100];
        let rights = vec![0.0, 3.7, -1.5, 99.99];
        assert!(validate_galois_laws(&gc, &lefts, &rights).is_ok());
    }

    // â”€â”€ Broken mock â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

    struct BrokenGC;
    impl GaloisConnection for BrokenGC {
        type Left = i64;
        type Right = f64;
        fn lower(&self, l: &i64) -> f64 {
            (*l + 100) as f64
        }
        fn upper(&self, r: &f64) -> i64 {
            r.floor() as i64
        }
    }

    #[test]
    fn broken_galois_fails_unit() {
        let gc = BrokenGC;
        let lefts = vec![5];
        let rights = vec![];
        assert_eq!(
            validate_galois_laws(&gc, &lefts, &rights),
            Err(GaloisViolation::UnitFailed)
        );
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_galois_connection.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_galois_connection.rs bytes=2089 sha256=4832f47477b041f7c141fd7840050cba64ec49bc14c32e28cb4a51b0baebdb0d
// Validation: GaloisConnection — validates unit/counit laws.

use crate::obstruction_engine::algebra::category_theory::galois_connection::GaloisConnection;

#[derive(Debug, Clone, PartialEq)]
pub enum GaloisViolation {
    UnitFailed,
    CounitFailed,
}

pub fn validate_galois_laws<G: GaloisConnection>(
    gc: &G,
    lefts: &[G::Left],
    rights: &[G::Right],
) -> Result<(), GaloisViolation> {
    lefts.iter().try_for_each(|l| {
        gc.check_unit(l)
            .then_some(())
            .ok_or(GaloisViolation::UnitFailed)
    })?;

    rights.iter().try_for_each(|r| {
        gc.check_counit(r)
            .then_some(())
            .ok_or(GaloisViolation::CounitFailed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::category_theory::galois_connection::GaloisConnection;

    struct FloorGC;
    impl GaloisConnection for FloorGC {
        type Left = i64;
        type Right = f64;
        fn lower(&self, l: &i64) -> f64 { *l as f64 }
        fn upper(&self, r: &f64) -> i64 { r.floor() as i64 }
    }

    #[test]
    fn floor_galois_passes_all_laws() {
        let gc = FloorGC;
        let lefts = vec![0, 5, -3, 100];
        let rights = vec![0.0, 3.7, -1.5, 99.99];
        assert!(validate_galois_laws(&gc, &lefts, &rights).is_ok());
    }

    // ── Broken mock ──────────────────────────────────────────────

    struct BrokenGC;
    impl GaloisConnection for BrokenGC {
        type Left = i64;
        type Right = f64;
        fn lower(&self, l: &i64) -> f64 { (*l + 100) as f64 }
        fn upper(&self, r: &f64) -> i64 { r.floor() as i64 }
    }

    #[test]
    fn broken_galois_fails_unit() {
        let gc = BrokenGC;
        let lefts = vec![5];
        let rights = vec![];
        assert_eq!(
            validate_galois_laws(&gc, &lefts, &rights),
            Err(GaloisViolation::UnitFailed)
        );
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_galois_connection.rs
