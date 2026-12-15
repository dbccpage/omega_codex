//! --- yaml
//! title: habit_crystallizer
//! file_name: habit_crystallizer.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/habit_crystallizer.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Habit Crystallizer — The Metabolic Latch
//
// The missing piece between "thought" (tokens) and "reflex" (code).
//
// Mechanism (Rule of N):
//   1. Monitor: observe (input_hash, output_hash) pairs on the EventSpine
//   2. Detect: if the same input → output mapping fires N times, the
//      "debate" is over — the system has converged on this answer
//   3. Collapse: invoke IAnomalon.harden() to produce a HardenedLambda
//   4. Latch: register the lambda for direct invocation, bypassing agents
//
// This gives the system "memory" at the code level:
//   - First time: full agent pipeline (expensive, exploratory)
//   - After Nth repeat: Tier 0 lookup (free, deterministic)
//
// Economic effect: the system's compute cost asymptotically approaches zero
// for repeated problem classes, freeing tokens for genuinely novel problems.
//
// Source: Sprint 202, Source 60/1077 (Crystallizer Gap),
//         Meta-21 (Omniversal Knowledge Reactor)

use std::collections::HashMap;
use std::fmt;

// ============================================================================
// Core: Observation tracking
// ============================================================================

/// A fingerprint of an input-output pair.
/// Uses cryptographic-strength hashing to detect repetition.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ObservationKey {
    /// Hash of the input vector (e.g., prompt geometry + context)
    pub input_hash: u64,
    /// Hash of the output vector (e.g., response structure + content)
    pub output_hash: u64,
}

/// A single observation record.
#[derive(Clone, Debug)]
pub struct Observation {
    /// The input-output fingerprint
    pub key: ObservationKey,
    /// Monotonic timestamp (epoch nanos or sequence number)
    pub timestamp: u64,
    /// Which agent/morphism produced this output
    pub source: String,
    /// Economic cost of this invocation (tokens, compute time, etc.)
    pub cost: f64,
}

/// Track record for a specific input pattern.
#[derive(Clone, Debug)]
struct PatternRecord {
    /// How many times we've seen this exact input → output mapping
    consecutive_hits: u32,
    /// The output hash that keeps repeating
    stable_output: u64,
    /// Total cost accumulated across all observations
    total_cost: f64,
    /// Timestamps of all observations
    timestamps: Vec<u64>,
    /// Source morphism name
    source: String,
    /// Has this pattern been hardened already?
    hardened: bool,
}

// ============================================================================
// Crystallization events
// ============================================================================

/// What happened when we observed an input-output pair.
#[derive(Clone, Debug, PartialEq)]
pub enum CrystallizationEvent {
    /// First observation of this input pattern.
    FirstSeen,
    /// Same input, same output — convergence continues.
    Converging {
        count: u32,
        remaining: u32,
    },
    /// Same input, DIFFERENT output — reset: the debate isn't over.
    Diverged {
        old_count: u32,
    },
    /// Convergence threshold reached — CRYSTALLIZE NOW.
    ReadyToHarden {
        count: u32,
        total_cost_saved: f64,
        source: String,
    },
    /// Already hardened — this input should have been routed to the lambda.
    AlreadyHardened,
}

/// Result of attempting to harden a pattern.
#[derive(Clone, Debug)]
pub struct HardenResult {
    /// Input hash that was hardened
    pub input_hash: u64,
    /// Output hash of the stable output
    pub output_hash: u64,
    /// How many observations led to this hardening
    pub observation_count: u32,
    /// Total cost that will be saved per future invocation
    pub cost_per_invocation: f64,
    /// The lambda ID assigned
    pub lambda_id: String,
}

// ============================================================================
// The Crystallizer engine
// ============================================================================

/// Configuration for the Crystallizer.
#[derive(Clone, Debug)]
pub struct CrystallizerConfig {
    /// How many consecutive identical outputs before hardening (default: 5)
    pub convergence_threshold: u32,
    /// Maximum number of tracked patterns (LRU eviction beyond this)
    pub max_patterns: usize,
    /// Minimum cost threshold — don't bother hardening cheap operations
    pub min_cost_to_harden: f64,
}

impl Default for CrystallizerConfig {
    fn default() -> Self {
        CrystallizerConfig {
            convergence_threshold: 5,
            max_patterns: 10_000,
            min_cost_to_harden: 0.01,
        }
    }
}

/// The Habit Crystallizer.
///
/// Watches input-output pairs and detects convergence.
/// When a pattern repeats N times, it signals for hardening.
pub struct Crystallizer {
    config: CrystallizerConfig,
    /// Pattern tracking: input_hash → record
    patterns: HashMap<u64, PatternRecord>,
    /// Total observations processed
    total_observations: u64,
    /// Total hardenings performed
    total_hardenings: u64,
    /// Estimated total cost saved by hardened patterns
    estimated_savings: f64,
}

impl Crystallizer {
    pub fn new(config: CrystallizerConfig) -> Self {
        Crystallizer {
            config,
            patterns: HashMap::new(),
            total_observations: 0,
            total_hardenings: 0,
            estimated_savings: 0.0,
        }
    }

    /// Observe an input-output pair and determine what happened.
    pub fn observe(&mut self, obs: Observation) -> CrystallizationEvent {
        self.total_observations += 1;

        let input_hash = obs.key.input_hash;
        let output_hash = obs.key.output_hash;

        if let Some(record) = self.patterns.get_mut(&input_hash) {
            if record.hardened {
                return CrystallizationEvent::AlreadyHardened;
            }

            if record.stable_output == output_hash {
                // Same output — convergence!
                record.consecutive_hits += 1;
                record.total_cost += obs.cost;
                record.timestamps.push(obs.timestamp);

                if record.consecutive_hits >= self.config.convergence_threshold
                    && record.total_cost >= self.config.min_cost_to_harden
                {
                    let avg_cost = record.total_cost / record.consecutive_hits as f64;
                    CrystallizationEvent::ReadyToHarden {
                        count: record.consecutive_hits,
                        total_cost_saved: avg_cost,
                        source: record.source.clone(),
                    }
                } else {
                    CrystallizationEvent::Converging {
                        count: record.consecutive_hits,
                        remaining: self.config.convergence_threshold
                            .saturating_sub(record.consecutive_hits),
                    }
                }
            } else {
                // Different output — debate continues, reset
                let old_count = record.consecutive_hits;
                record.consecutive_hits = 1;
                record.stable_output = output_hash;
                record.total_cost = obs.cost;
                record.timestamps.clear();
                record.timestamps.push(obs.timestamp);
                record.source = obs.source;

                CrystallizationEvent::Diverged { old_count }
            }
        } else {
            // First time seeing this input
            // LRU eviction if at capacity
            if self.patterns.len() >= self.config.max_patterns {
                self.evict_oldest();
            }

            self.patterns.insert(input_hash, PatternRecord {
                consecutive_hits: 1,
                stable_output: output_hash,
                total_cost: obs.cost,
                timestamps: vec![obs.timestamp],
                source: obs.source,
                hardened: false,
            });

            CrystallizationEvent::FirstSeen
        }
    }

    /// Mark a pattern as hardened (called after IAnomalon.harden() succeeds).
    pub fn mark_hardened(
        &mut self,
        input_hash: u64,
        lambda_id: String,
    ) -> Result<HardenResult, CrystallizerError> {
        let record = self.patterns.get_mut(&input_hash)
            .ok_or(CrystallizerError::PatternNotFound(input_hash))?;

        if record.hardened {
            return Err(CrystallizerError::AlreadyHardened(input_hash));
        }

        if record.consecutive_hits < self.config.convergence_threshold {
            return Err(CrystallizerError::NotConverged {
                input_hash,
                count: record.consecutive_hits,
                threshold: self.config.convergence_threshold,
            });
        }

        let avg_cost = record.total_cost / record.consecutive_hits as f64;
        record.hardened = true;
        self.total_hardenings += 1;
        self.estimated_savings += avg_cost; // per future invocation

        Ok(HardenResult {
            input_hash,
            output_hash: record.stable_output,
            observation_count: record.consecutive_hits,
            cost_per_invocation: avg_cost,
            lambda_id,
        })
    }

    /// Check if a given input should be routed to a hardened lambda.
    pub fn is_hardened(&self, input_hash: u64) -> bool {
        self.patterns.get(&input_hash)
            .map(|r| r.hardened)
            .unwrap_or(false)
    }

    /// Get the stable output hash for a hardened pattern.
    pub fn hardened_output(&self, input_hash: u64) -> Option<u64> {
        self.patterns.get(&input_hash)
            .filter(|r| r.hardened)
            .map(|r| r.stable_output)
    }

    /// Get convergence status for a pattern.
    pub fn convergence_status(&self, input_hash: u64) -> Option<(u32, u32, bool)> {
        self.patterns.get(&input_hash).map(|r| {
            (r.consecutive_hits, self.config.convergence_threshold, r.hardened)
        })
    }

    /// Statistics.
    pub fn stats(&self) -> CrystallizerStats {
        let converging = self.patterns.values()
            .filter(|r| !r.hardened && r.consecutive_hits > 1)
            .count();

        CrystallizerStats {
            total_observations: self.total_observations,
            tracked_patterns: self.patterns.len(),
            converging_patterns: converging,
            hardened_patterns: self.total_hardenings,
            estimated_savings_per_call: self.estimated_savings,
        }
    }

    /// Evict the oldest (by last timestamp) pattern to make room.
    fn evict_oldest(&mut self) {
        if let Some((&key, _)) = self.patterns.iter()
            .filter(|(_, r)| !r.hardened) // never evict hardened
            .min_by_key(|(_, r)| r.timestamps.last().copied().unwrap_or(0))
        {
            self.patterns.remove(&key);
        }
    }

    /// Reset all non-hardened patterns (e.g., after a major system update).
    pub fn reset_volatile(&mut self) {
        self.patterns.retain(|_, r| r.hardened);
    }

    /// Export hardened pattern registry for persistence.
    pub fn export_hardened(&self) -> Vec<(u64, u64)> {
        self.patterns.iter()
            .filter(|(_, r)| r.hardened)
            .map(|(&input, r)| (input, r.stable_output))
            .collect()
    }
}

// ============================================================================
// Statistics
// ============================================================================

#[derive(Clone, Debug)]
pub struct CrystallizerStats {
    pub total_observations: u64,
    pub tracked_patterns: usize,
    pub converging_patterns: usize,
    pub hardened_patterns: u64,
    pub estimated_savings_per_call: f64,
}

impl fmt::Display for CrystallizerStats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Crystallizer: {} obs, {} tracked ({} converging), {} hardened, ~{:.2} saved/call",
            self.total_observations,
            self.tracked_patterns,
            self.converging_patterns,
            self.hardened_patterns,
            self.estimated_savings_per_call,
        )
    }
}

// ============================================================================
// Errors
// ============================================================================

#[derive(Clone, Debug, PartialEq)]
pub enum CrystallizerError {
    PatternNotFound(u64),
    AlreadyHardened(u64),
    NotConverged {
        input_hash: u64,
        count: u32,
        threshold: u32,
    },
}

impl fmt::Display for CrystallizerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CrystallizerError::PatternNotFound(h) =>
                write!(f, "pattern {:016x} not found", h),
            CrystallizerError::AlreadyHardened(h) =>
                write!(f, "pattern {:016x} already hardened", h),
            CrystallizerError::NotConverged { input_hash, count, threshold } =>
                write!(f, "pattern {:016x} not converged: {}/{}", input_hash, count, threshold),
        }
    }
}

impl std::error::Error for CrystallizerError {}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn obs(input: u64, output: u64, cost: f64, ts: u64) -> Observation {
        Observation {
            key: ObservationKey { input_hash: input, output_hash: output },
            timestamp: ts,
            source: "test_agent".into(),
            cost,
        }
    }

    #[test]
    fn test_first_observation() {
        let mut c = Crystallizer::new(CrystallizerConfig::default());
        let event = c.observe(obs(100, 200, 1.0, 1));
        assert_eq!(event, CrystallizationEvent::FirstSeen);
    }

    #[test]
    fn test_convergence_counting() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            convergence_threshold: 5,
            ..Default::default()
        });

        // Observations 1-4: converging
        assert_eq!(c.observe(obs(100, 200, 1.0, 1)), CrystallizationEvent::FirstSeen);
        assert_eq!(c.observe(obs(100, 200, 1.0, 2)), CrystallizationEvent::Converging { count: 2, remaining: 3 });
        assert_eq!(c.observe(obs(100, 200, 1.0, 3)), CrystallizationEvent::Converging { count: 3, remaining: 2 });
        assert_eq!(c.observe(obs(100, 200, 1.0, 4)), CrystallizationEvent::Converging { count: 4, remaining: 1 });

        // Observation 5: READY!
        match c.observe(obs(100, 200, 1.0, 5)) {
            CrystallizationEvent::ReadyToHarden { count, .. } => assert_eq!(count, 5),
            other => panic!("expected ReadyToHarden, got {:?}", other),
        }
    }

    #[test]
    fn test_divergence_resets_count() {
        let mut c = Crystallizer::new(CrystallizerConfig::default());

        c.observe(obs(100, 200, 1.0, 1)); // first
        c.observe(obs(100, 200, 1.0, 2)); // converging (2)
        c.observe(obs(100, 200, 1.0, 3)); // converging (3)

        // Different output — diverged!
        match c.observe(obs(100, 999, 1.0, 4)) {
            CrystallizationEvent::Diverged { old_count } => assert_eq!(old_count, 3),
            other => panic!("expected Diverged, got {:?}", other),
        }

        // Start converging again from 1
        assert_eq!(c.observe(obs(100, 999, 1.0, 5)),
            CrystallizationEvent::Converging { count: 2, remaining: 3 });
    }

    #[test]
    fn test_hardening_lifecycle() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            convergence_threshold: 3,
            min_cost_to_harden: 0.0,
            ..Default::default()
        });

        c.observe(obs(42, 84, 0.5, 1));
        c.observe(obs(42, 84, 0.5, 2));
        let event = c.observe(obs(42, 84, 0.5, 3));
        assert!(matches!(event, CrystallizationEvent::ReadyToHarden { .. }));

        // Harden it
        let result = c.mark_hardened(42, "Λ:hardened_42".into()).unwrap();
        assert_eq!(result.input_hash, 42);
        assert_eq!(result.output_hash, 84);
        assert_eq!(result.observation_count, 3);

        // Now it's hardened
        assert!(c.is_hardened(42));
        assert_eq!(c.hardened_output(42), Some(84));

        // Further observations return AlreadyHardened
        assert_eq!(c.observe(obs(42, 84, 0.5, 4)), CrystallizationEvent::AlreadyHardened);
    }

    #[test]
    fn test_cannot_harden_before_convergence() {
        let mut c = Crystallizer::new(CrystallizerConfig::default());
        c.observe(obs(10, 20, 1.0, 1));
        c.observe(obs(10, 20, 1.0, 2));

        let err = c.mark_hardened(10, "early".into()).unwrap_err();
        assert!(matches!(err, CrystallizerError::NotConverged { .. }));
    }

    #[test]
    fn test_cannot_double_harden() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            convergence_threshold: 2,
            min_cost_to_harden: 0.0,
            ..Default::default()
        });

        c.observe(obs(10, 20, 1.0, 1));
        c.observe(obs(10, 20, 1.0, 2));
        c.mark_hardened(10, "first".into()).unwrap();

        let err = c.mark_hardened(10, "second".into()).unwrap_err();
        assert_eq!(err, CrystallizerError::AlreadyHardened(10));
    }

    #[test]
    fn test_min_cost_threshold() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            convergence_threshold: 2,
            min_cost_to_harden: 10.0, // high threshold
            ..Default::default()
        });

        // Low cost observations — converge but don't trigger
        c.observe(obs(10, 20, 0.001, 1));
        let event = c.observe(obs(10, 20, 0.001, 2));
        assert!(matches!(event, CrystallizationEvent::Converging { .. }),
            "low-cost pattern should not trigger hardening");
    }

    #[test]
    fn test_multiple_independent_patterns() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            convergence_threshold: 2,
            min_cost_to_harden: 0.0,
            ..Default::default()
        });

        c.observe(obs(1, 10, 1.0, 1));
        c.observe(obs(2, 20, 1.0, 2));
        c.observe(obs(1, 10, 1.0, 3)); // pattern 1 converges
        c.observe(obs(2, 20, 1.0, 4)); // pattern 2 converges

        let stats = c.stats();
        assert_eq!(stats.tracked_patterns, 2);
    }

    #[test]
    fn test_stats() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            convergence_threshold: 3,
            min_cost_to_harden: 0.0,
            ..Default::default()
        });

        c.observe(obs(1, 10, 1.0, 1));
        c.observe(obs(1, 10, 1.0, 2));
        c.observe(obs(1, 10, 1.0, 3));
        c.mark_hardened(1, "lambda_1".into()).unwrap();

        c.observe(obs(2, 20, 1.0, 4));
        c.observe(obs(2, 20, 1.0, 5));

        let stats = c.stats();
        assert_eq!(stats.total_observations, 5);
        assert_eq!(stats.tracked_patterns, 2);
        assert_eq!(stats.converging_patterns, 1); // pattern 2
        assert_eq!(stats.hardened_patterns, 1);    // pattern 1
    }

    #[test]
    fn test_lru_eviction() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            max_patterns: 3,
            ..Default::default()
        });

        c.observe(obs(1, 10, 1.0, 1));
        c.observe(obs(2, 20, 1.0, 2));
        c.observe(obs(3, 30, 1.0, 3));

        // This should evict pattern 1 (oldest)
        c.observe(obs(4, 40, 1.0, 4));

        assert_eq!(c.stats().tracked_patterns, 3);
        assert!(c.convergence_status(1).is_none(), "pattern 1 should have been evicted");
    }

    #[test]
    fn test_hardened_not_evicted() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            max_patterns: 2,
            convergence_threshold: 2,
            min_cost_to_harden: 0.0,
        });

        // Harden pattern 1
        c.observe(obs(1, 10, 1.0, 1));
        c.observe(obs(1, 10, 1.0, 2));
        c.mark_hardened(1, "lambda_1".into()).unwrap();

        // Add pattern 2
        c.observe(obs(2, 20, 1.0, 3));

        // Add pattern 3 — should evict 2, not 1 (hardened)
        c.observe(obs(3, 30, 1.0, 4));

        assert!(c.is_hardened(1), "hardened pattern must survive eviction");
    }

    #[test]
    fn test_reset_volatile_preserves_hardened() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            convergence_threshold: 2,
            min_cost_to_harden: 0.0,
            ..Default::default()
        });

        c.observe(obs(1, 10, 1.0, 1));
        c.observe(obs(1, 10, 1.0, 2));
        c.mark_hardened(1, "lambda_1".into()).unwrap();

        c.observe(obs(2, 20, 1.0, 3));
        c.observe(obs(3, 30, 1.0, 4));

        c.reset_volatile();

        assert!(c.is_hardened(1), "hardened survives reset");
        assert!(c.convergence_status(2).is_none(), "volatile should be cleared");
        assert!(c.convergence_status(3).is_none(), "volatile should be cleared");
    }

    #[test]
    fn test_export_hardened() {
        let mut c = Crystallizer::new(CrystallizerConfig {
            convergence_threshold: 2,
            min_cost_to_harden: 0.0,
            ..Default::default()
        });

        c.observe(obs(1, 10, 1.0, 1));
        c.observe(obs(1, 10, 1.0, 2));
        c.mark_hardened(1, "lambda_1".into()).unwrap();

        c.observe(obs(2, 20, 1.0, 3));
        c.observe(obs(2, 20, 1.0, 4));
        c.mark_hardened(2, "lambda_2".into()).unwrap();

        let exported = c.export_hardened();
        assert_eq!(exported.len(), 2);
        assert!(exported.contains(&(1, 10)));
        assert!(exported.contains(&(2, 20)));
    }
}
