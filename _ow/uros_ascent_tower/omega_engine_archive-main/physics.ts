// Physics Constants (TypeScript Mirror)
// ======================================
// Mirrors anomalon_kernel/ui/physics.py for frontend use

export const LATENCY = {
    SERIALIZATION_MS: 0.48,
    VERIFICATION_MS: 1.04,
    RASTERIZATION_MS: 1.87,
    TOTAL_CAUSALITY_DELAY_MS: 4.7,
    FPS_60_BUDGET_MS: 16.67,
    HEADROOM_MS: 11.97,
    THERMAL_RUNAWAY_THRESHOLD_MS: 7.0,
} as const;

export const VRAM = {
    TOTAL_GB: 4.0,
    SHADERS_AND_ASSETS_GB: 0.4,
    INFERENCE_MONAD_GB: 0.6,
    AVAILABLE_FOR_DAG_GB: 3.0,
    SOFT_CAP_GB: 3.6,
    BYTES_PER_NODE: 80,
    DAG_NODE_CEILING: 38_000_000,
} as const;

export const TRUTH_LATCH = {
    MAX_JITTER_MS: 50.0,
    ENTROPY_DIVERGENCE_MS: 100.0,
    FREQUENCY_HZ: 30,
    HEARTBEAT_INTERVAL_MS: 33.33,  // 1000 / 30
} as const;

export const LIMITS = {
    THERMAL_RUNAWAY_THRESHOLD_MS: 7.0,
    CRITICAL_LATENCY_MS: 10.0,
    VRAM_SOFT_CAP_GB: 3.6,
    VRAM_HARD_CAP_GB: 4.0,
    NODE_CEILING: 38_000_000,
} as const;
