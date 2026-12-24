# Embodied Controller — Hardware Abstraction Layer

**Role:** Physical Interface Controller
**Layer:** Physical Substrate
**Trigger:** Gap 2 (requires new data) or Gap 3 (requires empirical test)

---

## Purpose

The Embodied Controller manages the interface between the formal inference system and physical hardware. It provides:

1. **Sensor readings** — Structured data from physical transducers
2. **Actuator commands** — Execution interface to physical hardware
3. **Energy accounting** — Resource cost tracking
4. **Discrepancy measurement** — Statistical comparison of predictions vs. observations

This is a **hardware abstraction layer**, not a metaphysical construct.

---

## What This Component Does

When the system detects:
- **Gap 2 (Genesis):** Inference has saturated; no gradient without new data
- **Gap 3 (Ontology):** A physical claim requires empirical testing

It routes to this controller to obtain external constraint feedback.

---

## Interface Specification

### Sensor Interface

```python
@dataclass
class SensorReading:
    sensor_id: str
    timestamp: datetime
    values: dict[str, float]
    units: dict[str, str]
    noise_estimate: float

class SensorInterface(Protocol):
    def read(self) -> SensorReading:
        """Return current sensor reading with noise estimate."""
        ...

    def configure(self, sample_rate_hz: float) -> None:
        """Set sampling rate."""
        ...
```

### Actuator Interface

```python
@dataclass
class ActuatorCommand:
    actuator_id: str
    command: dict[str, Any]
    timeout_ms: int
    energy_budget_j: float

@dataclass
class ActuatorResult:
    success: bool
    energy_spent_j: float
    duration_ms: int
    error: str | None

class ActuatorInterface(Protocol):
    def execute(self, command: ActuatorCommand) -> ActuatorResult:
        """Execute command on physical hardware."""
        ...

    def abort(self) -> None:
        """Emergency stop."""
        ...
```

### Prediction Test Protocol

```python
@dataclass
class PredictionTest:
    hypothesis: str
    predicted_observation: Distribution
    sensor_id: str
    actuator_id: str
    action: ActuatorCommand
    success_criterion: Callable[[SensorReading, Distribution], bool]

@dataclass
class TestResult:
    hypothesis: str
    predicted: Distribution
    observed: SensorReading
    divergence: float  # KL divergence or similar
    energy_spent_j: float
    passed: bool

def run_prediction_test(test: PredictionTest) -> TestResult:
    """
    Execute action, measure result, compare to prediction.

    This is falsification under noisy observation.
    It does NOT prove hypotheses true.
    It CAN refute hypotheses that predict incorrectly.
    """
    # Execute action
    result = actuator.execute(test.action)

    # Read sensor
    observation = sensor.read()

    # Compute divergence
    divergence = compute_divergence(test.predicted_observation, observation)

    # Apply success criterion
    passed = test.success_criterion(observation, test.predicted_observation)

    return TestResult(
        hypothesis=test.hypothesis,
        predicted=test.predicted_observation,
        observed=observation,
        divergence=divergence,
        energy_spent_j=result.energy_spent_j,
        passed=passed,
    )
```

---

## Energy Accounting

Every physical interaction has a cost. The controller tracks:

```python
@dataclass
class EnergyLedger:
    total_spent_j: float
    total_information_bits: float

    @property
    def efficiency(self) -> float:
        """Information gained per joule spent."""
        if self.total_spent_j == 0:
            return 0.0
        return self.total_information_bits / self.total_spent_j
```

**Important:** Energy efficiency is a constraint on exploration, not a truth oracle. Low efficiency indicates wasteful exploration, not incorrect beliefs.

---

## What This Does NOT Do

This component does NOT:

- Resolve logical incompleteness
- Prove that predictions are true
- Eliminate the map/territory distinction
- Provide "alignment through survival"
- Act as a "cosmic compiler"

It DOES:

- Provide structured external data
- Enable prediction testing
- Measure discrepancy between prediction and observation
- Track resource costs

---

## Concrete Implementations

| Domain | Sensors | Actuators | Discrepancy Measure |
|--------|---------|-----------|---------------------|
| Chemistry lab | Spectrometer, thermometer, pH meter | Robotic pipette, heater, stirrer | Spectrum divergence, temp error |
| Robotics | Camera, IMU, force sensor | Motors, grippers | Pose error, force error |
| Physics experiment | Particle detector, oscilloscope | Beam steering, field control | Cross-section error |

---

## Integration with Epistemic Boundary Protocol

When the formal system encounters an undecidable boundary:

```rust
match boundary_condition {
    FormalAssumption { axiom } => {
        // Gap 1: Accept on faith, log assumption
        log_assumption(axiom);
        proceed();
    }
    RequiresInput { source } => {
        // Gap 2: Route to sensor interface
        let reading = embodied_controller.read_sensor(source);
        inject_perturbation(reading);
    }
    RequiresTest { domain } => {
        // Gap 3: Route to prediction test
        let test = build_prediction_test(domain);
        let result = embodied_controller.run_test(test);
        update_model(result);
    }
    ExternalConstraint { sensor, actuator, energy_budget, prediction } => {
        // Full embodied interaction
        let test = PredictionTest {
            sensor_id: sensor,
            actuator_id: actuator,
            energy_budget_j: energy_budget,
            predicted_observation: parse_prediction(prediction),
            ...
        };
        let result = embodied_controller.run_test(test);
        if !result.passed {
            mark_hypothesis_refuted();
        }
    }
}
```

---

## Operational Constraints

1. **Energy budget is hard.** Exceeding it terminates the test.
2. **Safety constraints are non-negotiable.** Hardware limits are enforced.
3. **Noise is always present.** All measurements have uncertainty.
4. **Refutation is stronger than confirmation.** Failed predictions update models; successful predictions reduce uncertainty but don't prove truth.

---

*This is a hardware abstraction layer, not a philosophical construct.*
*It provides external constraint feedback, not cosmic validation.*

— Embodied Controller, Physical Substrate Layer
