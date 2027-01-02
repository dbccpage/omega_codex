namespace Paper022.RealizationFunctorPayload

-- Minimal finite payload required before a categorical residual can be consumed
-- as the realized FOC quotient used by Paper 022.
structure RealizationPayload where
  exact_on_quotients : Bool
  image_matches : Bool
  replayable : Bool

def ready (payload : RealizationPayload) : Bool :=
  payload.exact_on_quotients && payload.image_matches && payload.replayable

inductive BridgeStatus
| Ready
| MissingPayload
deriving DecidableEq

def bridgeStatus (payload : RealizationPayload) : BridgeStatus :=
  if ready payload then BridgeStatus.Ready else BridgeStatus.MissingPayload

theorem ready_payload_has_exact_on_quotients
    (payload : RealizationPayload)
    (h : ready payload = true) :
    payload.exact_on_quotients = true := by
  cases payload with
  | mk exactReady imageReady replayReady =>
      cases exactReady <;> cases imageReady <;> cases replayReady <;>
        simp [ready] at h <;> simp

theorem ready_payload_has_image_matching
    (payload : RealizationPayload)
    (h : ready payload = true) :
    payload.image_matches = true := by
  cases payload with
  | mk exactReady imageReady replayReady =>
      cases exactReady <;> cases imageReady <;> cases replayReady <;>
        simp [ready] at h <;> simp

theorem ready_payload_has_replay
    (payload : RealizationPayload)
    (h : ready payload = true) :
    payload.replayable = true := by
  cases payload with
  | mk exactReady imageReady replayReady =>
      cases exactReady <;> cases imageReady <;> cases replayReady <;>
        simp [ready] at h <;> simp

theorem missing_payload_blocks_bridge
    (payload : RealizationPayload)
    (h : ready payload = false) :
    bridgeStatus payload = BridgeStatus.MissingPayload := by
  simp [bridgeStatus, h]

theorem ready_payload_authorizes_bridge
    (payload : RealizationPayload)
    (h : ready payload = true) :
    bridgeStatus payload = BridgeStatus.Ready := by
  simp [bridgeStatus, h]

end Paper022.RealizationFunctorPayload
