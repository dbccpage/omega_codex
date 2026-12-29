"""Per-op laws on cochain state (Rust op_verification.rs semantics, as coded).
Witnesses are caller booleans; nothing binds them to artifacts (fence)."""
from dataclasses import dataclass
from .alphabet import DdcOp
from .tape import REFUSAL_REASONS

@dataclass(frozen=True)
class State:
    segment: object; residual: tuple; adequate: bool = True
    def diag(self): return self.segment.diagnose(self.residual)

class OpViolation(ValueError):
    def __init__(self, code): self.code=code; super().__init__(code)

def verify_step(op, before, after, witness=None, executed=True):
    w = witness or {}
    if not executed:
        if before != after: raise OpViolation("RefusedStepChangedState")
        return True
    b, a = before.diag(), after.diag()
    same_carrier = before.segment == after.segment
    if op is DdcOp.E:
        if not same_carrier: raise OpViolation("CarrierChanged")
        if b["class"]!="Exact" or b["gamma"]!=0: raise OpViolation("ExactRepairFromNonExactClass")
        if a["class"]!="Exact" or a["gamma"]!=0: raise OpViolation("ExactRepairLeftDefect")
        if any(after.residual): raise OpViolation("ExactRepairLeftDefect")
        if not before.adequate: raise OpViolation("BlindDetector")
    elif op is DdcOp.R:
        if not same_carrier: raise OpViolation("CarrierChanged")
        if a["phi"]!=b["phi"] or a["gamma"]!=b["gamma"]: raise OpViolation("ResidualProjectionChangedDiagnostics")
        if not before.adequate: raise OpViolation("BlindDetector")
    elif op is DdcOp.I:
        if before != after: raise OpViolation("IntegrationChangedState")
        if not w.get("receipt"): raise OpViolation("MissingReceipt")
    elif op is DdcOp.M:
        if before != after: raise OpViolation("RefusalChangedState")
        if "reason" in w and w["reason"] not in REFUSAL_REASONS: raise OpViolation("InvalidRefusalReason")
    elif op is DdcOp.T:
        if before != after: raise OpViolation("TerminalizeChangedState")
        if b["gamma"]!=0: raise OpViolation("TerminalizeOpenObstruction")
        if not before.adequate: raise OpViolation("BlindDetector")
    elif op is DdcOp.C:
        if same_carrier: raise OpViolation("CarrierUnchanged")
        if a["phi"]<b["phi"] or a["gamma"]<b["gamma"]: raise OpViolation("ContextExposureLoweredObstruction")
    elif op is DdcOp.D:
        if same_carrier: raise OpViolation("CarrierUnchanged")
        if not w.get("loss_ledger"): raise OpViolation("MissingLossLedger")
    elif op is DdcOp.LIFT:
        if same_carrier: raise OpViolation("CarrierUnchanged")
        if not w.get("lift_licence"): raise OpViolation("UnlicensedLift")
        trigger = (b["class"]=="StabilizedSurvivor" or (b["class"]!="Exact" and b["gamma"]==0)
                   or not before.adequate)
        if not trigger: raise OpViolation("LiftWithoutTrigger")
    return True

def residual_progress_guard(phi_before, phi_after, *, loss_ledger_attached, structure_dropped=False):
    """Paper OE010-17: ΔΦ>0 or dropped structure needs loss ledger else M."""
    if (phi_after > phi_before or structure_dropped) and not loss_ledger_attached:
        return ("M","REFUSED_MISSING_LOSS_LEDGER")
    return ("admitted", None)
