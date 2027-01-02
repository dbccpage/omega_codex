namespace Paper022.RealValuedShield

universe u

-- Abstract over the score type without adding declarations beyond this file.
variable {Score : Type u}

-- A real-valued or numerical output from an optimization or mechanics model.
structure RealValuedOutput (Score : Type u) where
  score : Score

-- A finite certificate must exist before promotion.
structure FiniteCertificate where
  rational_bound : String
  is_verified : Bool

inductive Status
| Promoted
| Unknown
| Refused
deriving DecidableEq

-- Theorem E: Real-valued gates require replayable finite certificates or return Unknown/Refused.
def promote_real_output (out : RealValuedOutput Score)
    (shield : RealValuedOutput Score → Option FiniteCertificate) : Status :=
  match shield out with
  | some cert => if cert.is_verified then Status.Promoted else Status.Refused
  | none => Status.Unknown

theorem no_certificate_yields_unknown
    (out : RealValuedOutput Score)
    (shield : RealValuedOutput Score → Option FiniteCertificate)
    (h : shield out = none) :
    promote_real_output out shield = Status.Unknown := by
  simp [promote_real_output, h]

theorem unverified_certificate_yields_refused
    (out : RealValuedOutput Score)
    (shield : RealValuedOutput Score → Option FiniteCertificate)
    (cert : FiniteCertificate)
    (h₁ : shield out = some cert)
    (h₂ : cert.is_verified = false) :
    promote_real_output out shield = Status.Refused := by
  simp [promote_real_output, h₁, h₂]

theorem verified_certificate_yields_promoted
    (out : RealValuedOutput Score)
    (shield : RealValuedOutput Score → Option FiniteCertificate)
    (cert : FiniteCertificate)
    (h₁ : shield out = some cert)
    (h₂ : cert.is_verified = true) :
    promote_real_output out shield = Status.Promoted := by
  simp [promote_real_output, h₁, h₂]

end Paper022.RealValuedShield
