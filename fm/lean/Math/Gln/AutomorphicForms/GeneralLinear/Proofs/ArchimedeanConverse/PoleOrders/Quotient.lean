import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional

open Complex Filter
open scoped Topology

namespace GeneralLinearForms.Proofs₂.PoleOrderQuotient
open GeneralLinearForms.ArchimedeanConverse

theorem main : ArchimedeanModels.St_quo → St_quo := by
  intro h f g hf hg htop hle
  have hex : ∃ s, g s ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact htop 0 (analyticOrderAt_eq_top.2 (Eventually.of_forall hc))
  obtain ⟨E, hE, hmul⟩ := h f g hf hg hex (fun s₀ m hV => by
    have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt g s₀ := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg.analyticAt s₀)).2 hV
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt s₀)).1 (h1.trans (hle s₀)) m (Nat.lt_succ_self m))
  refine ⟨E, hE, fun s => by rw [hmul s, mul_comm], fun s => ?_⟩
  have : f = fun z => E z * g z := funext fun z => by rw [hmul z, mul_comm]
  rw [this]
  exact analyticOrderAt_mul (hE.analyticAt s) (hg.analyticAt s)

end GeneralLinearForms.Proofs₂.PoleOrderQuotient
