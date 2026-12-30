import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.Statements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open MulAction
noncomputable section

section
variable {D V : Type} [Group D] [MulAction D V] {R : ℕ} {rr : Fin R → V}

theorem pre_orb_eq (hu : ∀ (ω ω' : Fin R) (x : D), x • rr ω = rr ω' → ω = ω') {ω ω' : Fin R} {x y : D}
    (h : x • rr ω = y • rr ω') : ω = ω' ∧ (y⁻¹ * x) • rr ω = rr ω' := by
  have h1 : (y⁻¹ * x) • rr ω = rr ω' := by rw [← smul_smul, h, inv_smul_smul]
  exact ⟨hu _ _ _ h1, h1⟩

theorem pre_bar (τ : D ≃* D) (σ : V → V) (hss : ∀ v, σ (σ v) = v) (hsg : ∀ (g : D) (v : V), σ (g • v) = τ g • σ v)
    (hst : ∀ (v : V) (d : D), d ∈ stabilizer D v ↔ τ d ∈ stabilizer D (σ v))
    (hcov : ∀ w : V, ∃ (ω : Fin R) (x : D), x • rr ω = w) (hu : ∀ (ω ω' : Fin R) (x : D), x • rr ω = rr ω' → ω = ω') :
    ∃ (σb : Fin R → Fin R) (h : Fin R → D), (∀ ω, h ω • rr (σb ω) = σ (rr ω)) ∧ (∀ ω, σb (σb ω) = ω) ∧
      (∀ ω (d : D), d ∈ stabilizer D (rr ω) ↔ (h ω)⁻¹ * τ d * h ω ∈ stabilizer D (rr (σb ω))) ∧
      ∀ (ω ω' : Fin R) (x y : D), σ (x • rr ω) = y • rr ω' → σb ω = ω' ∧ y⁻¹ * τ x * h ω ∈ stabilizer D (rr ω') := by
  choose σb h hh using fun ω => hcov (σ (rr ω))
  have hfold : ∀ (ω ω' : Fin R) (x y : D), σ (x • rr ω) = y • rr ω' →
      σb ω = ω' ∧ y⁻¹ * τ x * h ω ∈ stabilizer D (rr ω') := by
    intro ω ω' x y hxy
    rw [hsg, ← hh, smul_smul] at hxy
    obtain ⟨h1, h2⟩ := pre_orb_eq hu hxy
    subst h1
    refine ⟨rfl, ?_⟩
    rw [mem_stabilizer_iff, mul_assoc]
    exact h2
  refine ⟨σb, h, hh, fun ω => (hfold (σb ω) ω 1 (τ (h ω))⁻¹ ?_).1, fun ω d => ?_, hfold⟩
  · rw [one_smul, show rr (σb ω) = (h ω)⁻¹ • σ (rr ω) by rw [← hh, inv_smul_smul], hsg, hss, map_inv]
  · rw [hst, ← hh, mem_stabilizer_iff, mem_stabilizer_iff, ← smul_smul, ← smul_smul, inv_smul_eq_iff]
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
