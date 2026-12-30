import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.ThetaQuotientRegular

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
include hT

theorem theta_add_lattice_ne_zero (Y y : T.M) (hy : y ∈ T.Λ) (hY : T.ϑ Y ≠ 0) : T.ϑ (Y + y) ≠ 0 := by
  have := hT.o1 Y ⟨y, hy⟩
  simp only at this
  rw [this]
  refine mul_ne_zero (mul_ne_zero (Units.ne_zero _) ?_) hY
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χv; exact Units.ne_zero _

theorem theta_galois_smul_ne_zero (σ : Ω ≃ₐ[K] Ω) (Y : T.M) (hY : T.ϑ Y ≠ 0) : T.ϑ (σ • Y) ≠ 0 := by
  obtain ⟨_, _, Q, _, hQ⟩ := hT.o4 σ
  rw [hQ]
  exact mul_ne_zero (Units.ne_zero _) ((map_ne_zero σ).2 hY)

theorem fieldOfPoint_nsmul_le (X : T.M) (m : ℕ) : T.fl (m • X) ≤ T.fl X := by
  have h0 : T.fl 0 = ⊥ := hT.o5c 0 T.Λ.zero_mem
  have hneg : ∀ Y, T.fl (-Y) ≤ T.fl Y := by
    intro Y
    have := hT.o5d 0 Y
    rw [zero_sub, h0, bot_sup_eq] at this
    exact this
  induction m with
  | zero => rw [zero_smul, h0]; exact bot_le
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact (hT.o5d _ _).trans (sup_le ih ((hneg X).trans le_rfl))

end

theorem thetaDenominator_ne_zero_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {n : ℕ}
    (B : Fin n → T.M) (Y : T.M) : T.ThetaTranslateProduct B Y ≠ 0 ↔ ∀ i, T.ϑ (Y + B i) ≠ 0 := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.ThetaTranslateProduct
  rw [Finset.prod_ne_zero_iff]
  simp

theorem specializesTo_mul {Ω : Type} [Field Ω] (s : Sp Ω) {a b c d : Ω} (h1 : s.SpecializesTo₂ a b)
    (h2 : s.SpecializesTo₂ c d) : s.SpecializesTo₂ (a * c) (b * d) := by
  obtain ⟨ha, rfl⟩ := h1
  obtain ⟨hc, rfl⟩ := h2
  refine ⟨mul_mem ha hc, ?_⟩
  rw [← map_mul]; rfl

theorem specializesTo_intCast {Ω : Type} [Field Ω] (s : Sp Ω) (z : ℤ) : s.SpecializesTo₂ (z : Ω) (z : Ω) := by
  refine ⟨intCast_mem s.w z, ?_⟩
  have : (⟨(z : Ω), intCast_mem s.w z⟩ : s.w) = (z : s.w) := by
    apply Subtype.ext; simp
  rw [this, map_intCast]

end PadicSections.G.Mv
