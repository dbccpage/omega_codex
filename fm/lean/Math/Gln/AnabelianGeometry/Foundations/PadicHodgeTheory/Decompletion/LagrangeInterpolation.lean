import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily

noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

theorem isAlgebraic_of_twisted_sums_via_lagrange (T : Finset (Au l)) (τ0 : Au l) (h0 : τ0 ∈ T) (θ w : ℂ_[l])
    (hθ : ∀ τ ∈ T, IsAlgebraic ℚ_[l] (τ θ))
    (hinj : ∀ τ₁ ∈ T, ∀ τ₂ ∈ T, τ₁ θ = τ₂ θ → τ₁ = τ₂)
    (hs : ∀ a < T.card, IsAlgebraic ℚ_[l] (∑ τ ∈ T, τ θ ^ a * τ w)) :
    IsAlgebraic ℚ_[l] (τ0 w) := by
  set Kb := algebraicClosure ℚ_[l] ℂ_[l]
  have hmem : ∀ τ ∈ T, τ θ ∈ Kb := fun τ hτ => mem_algebraicClosure_iff.mpr (hθ τ hτ)
  let r : T → Kb := fun τ => ⟨τ.1 θ, hmem τ.1 τ.2⟩
  let t0 : T := ⟨τ0, h0⟩
  let S : Finset T := Finset.univ.erase t0
  let c : Kb := (∏ τ ∈ S, (r t0 - r τ))⁻¹
  let q : Kb[X] := C c * ∏ τ ∈ S, (X - C (r τ))
  let φ := algebraMap Kb ℂ_[l]
  have hne : ∏ τ ∈ S, (r t0 - r τ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro τ hτ h
    have hτ' : τ ≠ t0 := Finset.ne_of_mem_erase hτ
    apply hτ'
    have : (r t0 : ℂ_[l]) = r τ := by rw [sub_eq_zero.mp h]
    exact Subtype.ext (hinj τ0 h0 τ.1 τ.2 this).symm
  have hev : ∀ τ : T, eval (r τ) q = if τ = t0 then 1 else 0 := by
    intro τ
    simp only [q, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ hne
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ τ⟩) (sub_self _), mul_zero]
  have hdeg : (q.map φ).natDegree < T.card := by
    refine lt_of_le_of_lt (natDegree_map_le) ?_
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
    exact Nat.sub_lt (Finset.card_pos.mpr ⟨τ0, h0⟩) one_pos
  have key : τ0 w = ∑ i ∈ Finset.range T.card, φ (q.coeff i) * ∑ τ ∈ T, τ θ ^ i * τ w := by
    have h1 : ∑ τ : T, φ (eval (r τ) q) * τ.1 w = τ0 w := by
      rw [Finset.sum_eq_single t0]
      · rw [hev, if_pos rfl, map_one, one_mul]
      · intro τ _ hτ; rw [hev, if_neg hτ, map_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : ∀ τ : T, φ (eval (r τ) q) = ∑ i ∈ Finset.range T.card, φ (q.coeff i) * τ.1 θ ^ i := by
      intro τ
      rw [← eval₂_at_apply, ← eval_map, eval_eq_sum_range' hdeg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_map]; rfl
    rw [← h1]
    simp only [h2, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [key, ← mem_algebraicClosure_iff]
  refine Subfield.sum_mem (Kb.toSubfield) fun i hi => ?_
  exact Kb.toSubfield.mul_mem (SetLike.coe_mem _) (mem_algebraicClosure_iff.mpr (hs i (Finset.mem_range.mp hi)))

end PadicSections.G.SectionDatumSenTheory
