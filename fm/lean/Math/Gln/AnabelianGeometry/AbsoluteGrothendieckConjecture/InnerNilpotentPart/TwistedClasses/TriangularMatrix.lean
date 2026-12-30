import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

namespace AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
open Matrix Module
variable {K : Type} [Field K]

theorem exists_eq_sum_add_smul_of_dotProduct_eq_zero {h n : ℕ} (hh : h = n + 2) (r e : Fin h → K) (x : Fin n → Fin h → K) (hr : r ≠ 0)
    (li : ∀ (a : Fin n → K) (b : K), ∑ j, a j • x j + b • e = 0 → a = 0 ∧ b = 0) (he : e ⬝ᵥ r = 0)
    (hx : ∀ j, x j ⬝ᵥ r = 0) (y : Fin h → K) (hy : y ⬝ᵥ r = 0) :
    ∃ (a : Fin n → K) (b : K), y = ∑ j, a j • x j + b • e := by
  classical
  let v : Option (Fin n) → Fin h → K := fun o => o.elim e x
  have hv : LinearIndependent K v := Fintype.linearIndependent_iff.2 fun a ha o => by
    rw [Fintype.sum_option, add_comm] at ha
    obtain ⟨h1, h2⟩ := li (fun j => a (some j)) (a none) ha
    cases o with
    | none => exact h2
    | some j => exact congrFun h1 j
  let L : (Fin h → K) →ₗ[K] K :=
    { toFun := fun y => y ⬝ᵥ r
      map_add' := fun a b => add_dotProduct _ _ _
      map_smul' := fun a b => smul_dotProduct _ _ _ }
  have hle : Submodule.span K (Set.range v) ≤ LinearMap.ker L := Submodule.span_le.2 (by
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact he
    | some j => exact hx j)
  have hne : LinearMap.ker L ≠ ⊤ := fun h0 => hr (funext fun i => by
    have : L (Pi.single i 1) = 0 := by rw [← LinearMap.mem_ker, h0]; trivial
    simpa [L] using this)
  have h1 := Submodule.finrank_lt hne
  have h2 := finrank_span_eq_card hv
  rw [Fintype.card_option, Fintype.card_fin] at h2
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have h3 := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have : y ∈ Submodule.span K (Set.range v) := by rw [h3]; exact hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  rw [Fintype.sum_option, add_comm] at ha
  exact ⟨fun j => a (some j), a none, ha.symm⟩

theorem rank_one_sub_sq_le_and_mulVec_mem_line {h g : ℕ} (hh : h = 2 * g) (hg : 1 ≤ g) (M : Matrix (Fin h) (Fin h) K) (r e : Fin h → K)
    (x : Fin (2 * g - 2) → Fin h → K) (k : Fin (2 * g - 2) → ℤ) (β : Fin (2 * g - 2) → K) (hr : r ≠ 0)
    (li : ∀ (a : Fin (2 * g - 2) → K) (b : K), ∑ j, a j • x j + b • e = 0 → a = 0 ∧ b = 0) (he : e ⬝ᵥ r = 0)
    (hx : ∀ j, x j ⬝ᵥ r = 0) (hk : ∀ j, k j = 0 ∨ k j = 1)
    (hc : g - 1 ≤ (Finset.univ.filter fun j => k j = 1).card) (heM : e ᵥ* M = 0)
    (hxM : ∀ j, x j ᵥ* M = (k j : K) • x j + β j • e) (hA : (1 - M) *ᵥ r = 0) :
    ((1 - M) ^ 2).rank ≤ g ∧ ∀ u : Fin h → K, ∃ b : K, ((1 - M) * (1 - (1 - M)) ^ 2) *ᵥ u = b • r := by
  classical
  have hp := exists_eq_sum_add_smul_of_dotProduct_eq_zero (by omega) r e x hr li he hx
  refine ⟨?_, fun u => ?_⟩
  · let v : Option {j // ¬ k j = 1} → Fin h → K := fun o => o.elim e fun j => x j
    have hev : e ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨none, rfl⟩
    have hle : Submodule.span K (Set.range ((1 - M) ^ 2).row) ≤ Submodule.span K (Set.range v) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, b, hab⟩ := hp ((1 - M) i) (congrFun hA i)
      have : ((1 - M) ^ 2).row i = (1 - M) i ᵥ* (1 - M) := by rw [pow_two]; rfl
      rw [this, hab, add_vecMul, sum_vecMul, smul_vecMul, vecMul_sub, vecMul_one, heM, sub_zero]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) (Submodule.smul_mem _ _ hev)
      rw [smul_vecMul, vecMul_sub, vecMul_one, hxM]
      refine Submodule.smul_mem _ _ ?_
      by_cases h1 : k j = 1
      · rw [h1, Int.cast_one, one_smul, sub_add_cancel_left]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hev)
      · have hj : x j ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨some ⟨j, h1⟩, rfl⟩
        exact Submodule.sub_mem _ hj
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hj) (Submodule.smul_mem _ _ hev))
    have h1 := (Submodule.finrank_mono hle).trans (finrank_range_le_card v)
    have cC := Fintype.card_subtype_compl fun i => k i = 1
    rw [Fintype.card_fin, Fintype.card_subtype fun i => k i = 1] at cC
    rw [Fintype.card_option] at h1
    rw [rank_eq_finrank_span_row]
    omega
  · have hN : (1 - M) * (1 - (1 - M)) ^ 2 = M * M - M * M * M := by
      rw [sub_sub_cancel, pow_two, sub_mul, one_mul, mul_assoc]
    rw [hN]
    have h0 : ∀ y, y ⬝ᵥ r = 0 → y ⬝ᵥ ((M * M - M * M * M) *ᵥ u) = 0 := fun y hy => by
      obtain ⟨a, b, rfl⟩ := hp y hy
      have hj : ∀ j, x j ᵥ* (M * M - M * M * M) = 0 := fun j => by
        simp only [vecMul_sub, ← vecMul_vecMul, hxM, add_vecMul, smul_vecMul, heM, smul_zero, add_zero]
        rcases hk j with h | h <;> simp [h]
      have he' : e ᵥ* (M * M - M * M * M) = 0 := by
        simp only [vecMul_sub, ← vecMul_vecMul, heM, zero_vecMul, sub_zero]
      rw [dotProduct_mulVec, add_vecMul, sum_vecMul, smul_vecMul, he']
      simp [smul_vecMul, hj]
    generalize (M * M - M * M * M) *ᵥ u = w at h0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
    have hi' : r i ≠ 0 := hi
    refine ⟨w i / r i, funext fun j => ?_⟩
    have := h0 (Pi.single j (r i) - Pi.single i (r j)) (by simp [sub_dotProduct, mul_comm])
    simp only [sub_dotProduct, single_dotProduct] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi']
    linear_combination this

end AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
