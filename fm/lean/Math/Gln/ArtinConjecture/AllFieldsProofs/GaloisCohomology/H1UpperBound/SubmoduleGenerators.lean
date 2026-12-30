import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.Statement
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open Module
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem p_not_dvd_one : ¬ (p : ℤ_[p]) ∣ 1 := by
  intro h
  have := (PadicInt.norm_lt_one_iff_dvd (1 : ℤ_[p])).2 h
  simp at this

theorem subGen {E : Type} [AddCommGroup E] [Module ℚ_[p] E] [FiniteDimensional ℚ_[p] E] (W : Set E)
    (h0 : (0 : E) ∈ W) (hadd : ∀ x ∈ W, ∀ y ∈ W, x + y ∈ W) (hsmul : ∀ a : ℤ_[p], ∀ x ∈ W, (a : ℚ_[p]) • x ∈ W) :
    ∃ n, n ≤ finrank ℚ_[p] E ∧ ∃ w : Fin n → E, (∀ i, w i ∈ W) ∧
      ∀ x ∈ W, ∃ a : Fin n → ℤ_[p], ∃ y ∈ W, x = ∑ i, (a i : ℚ_[p]) • w i + (p : ℚ_[p]) • y := by
  let Ind : (n : ℕ) → (Fin n → E) → Prop := fun n w => (∀ i, w i ∈ W) ∧
    ∀ a : Fin n → ℤ_[p], (∃ y ∈ W, ∑ i, (a i : ℚ_[p]) • w i = (p : ℚ_[p]) • y) → ∀ i, (p : ℤ_[p]) ∣ a i
  have hle : ∀ n w, Ind n w → n ≤ finrank ℚ_[p] E := by
    intro n w hw
    by_contra hlt
    rw [not_le] at hlt
    have hnli : ¬ LinearIndependent ℚ_[p] w := fun hli => by
      have := hli.fintype_card_le_finrank; simp at this; omega
    obtain ⟨q, hq, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
    obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ (fun i => ‖q i‖) ⟨i0, Finset.mem_univ _⟩
    have hq1 : q i1 ≠ 0 := by
      intro h; have := hi1 i0 (Finset.mem_univ _); rw [h, norm_zero] at this
      exact hi0 (norm_le_zero_iff.1 this)
    let a : Fin n → ℤ_[p] := fun i => ⟨q i / q i1, by
      rw [norm_div, div_le_one (norm_pos_iff.2 hq1)]; exact hi1 i (Finset.mem_univ _)⟩
    have hrel : ∑ i, (a i : ℚ_[p]) • w i = (p : ℚ_[p]) • 0 := by
      simp only [a, smul_zero, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hq]
    have := hw.2 a ⟨0, h0, hrel⟩ i1
    have e : a i1 = 1 := Subtype.ext (by simp [a, div_self hq1])
    rw [e] at this
    exact p_not_dvd_one this
  have hneg : ∀ x ∈ W, -x ∈ W := fun x hx => by simpa using hsmul (-1) x hx
  let P : ℕ → Prop := fun n => ∃ w, Ind n w
  have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun a _ i => i.elim0⟩
  set n := Nat.findGreatest P (finrank ℚ_[p] E)
  have hPn : P n := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hPn1 : ¬ P (n + 1) := fun h => by
    obtain ⟨w, hw⟩ := h
    have h1 := hle _ w hw
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self n) h1 ⟨w, hw⟩
  obtain ⟨w, hwW, hwI⟩ := hPn
  refine ⟨n, Nat.findGreatest_le _, w, hwW, fun x hx => ?_⟩
  have hnot : ¬ Ind (n + 1) (Fin.snoc w x) := fun h => hPn1 ⟨_, h⟩
  simp only [Ind, not_and, not_forall] at hnot
  have hall : ∀ i, Fin.snoc (α := fun _ => E) w x i ∈ W := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using hwW j
  obtain ⟨a, ⟨y, hy, hrel⟩, i, hi⟩ := hnot hall
  rw [Fin.sum_univ_castSucc] at hrel
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hrel
  by_cases hl : (p : ℤ_[p]) ∣ a (Fin.last n)
  · exfalso
    obtain ⟨b, hb⟩ := hl
    have hrel' : ∑ j : Fin n, (a j.castSucc : ℚ_[p]) • w j = (p : ℚ_[p]) • (y + -((b : ℚ_[p]) • x)) := by
      rw [smul_add, smul_neg, smul_smul, ← hrel, hb]; push_cast; abel
    have hdiv := hwI (fun j => a j.castSucc) ⟨_, hadd _ hy _ (hneg _ (hsmul b x hx)), hrel'⟩
    refine hi ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨b, hb⟩
    · exact hdiv j
  · have hu : IsUnit (a (Fin.last n)) := by
      rw [PadicInt.isUnit_iff]
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hl ((PadicInt.norm_lt_one_iff_dvd _).1 h))
    obtain ⟨u, hu'⟩ := hu
    refine ⟨fun j => -(((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * a j.castSucc), (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • y,
      hsmul _ y hy, ?_⟩
    have hux : ((((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (a (Fin.last n) : ℚ_[p])) = 1 := by
      rw [← hu', ← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
    have : x = (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • ((a (Fin.last n) : ℚ_[p]) • x) := by
      rw [smul_smul, hux, one_smul]
    rw [this, ← sub_eq_of_eq_add' hrel.symm]
    simp only [smul_sub, PadicInt.coe_neg, PadicInt.coe_mul, neg_mul, neg_smul, Finset.sum_neg_distrib,
      mul_smul, ← Finset.smul_sum, smul_comm ((((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) (p : ℚ_[p]) y]
    abel

end
end ArtinGaloisProofs.TorsionH1UpperBound
