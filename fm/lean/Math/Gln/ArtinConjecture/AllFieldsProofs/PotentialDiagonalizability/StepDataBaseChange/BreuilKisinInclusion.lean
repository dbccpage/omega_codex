import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingComponentSubfield
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem reduction_coeffInclusion_eq_reduction_comp {E E₁ : PadicCoeffField p} (h : E ≤ E₁) (ψ : SpecialFibreComponents E₁) (r : IntegersTensorAinf E) :
    red ψ (tensorAinfInclusion h r) = red (ψ.comp (inc h)) r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [red, tensorAinfInclusion, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.productMap_apply_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coeffInclusion_smul {E E₁ : PadicCoeffField p} (h : E ≤ E₁) (c : OE E) (r : IntegersTensorAinf E) :
    tensorAinfInclusion h (c • r) = inc h c • tensorAinfInclusion h r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [tensorAinfInclusion, TensorProduct.smul_tmul', Algebra.TensorProduct.map_tmul, smul_eq_mul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem wittCoeffSet_mono {K K₁ : PadicCoeffField p} (hK : K ≤ K₁) : WittResidueFieldSet K ⊆ WittResidueFieldSet K₁ := by
  intro a ha i
  exact ⟨(ha i).1, fun g hg => (ha i).2 g (IntermediateField.fixingSubgroup_le hK hg)⟩

theorem zero_mem_wittCoeffSet (K : PadicCoeffField p) : (0 : Ainf p) ∈ WittResidueFieldSet K := by
  intro i
  refine ⟨⟨1, one_pos, ?_⟩, fun g _ => ?_⟩
  · rw [WittVector.zero_coeff]
    exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  · rw [WittVector.zero_coeff, map_zero]

theorem reidx {R : Type} [CommRing R] (a : ℕ → R) (t : R) (e : ℕ) (he : 0 < e) (N : ℕ) :
    ∃ M, N ≤ e * M ∧ ∑ j ∈ Finset.range N, (if e ∣ j then a (j / e) else 0) * t ^ j =
      ∑ i ∈ Finset.range M, a i * (t ^ e) ^ i := by
  have key : ∀ N, ∃ M, N ≤ e * M ∧ e * M < N + e ∧
      ∑ j ∈ Finset.range N, (if e ∣ j then a (j / e) else 0) * t ^ j =
        ∑ i ∈ Finset.range M, a i * (t ^ e) ^ i := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp, by simpa using he, by simp⟩
    | succ N ih =>
      obtain ⟨M, h1, h2, h3⟩ := ih
      rw [Finset.sum_range_succ, h3]
      by_cases hd : e ∣ N
      · obtain ⟨k, rfl⟩ := hd
        have hk1 : k ≤ M := Nat.le_of_mul_le_mul_left h1 he
        have hk2 : M < k + 1 := by
          have : e * M < e * (k + 1) := by rw [mul_add, mul_one]; exact h2
          exact Nat.lt_of_mul_lt_mul_left this
        have hkM : M = k := by omega
        subst hkM
        refine ⟨M + 1, ?_, ?_, ?_⟩
        · rw [mul_add, mul_one]; omega
        · rw [mul_add, mul_one]; omega
        · rw [if_pos (dvd_mul_right e M), Nat.mul_div_cancel_left M he, Finset.sum_range_succ, pow_mul]
      · have hne : e * M ≠ N := fun h => hd ⟨M, h.symm⟩
        refine ⟨M, ?_, ?_, ?_⟩
        · generalize e * M = q at h1 hne ⊢; omega
        · generalize e * M = q at h2 ⊢; omega
        · rw [if_neg hd, zero_mul, add_zero]
  obtain ⟨M, h1, _, h3⟩ := key N
  exact ⟨M, h1, h3⟩

theorem breuilKisinSet_mono_of_pow_eq {K K₁ : PadicCoeffField p} (hK : K ≤ K₁) {u u₁ : Fl p} (e : ℕ) (he : 0 < e) (hx : u₁ ^ e = u) :
    Sfr K u ⊆ Sfr K₁ u₁ := by
  rintro x ⟨a, ha, hdiv⟩
  refine ⟨fun j => if e ∣ j then a (j / e) else 0, fun j => ?_, fun N => ?_⟩
  · by_cases h : e ∣ j
    · simp only [if_pos h]; exact wittCoeffSet_mono hK (ha _)
    · simp only [if_neg h]; exact zero_mem_wittCoeffSet K₁
  · obtain ⟨M, hNM, hsum⟩ := reidx a (tm u₁) e he N
    have hte : tm u₁ ^ e = tm u := by rw [← hx]; simp [tm]
    beta_reduce
    rw [hsum, hte]
    refine (pow_dvd_pow (tm u₁) hNM).trans ?_
    rw [pow_mul, hte]
    exact hdiv M

theorem breuilKisinCoeffSubmodule_incT {K K₁ E E₁ : PadicCoeffField p} (hK : K ≤ K₁) {u u₁ : Fl p} (e : ℕ) (he : 0 < e) (hx : u₁ ^ e = u)
    (h : E ≤ E₁) (r : IntegersTensorAinf E) (hr : r ∈ BreuilKisinCoeffSubmodule K E u) : tensorAinfInclusion h r ∈ BreuilKisinCoeffSubmodule K₁ E₁ u₁ := by
  induction hr using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨y, hy, rfl⟩ := hx'
    have : tensorAinfInclusion h ((1 : OE E) ⊗ₜ[ℤ_[p]] y) = (1 : OE E₁) ⊗ₜ[ℤ_[p]] y := by
      simp [tensorAinfInclusion, Algebra.TensorProduct.map_tmul]
    rw [this]
    exact Submodule.subset_span ⟨y, breuilKisinSet_mono_of_pow_eq hK e he hx hy, rfl⟩
  | zero => simp
  | add x y _ _ hx' hy' => rw [map_add]; exact add_mem hx' hy'
  | smul c x _ hx' => rw [coeffInclusion_smul]; exact Submodule.smul_mem _ _ hx'

end ArtinAllFieldsProofs.EmbeddingComponentSubfield
