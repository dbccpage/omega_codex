import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
open Matrix

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {d : ℕ} {c : ℝ}

theorem abv_sum_le (hv : IsNonarchimedean v) (hc : 0 ≤ c) {ι : Type} {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c :=
  Finset.sum_induction f (v · ≤ c) (fun _ _ ha hb => (hv _ _).trans (max_le ha hb)) (by simpa) h

theorem abv_det_le (hv : IsNonarchimedean v) (hc : 0 ≤ c) {M : Matrix (Fin d) (Fin d) K}
    (h : ∀ i j, v (M i j) ≤ c) : v M.det ≤ c ^ d := by
  rw [det_apply]
  refine abv_sum_le hv (by positivity) fun σ _ => ?_
  rw [v.map_units_int_smul, map_prod, ← Fin.prod_const]
  gcongr with i
  exact h _ _

theorem exists_small_inverse {ι : Type} [Finite ι] (u : ι → Fin d → K) (hc : 0 < c)
    (h : ∀ (τ : Fin d → K) (r : ℝ), 0 ≤ r → (∀ i, v (u i ⬝ᵥ τ) ≤ r) → ∀ k, c * v (τ k) ≤ r) :
    ∃ (I : Fin d → ι) (M : Matrix (Fin d) (Fin d) K), M * of (u ∘ I) = 1 ∧ ∀ k l, v (M k l) ≤ c⁻¹ := by
  classical
  have hspan : Submodule.span K (Set.range u) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have e : ∀ x, φ x = x ⬝ᵥ fun k => φ fun j => if k = j then 1 else 0 := φ.pi_apply_eq_sum_univ
    have h₀ := h _ 0 le_rfl fun i => by
      rw [← e, LinearMap.mem_ker.1 (hle (Submodule.subset_span ⟨i, rfl⟩)), map_zero]
    refine hφ (LinearMap.ext fun x => (e x).trans (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_))
    by_contra hk
    exact (mul_pos hc (v.pos hk)).not_ge (h₀ k)
  obtain ⟨I₀, hI₀⟩ : ∃ I : Fin d → ι, (of (u ∘ I)).det ≠ 0 := by
    obtain ⟨κ, a, -, hs, hi⟩ := exists_linearIndependent' K u
    let e := (Pi.basisFun K (Fin d)).indexEquiv (Module.Basis.mk hi (hs.trans hspan).ge)
    exact ⟨a ∘ e, ((isUnit_iff_isUnit_det _).1
      (linearIndependent_rows_iff_isUnit.1 (hi.comp e e.injective))).ne_zero⟩
  have : Nonempty (Fin d → ι) := ⟨I₀⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin d → ι => v (of (u ∘ I)).det
  set A := of (u ∘ I) with hA
  have hpos : 0 < v A.det := (v.pos hI₀).trans_le (hI I₀)
  have hinv := A.nonsing_inv_mul (v.pos_iff.1 hpos).isUnit
  refine ⟨I, A⁻¹, hinv, fun k l => ?_⟩
  rw [← one_div c, le_div_iff₀' hc]
  refine h (fun k => A⁻¹ k l) 1 zero_le_one (fun i => ?_) k
  have e : of (u ∘ Function.update I l i) = A.updateRow l (∑ k, (u i ᵥ* A⁻¹) k • A k) := by
    rw [← vecMul_eq_sum, vecMul_vecMul, hinv, vecMul_one, Function.comp_update]
    rfl
  have hle := hI (Function.update I l i)
  rw [e, det_updateRow_sum, smul_eq_mul, map_mul] at hle
  exact (mul_le_iff_le_one_left hpos).1 hle

theorem pow_le_abv_det (hv : IsNonarchimedean v) (hc : 0 < c) {M A : Matrix (Fin d) (Fin d) K}
    (h : M * A = 1) (hM : ∀ k l, v (M k l) ≤ c⁻¹) : c ^ d ≤ v A.det := by
  have h₁ := mul_le_mul_of_nonneg_right (abv_det_le hv (by positivity) hM) (v.nonneg A.det)
  rwa [← map_mul, ← det_mul, h, det_one, map_one, inv_pow, one_le_inv_mul₀ (by positivity)] at h₁

theorem exists_pow_sub_smul_mem {O M ι : Type} [CommRing O] [AddCommGroup M] [Module O M] [Fintype ι]
    (N : Submodule O M) (𝔞 : Ideal O) (η : ι → M) (g : O) (a : Matrix ι ι O) (ha : ∀ i k, a i k ∈ 𝔞)
    (h : ∀ i, g • η i - ∑ k, a i k • η k ∈ N) : ∃ D, g ^ Fintype.card ι - D ∈ 𝔞 ∧ ∀ i, D • η i ∈ N := by
  classical
  set A := diagonal (fun _ => g) - a with hA
  refine ⟨A.det, ?_, fun i => ?_⟩
  · have e : (Ideal.Quotient.mk 𝔞).mapMatrix A = diagonal fun _ => Ideal.Quotient.mk 𝔞 g := by
      ext i k
      simp [hA, diagonal_apply, Ideal.Quotient.eq_zero_iff_mem.2 (ha i k), apply_ite (Ideal.Quotient.mk 𝔞)]
    rw [← Ideal.Quotient.eq, RingHom.map_det, e]
    simp
  · have h₁ : ∀ i, ∑ k, A i k • η k ∈ N := fun i => by simpa [hA, sub_smul, diagonal_apply] using h i
    have h₂ : ∑ k, (A.adjugate * A) i k • η k ∈ N := by
      simp only [mul_apply, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      exact sum_mem fun j _ => by rw [← Finset.smul_sum]; exact N.smul_mem _ (h₁ j)
    simpa [adjugate_mul, one_apply] using h₂

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
