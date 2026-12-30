import Mathlib

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotC5

open Matrix

variable {R Ω : Type} [CommRing R] [Field Ω] (f : R →+* Ω)
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem mat_eq {S : Type} [CommRing S] {m n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix m n S} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  apply Matrix.toLin'.injective
  exact LinearMap.ext fun v => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h]

theorem sum_mulVec' {S : Type} [CommRing S] (s : Finset ℕ) (A : ℕ → Matrix ι ι S) (v : ι → S) :
    (∑ i ∈ s, A i) *ᵥ v = ∑ i ∈ s, A i *ᵥ v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

theorem finrank_ker (M : Matrix ι ι R) (U : Matrix ι ι' R) (W : Matrix ι' ι R) (h : ℕ)
    (hΩ : (h : Ω) ≠ 0) (hWU : ∀ v, W *ᵥ (U *ᵥ v) = (h : R) • v)
    (hUW : ∀ v, U *ᵥ (W *ᵥ v) = ∑ i ∈ Finset.range h, (M ^ i) *ᵥ v)
    (hMU : ∀ v, M *ᵥ (U *ᵥ v) = U *ᵥ v) :
    Module.finrank Ω (LinearMap.ker (Matrix.toLin' (M.map f) - 1)) = Fintype.card ι' := by
  have eWU : W * U = (h : R) • (1 : Matrix ι' ι' R) :=
    mat_eq fun v => by rw [← mulVec_mulVec, hWU, smul_mulVec, one_mulVec]
  have eUW : U * W = ∑ i ∈ Finset.range h, M ^ i :=
    mat_eq fun v => by rw [← mulVec_mulVec, hUW, sum_mulVec']
  have eMU : M * U = U := mat_eq fun v => by rw [← mulVec_mulVec, hMU]
  have fWU : W.map f * U.map f = (h : Ω) • (1 : Matrix ι' ι' Ω) := by
    rw [← Matrix.map_mul, eWU]
    ext i j
    simp [Matrix.one_apply, apply_ite f]
  have fUW : U.map f * W.map f = ∑ i ∈ Finset.range h, (M.map f) ^ i := by
    rw [← Matrix.map_mul, eUW]
    have e := map_sum (RingHom.mapMatrix (m := ι) f) (fun i => M ^ i) (Finset.range h)
    simp only [RingHom.mapMatrix_apply, map_pow] at e
    rw [e]
  have fMU : M.map f * U.map f = U.map f := by rw [← Matrix.map_mul, eMU]
  have hinj : Function.Injective (Matrix.toLin' (U.map f)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [Matrix.toLin'_apply] at hw
    have e1 : (W.map f * U.map f) *ᵥ w = 0 := by rw [← mulVec_mulVec, hw, mulVec_zero]
    rw [fWU, smul_mulVec, one_mulVec, smul_eq_zero] at e1
    exact e1.resolve_left hΩ
  have hker : LinearMap.ker (Matrix.toLin' (M.map f) - 1) =
      LinearMap.range (Matrix.toLin' (U.map f)) := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply,
      Module.End.one_apply, Matrix.toLin'_apply, sub_eq_zero]
    constructor
    · intro hv
      have hpow : ∀ i : ℕ, ((M.map f) ^ i) *ᵥ v = v := fun i => by
        induction i with
        | zero => rw [pow_zero, one_mulVec]
        | succ i ih => rw [pow_succ, ← mulVec_mulVec, hv, ih]
      refine ⟨(h : Ω)⁻¹ • (W.map f *ᵥ v), ?_⟩
      rw [mulVec_smul, mulVec_mulVec, fUW, sum_mulVec', Finset.sum_congr rfl fun i _ => hpow i,
        Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul Ω, smul_smul,
        inv_mul_cancel₀ hΩ, one_smul]
    · rintro ⟨w, rfl⟩
      rw [mulVec_mulVec, fMU]
  rw [hker, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

end YFixQuotC5
end H
end PadicSections
