import Mathlib
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FlagDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TriangularFlags.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TriangularFlags.LagrangeIdempotents

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.MatrixOrderBasic
open ArtinAllFields.Gal ArtinAllFields.EisensteinLadder Polynomial Matrix

variable {n : ℕ} {Ω : Type} [Field Ω]

theorem isNilpotent_of_trace_pow [CharZero Ω] (M : Mat n Ω) (h : ∀ k, (M ^ (k + 1)).trace = 0) : IsNilpotent M := by
  classical
  obtain ⟨q, hq, hX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.charpoly M.charpoly_monic.ne_zero 0
  simp only [map_zero, sub_zero] at hq hX
  set m := M.charpoly.rootMultiplicity 0
  have hp : aeval M (X ^ (m + 1) * q) = 0 := by
    rw [pow_succ', mul_assoc, ← hq, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  obtain ⟨u, v, huv⟩ := (Polynomial.irreducible_X.coprime_iff_not_dvd.2 hX).pow_left (m := m + 1)
  have htr : ∀ w : Polynomial Ω, (aeval M (w * X ^ (m + 1))).trace = 0 := by
    intro w
    induction w using Polynomial.induction_on' with
    | add a b ha hb => simp only [add_mul, map_add, Matrix.trace_add, ha, hb, add_zero]
    | monomial k a =>
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, aeval_monomial, ← Algebra.smul_def, Matrix.trace_smul,
        ← add_assoc, h, smul_zero]
  have he : IsIdempotentElem (aeval M (u * X ^ (m + 1))) := by
    rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub,
      show u * X ^ (m + 1) * (u * X ^ (m + 1)) - u * X ^ (m + 1) = -(u * v) * (X ^ (m + 1) * q) by
        linear_combination (u * X ^ (m + 1)) * huv, map_mul, hp, mul_zero]
  have he' : IsIdempotentElem (Matrix.toLinAlgEquiv' (aeval M (u * X ^ (m + 1)))) := he.map Matrix.toLinAlgEquiv'
  have hproj := LinearMap.IsProj.trace (p := LinearMap.range (Matrix.toLinAlgEquiv' (aeval M (u * X ^ (m + 1)))))
    (f := Matrix.toLinAlgEquiv' (aeval M (u * X ^ (m + 1))))
    ⟨fun x => LinearMap.mem_range_self _ x, by rintro _ ⟨y, rfl⟩; exact LinearMap.congr_fun he' y⟩
  have ht : LinearMap.trace Ω _ (Matrix.toLinAlgEquiv' (aeval M (u * X ^ (m + 1)))) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace Ω (Pi.basisFun Ω (Fin (n + 1)))]
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact (congrArg Matrix.trace (LinearMap.toMatrix'_toLin' _)).trans (htr u)
  rw [ht, eq_comm, Nat.cast_eq_zero, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hproj
  have e0 : aeval M (u * X ^ (m + 1)) = 0 := (EmbeddingLike.map_eq_zero_iff (f := Matrix.toLinAlgEquiv')).1 hproj
  refine ⟨m + 1, ?_⟩
  calc M ^ (m + 1) = aeval M (X ^ (m + 1) * (u * X ^ (m + 1)) + v * (X ^ (m + 1) * q)) := by
        rw [show X ^ (m + 1) * (u * X ^ (m + 1)) + v * (X ^ (m + 1) * q) = X ^ (m + 1) by
          linear_combination (X ^ (m + 1)) * huv]
        simp
    _ = 0 := by rw [map_add, map_mul _ _ (u * _), map_mul _ v, e0, hp, mul_zero, mul_zero, add_zero]

theorem exists_hasFlag' {D : Type} [Group D] [CharZero Ω] (ρ : D →* Mat n Ω) (δ : Fin (n + 1) → D →* Ω)
    (h : ∀ g, (ρ g).trace = ∑ i, δ i g) (h0 : ∃ g, Function.Injective fun i => δ i g) :
    ∃ π : Equiv.Perm (Fin (n + 1)), HasFlag ρ fun i => δ (π i) := by
  classical
  obtain ⟨g₀, hinj⟩ := h0
  let lam := fun i => δ i g₀
  obtain ⟨L, hL, -⟩ := exists_lagrange lam fun i j hij => (sub_ne_zero.2 (hinj.ne hij)).isUnit
  have htr : ∀ (σ : D →* Mat n Ω), (∀ g, (σ g).trace = ∑ i, δ i g) → ∀ a : MonoidAlgebra Ω D,
      (MonoidAlgebra.lift Ω (Mat n Ω) D σ a).trace = ∑ i, MonoidAlgebra.lift Ω Ω D (δ i) a := by
    intro σ hσ a
    induction a using MonoidAlgebra.induction_on with
    | of g => simp [hσ]
    | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
    | smul r a ha => simp [ha, Finset.mul_sum]
  let x₀ : MonoidAlgebra Ω D := MonoidAlgebra.of Ω D g₀
  have hx₀ : ∀ j, MonoidAlgebra.lift Ω Ω D (δ j) x₀ = lam j := fun j => by simp [x₀, lam]
  have hdet : ∀ i, (Matrix.scalar (Fin (n + 1)) (lam i) - ρ g₀).det = 0 := by
    intro i
    by_contra hd
    have hunit : IsUnit (Matrix.scalar (Fin (n + 1)) (lam i) - ρ g₀) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
    let Q : Polynomial Ω := ∏ j ∈ Finset.univ.erase i, (X - C (lam j))
    let N : Polynomial Ω := ∏ j, (X - C (lam j))
    have e : ∀ p : Polynomial Ω, MonoidAlgebra.lift Ω (Mat n Ω) D ρ (aeval x₀ p) = aeval (ρ g₀) p := fun p => by
      rw [← aeval_algHom_apply]; simp [x₀]
    have hN : IsNilpotent (aeval (ρ g₀) N) := by
      refine isNilpotent_of_trace_pow _ fun k => ?_
      rw [← e, ← map_pow, htr ρ h]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_pow, ← aeval_algHom_apply, hx₀, coe_aeval_eq_eval, eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp), zero_pow (Nat.succ_ne_zero k)]
    have hQ : IsNilpotent (aeval (ρ g₀) Q) := by
      obtain ⟨k, hk⟩ := hN
      refine ⟨k, ?_⟩
      have hu : IsUnit (aeval (ρ g₀) (X - C (lam i))) := by
        have : aeval (ρ g₀) (X - C (lam i)) = -(Matrix.scalar (Fin (n + 1)) (lam i) - ρ g₀) := by
          simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
        rw [this]; exact hunit.neg
      rw [show N = (X - C (lam i)) * Q from (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm,
        ← map_pow, mul_pow, map_mul, map_pow] at hk
      rw [← map_pow]
      exact (hu.pow k).mul_right_eq_zero.1 hk
    have ht := (Matrix.isNilpotent_trace_of_isNilpotent hQ).eq_zero
    rw [← e, htr ρ h, Finset.sum_eq_single i] at ht
    · rw [← aeval_algHom_apply, hx₀, coe_aeval_eq_eval, eval_prod, Finset.prod_eq_zero_iff] at ht
      obtain ⟨j, hj, hj'⟩ := ht
      exact Finset.ne_of_mem_erase hj (hinj (sub_eq_zero.1 (by simpa using hj'))).symm
    · intro j _ hj
      rw [← aeval_algHom_apply, hx₀, coe_aeval_eq_eval, eval_prod]
      exact Finset.prod_eq_zero (i := j) (by simp [hj]) (by simp)
    · simp
  obtain ⟨P, hP⟩ := exists_diag (ρ g₀) lam hinj hdet
  let f := conjHom (R := Ω) (P⁻¹)
  let ρ' : D →* Mat n Ω := f.toRingHom.toMonoidHom.comp ρ
  have hρ' : ∀ g, ρ' g = f (ρ g) := fun g => rfl
  have htr' : ∀ g, (ρ' g).trace = ∑ i, δ i g := fun g => by
    rw [hρ', conjHom_apply, inv_inv, Matrix.trace_units_conj', h]
  let M := MonoidAlgebra.lift Ω (Mat n Ω) D ρ'
  let d := fun i => MonoidAlgebra.lift Ω Ω D (δ i)
  let ε := fun i => aeval x₀ (L i)
  have hε : ∀ i, M (ε i) = Matrix.single i i 1 := by
    intro i
    have hG : M x₀ = Matrix.diagonalAlgHom Ω lam := by
      simp [M, x₀, hρ', f]
      simpa using hP
    rw [← aeval_algHom_apply, hG, aeval_algHom_apply]
    ext a b
    rw [Matrix.diagonalAlgHom_apply, Matrix.diagonal_apply, Matrix.single_apply, Polynomial.aeval_pi_apply]
    simp only [coe_aeval_eq_eval, hL]
    grind
  have hdε : ∀ i j, d j (ε i) = if i = j then 1 else 0 := fun i j => by
    simp only [d, ε, ← aeval_algHom_apply, hx₀, coe_aeval_eq_eval, hL]
  have hmid : ∀ a b i l k, M (a * ε l * b) i k = M a i l * M b l k := by
    intro a b i l k
    rw [map_mul, map_mul, hε, Matrix.mul_apply, Finset.sum_eq_single l]
    · simp
    · intro x _ hx; rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]
    · simp
  have hii : ∀ a i, M a i i = d i a := by
    intro a i
    have : (M (ε i * a)).trace = M a i i := by
      rw [map_mul, hε, Matrix.trace_mul_comm, Matrix.trace]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; exact Matrix.mul_single_apply_of_ne _ _ _ _ _ hx _
      · simp
    rw [← this, htr ρ' htr', Finset.sum_eq_single i]
    · change d i (ε i * a) = d i a
      rw [map_mul, hdε, if_pos rfl, one_mul]
    · intro j _ hj
      change d j (ε i * a) = 0
      rw [map_mul, hdε, if_neg hj.symm, zero_mul]
    · simp
  let r : Fin (n + 1) → Fin (n + 1) → Prop := fun i k => ∃ a, M a i k ≠ 0
  have rrefl : ∀ i, r i i := fun i => ⟨1, by simp⟩
  have rtrans : ∀ i l k, r i l → r l k → r i k := fun i l k ⟨a, ha⟩ ⟨b, hb⟩ =>
    ⟨a * ε l * b, by rw [hmid]; exact mul_ne_zero ha hb⟩
  have ranti : ∀ i k, i ≠ k → r i k → ¬ r k i := fun i k hik ⟨a, ha⟩ ⟨b, hb⟩ => by
    have e : d i (a * ε k * b) = 0 := by rw [map_mul, map_mul, hdε, if_neg hik.symm, mul_zero, zero_mul]
    rw [← hii, hmid] at e
    exact mul_ne_zero ha hb e
  let rank : Fin (n + 1) → ℕ := fun i => (Finset.univ.filter fun l => r l i).card
  have hlt : ∀ i k, i ≠ k → r i k → rank i < rank k := fun i k hik hr => by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨k, ?_, ?_⟩)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact rtrans _ _ _ hl hr
    · simp [rrefl]
    · simpa using ranti i k hik hr
  refine ⟨Tuple.sort rank, ?_⟩
  have hup : ∀ g l k, (Tuple.sort rank).symm k < (Tuple.sort rank).symm l → ρ' g l k = 0 := by
    intro g l k hkl
    by_contra hne
    have hlk : l ≠ k := by rintro rfl; exact lt_irrefl _ hkl
    have hm := Tuple.monotone_sort rank hkl.le
    simp only [Function.comp, Equiv.apply_symm_apply] at hm
    exact absurd (hlt l k hlk ⟨MonoidAlgebra.of Ω D g, by simpa [M] using hne⟩) (not_lt.2 hm)
  have h1 := hasFlag_of_upper (Tuple.sort rank) (fun g => ρ' g) hup
  have hd : (fun i g => ρ' g (Tuple.sort rank i) (Tuple.sort rank i)) = fun i g => δ (Tuple.sort rank i) g := by
    funext i g
    simpa [M, d] using hii (MonoidAlgebra.of Ω D g) (Tuple.sort rank i)
  rw [hd] at h1
  have h2 := hasFlag_map (conjHom (R := Ω) P) h1
  have : (fun g => conjHom (R := Ω) P (ρ' g)) = fun g => ρ g := by
    funext g; simp [hρ', f, mul_assoc]
  rwa [this] at h2

end ArtinAllFieldsProofs.MatrixOrderBasic
