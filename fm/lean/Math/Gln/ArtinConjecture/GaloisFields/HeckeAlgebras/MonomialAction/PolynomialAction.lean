import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialAction.BiInvariantFunctions
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialActionDictionary
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {P : Type} {b : ℕ} {R : Type} [CommRing R]

def opL (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    MvPolynomial (P × Fin (2 * b + 1)) R →ₗ[R] MvPolynomial (P × Fin (2 * b + 1)) R :=
  (LinearMap.mulLeft R (affineWeylMonomial e)).comp (rename (placewisePermutation σ)).toLinearMap

theorem monomialOperator_apply (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1)))
    (y : MvPolynomial (P × Fin (2 * b + 1)) R) : opL e σ y = affineWeylMonomial e * rename (placewisePermutation σ) y := rfl

theorem mon_eq [Fintype P] (e : P → Fin (2 * b + 1) → ℤ) :
    (affineWeylMonomial e : MvPolynomial (P × Fin (2 * b + 1)) R) = ∏ v, X v ^ (e v.1 v.2).toNat := by
  unfold affineWeylMonomial; exact finprod_eq_prod_of_fintype _

theorem mon_zero [Fintype P] : (affineWeylMonomial (0 : P → Fin (2 * b + 1) → ℤ) : MvPolynomial (P × Fin (2 * b + 1)) R) = 1 := by
  rw [mon_eq]; simp

def NN (e : P → Fin (2 * b + 1) → ℤ) : Prop := ∀ w a, 0 ≤ e w a

theorem mon_add [Fintype P] {e e' : P → Fin (2 * b + 1) → ℤ} (he : NN e) (he' : NN e') :
    (affineWeylMonomial (e + e') : MvPolynomial (P × Fin (2 * b + 1)) R) = affineWeylMonomial e * affineWeylMonomial e' := by
  rw [mon_eq, mon_eq, mon_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_add, Pi.add_apply, Pi.add_apply, Int.toNat_add (he _ _) (he' _ _)]

theorem permuteVariable_comp (σ τ : P → Equiv.Perm (Fin (2 * b + 1))) : placewisePermutation σ ∘ placewisePermutation τ = placewisePermutation (σ * τ) := by
  funext v; simp [placewisePermutation, Pi.mul_apply, Equiv.Perm.mul_apply]

theorem rename_rename_permuteVariable (σ τ : P → Equiv.Perm (Fin (2 * b + 1))) (y : MvPolynomial (P × Fin (2 * b + 1)) R) :
    rename (placewisePermutation σ) (rename (placewisePermutation τ) y) = rename (placewisePermutation (σ * τ)) y := by
  rw [rename_rename, permuteVariable_comp]

def permuteVariableEquiv (σ : P → Equiv.Perm (Fin (2 * b + 1))) : P × Fin (2 * b + 1) ≃ P × Fin (2 * b + 1) where
  toFun := placewisePermutation σ
  invFun := placewisePermutation σ⁻¹
  left_inv v := by simp [placewisePermutation]
  right_inv v := by simp [placewisePermutation]

theorem rename_mon [Fintype P] (σ : P → Equiv.Perm (Fin (2 * b + 1))) (e : P → Fin (2 * b + 1) → ℤ) :
    rename (placewisePermutation σ) (affineWeylMonomial e : MvPolynomial (P × Fin (2 * b + 1)) R) = affineWeylMonomial (pe e σ) := by
  rw [mon_eq, mon_eq, map_prod]
  refine Fintype.prod_equiv (permuteVariableEquiv σ) _ _ fun v => ?_
  simp [permuteVariableEquiv, placewisePermutation, pe]

theorem inv_fix {y : MvPolynomial (P × Fin (2 * b + 1)) R} (hy : IsBlockWeylInvariant y) {v : P → Equiv.Perm (Fin (2 * b + 1))}
    (hv : v ∈ ProductParabolicWeylGroup P b) : rename (placewisePermutation v) y = y := hy v (mem_productParabolicWeylGroup_iff.1 hv)

theorem monomialOperator_comp [Fintype P] {e e' : P → Fin (2 * b + 1) → ℤ} (he : NN e) (he' : NN e')
    (σ σ' : P → Equiv.Perm (Fin (2 * b + 1))) (y : MvPolynomial (P × Fin (2 * b + 1)) R) :
    opL e σ (opL e' σ' y) = opL (e + pe e' σ) (σ * σ') y := by
  simp only [monomialOperator_apply, map_mul, rename_mon, rename_rename_permuteVariable]
  rw [mon_add (e' := pe e' σ) he (fun w _ => he' w _), mul_assoc]

theorem monomialOperator_mul_right_of_invariant [Fintype P] {y : MvPolynomial (P × Fin (2 * b + 1)) R} (hy : IsBlockWeylInvariant y)
    (e : P → Fin (2 * b + 1) → ℤ) (σ u : P → Equiv.Perm (Fin (2 * b + 1))) (hu : u ∈ ProductParabolicWeylGroup P b) :
    opL e (σ * u) y = opL e σ y := by
  rw [monomialOperator_apply, monomialOperator_apply, ← rename_rename_permuteVariable, inv_fix hy hu]

theorem box_permuteExponent {D : ℤ} {e : P → Fin (2 * b + 1) → ℤ} (h : Box D e) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    Box D (pe e σ) := fun w a => h w _

theorem act_box [Fintype P] (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) {φ : MWt P b → R} {D : ℤ}
    (hD : Sup φ D) (y : MvPolynomial (P × Fin (2 * b + 1)) R) :
    affineWeylPolynomialAction T φ y = ∑ e ∈ exponentBoxFinset D, ∑ τ ∈ T, φ (affineWeylElementOf e τ) • opL e τ y := by
  unfold affineWeylPolynomialAction
  rw [finsum_eq_sum_of_support_subset]
  · rfl
  intro e he
  rw [Function.mem_support] at he
  rw [Finset.mem_coe, mem_exponentBoxFinset]
  by_contra hne
  apply he
  refine Finset.sum_eq_zero fun τ _ => ?_
  by_cases h : φ (affineWeylElementOf e τ) = 0
  · rw [h, zero_smul]
  · exact absurd (hD e τ h) hne

theorem conv_box [Fintype P] (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) {φ : MWt P b → R} (ψ : MWt P b → R)
    {D : ℤ} (hD : Sup φ D) (x : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    affineWeylConvolution T φ ψ (affineWeylElementOf x σ) = ∑ e ∈ exponentBoxFinset D, ∑ τ ∈ T,
      φ (affineWeylElementOf e τ) * ψ (affineWeylElementOf (fun w a => x w (τ w a) - e w (τ w a)) (τ⁻¹ * σ)) := by
  unfold affineWeylConvolution
  rw [finsum_eq_sum_of_support_subset (s := exponentBoxFinset D)]
  · simp only [invmul_of]
  intro e he
  rw [Function.mem_support] at he
  rw [Finset.mem_coe, mem_exponentBoxFinset]
  by_contra hne
  apply he
  refine Finset.sum_eq_zero fun τ _ => ?_
  by_cases h : φ (affineWeylElementOf e τ) = 0
  · rw [h, zero_mul]
  · exact absurd (hD e τ h) hne

theorem act_inv [Fintype P] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T) {φ : MWt P b → R}
    (hb : BiInv φ) {D : ℤ} (hD : Sup φ D) {y : MvPolynomial (P × Fin (2 * b + 1)) R} (hy : IsBlockWeylInvariant y) :
    IsBlockWeylInvariant (affineWeylPolynomialAction T φ y) := by
  intro v hv'
  have hv : v ∈ ProductParabolicWeylGroup P b := mem_productParabolicWeylGroup_iff.2 hv'
  rw [act_box T hD]
  simp only [map_sum, map_smul, monomialOperator_apply, map_mul, rename_mon, rename_rename_permuteVariable]
  rw [Finset.sum_nbij' (fun e => pe e v) (fun e => pe e v⁻¹)
    (g := fun e => ∑ τ ∈ T, φ (affineWeylElementOf e (v * τ)) • (affineWeylMonomial e * rename (placewisePermutation (v * τ)) y))]
  · refine Finset.sum_congr rfl fun e _ => ?_
    have := tr_sum hT (fun π => φ (affineWeylElementOf e π) • (affineWeylMonomial e * rename (placewisePermutation π) y)) ?_ v
    · exact this
    intro π u hu
    have h1 := hb e π 1 u (ProductParabolicWeylGroup P b).one_mem hu
    rw [permuteExponent_one, one_mul] at h1
    rw [h1, ← rename_rename_permuteVariable, inv_fix hy hu]
  · intro e he; rw [mem_exponentBoxFinset] at he ⊢; exact box_permuteExponent he _
  · intro e he; rw [mem_exponentBoxFinset] at he ⊢; exact box_permuteExponent he _
  · intro e _; rw [pe_pe_eq_pe_mul, inv_mul_cancel, permuteExponent_one]
  · intro e _; rw [pe_pe_eq_pe_mul, mul_inv_cancel, permuteExponent_one]
  · intro e _
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h1 := hb e τ v 1 hv (ProductParabolicWeylGroup P b).one_mem
    rw [mul_one] at h1
    rw [h1]

end ArtinGaloisProofs.MonomialActionDictionary
