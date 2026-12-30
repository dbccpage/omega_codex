import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialAction.ElementarySymmetric
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialActionDictionary
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {P : Type} {b : ℕ} {R : Type} [CommRing R]

def exponentFinsupp [Fintype P] (f : P → Fin (2 * b + 1) → ℤ) : (P × Fin (2 * b + 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => (f v.1 v.2).toNat)

theorem mon_monomial [Fintype P] (f : P → Fin (2 * b + 1) → ℤ) :
    (affineWeylMonomial f : MvPolynomial (P × Fin (2 * b + 1)) R) = monomial (exponentFinsupp f) 1 := by
  rw [mon_eq, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), C_1, one_mul]
  rfl

theorem exponentFinsupp_inj [Fintype P] {f g : P → Fin (2 * b + 1) → ℤ} (hf : NN f) (hg : NN g) (h : exponentFinsupp f = exponentFinsupp g) :
    f = g := by
  funext w a
  have := DFunLike.congr_fun h (w, a)
  simp [exponentFinsupp] at this
  have h1 := Int.toNat_of_nonneg (hf w a)
  have h2 := Int.toNat_of_nonneg (hg w a)
  omega

def cM (M : ℤ) : P → Fin (2 * b + 1) → ℤ := fun _ a => if a.val < b + 1 then M else 0

theorem sep [Fintype P] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T) {D : ℤ} (hD0 : 0 ≤ D)
    {e e0 : P → Fin (2 * b + 1) → ℤ} (he : Box D e) (he0 : Box D e0)
    {τ τ0 : P → Equiv.Perm (Fin (2 * b + 1))} (hτ : τ ∈ T) (hτ0 : τ0 ∈ T)
    (h : exponentFinsupp (e + pe (cM (D + 1)) τ) = exponentFinsupp (e0 + pe (cM (D + 1)) τ0)) : e = e0 ∧ τ = τ0 := by
  have nn : ∀ (f : P → Fin (2 * b + 1) → ℤ) (π : P → Equiv.Perm (Fin (2 * b + 1))), Box D f →
      NN (f + pe (cM (D + 1)) π) := by
    intro f π hf w a
    have := (hf w a).1
    simp only [Pi.add_apply, pe, cM]
    split_ifs <;> omega
  have hfg := exponentFinsupp_inj (nn e τ he) (nn e0 τ0 he0) h
  have key : ∀ w a, (((τ w)⁻¹ a).val < b + 1 ↔ ((τ0 w)⁻¹ a).val < b + 1) := by
    intro w a
    have := congrFun (congrFun hfg w) a
    have h1 := he w a
    have h2 := he0 w a
    simp only [Pi.add_apply, pe, cM] at this
    constructor
    · intro hl
      by_contra hr
      rw [if_pos hl, if_neg hr] at this
      omega
    · intro hr
      by_contra hl
      rw [if_pos hr, if_neg hl] at this
      omega
  have hH : τ⁻¹ * τ0 ∈ ProductParabolicWeylGroup P b := by
    rw [mem_productParabolicWeylGroup_iff]
    intro w a
    have := key w (τ0 w a)
    have e1 : (τ0 w)⁻¹ (τ0 w a) = a := by simp
    rw [e1] at this
    exact this
  have ht := hT.2 τ hτ τ0 hτ0 hH
  subst ht
  refine ⟨?_, rfl⟩
  exact add_right_cancel hfg

theorem faithful [Fintype P] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T) {φ : MWt P b → R}
    (hb : BiInv φ) {D : ℤ} (hD : Sup φ D) (hD0 : 0 ≤ D)
    (h : ∀ y : MvPolynomial (P × Fin (2 * b + 1)) R, IsBlockWeylInvariant y → affineWeylPolynomialAction T φ y = 0) : φ = 0 := by
  set c : P → Fin (2 * b + 1) → ℤ := cM (D + 1) with hc
  have hcn : NN c := by
    intro w a; simp only [hc, cM]; split_ifs <;> omega
  have hy : IsBlockWeylInvariant (affineWeylMonomial c : MvPolynomial (P × Fin (2 * b + 1)) R) := by
    intro v hv
    rw [rename_mon]
    congr 1
    funext w a
    simp only [pe, hc, cM]
    have : (((v w)⁻¹ a : Fin (2 * b + 1)) : ℕ) < b + 1 ↔ (a : ℕ) < b + 1 :=
      (BlockPermutationGroup (2 * b + 1) (b + 1)).inv_mem (hv w) a
    by_cases h1 : (a : ℕ) < b + 1
    · rw [if_pos (this.2 h1), if_pos h1]
    · rw [if_neg (fun h2 => h1 (this.1 h2)), if_neg h1]
  have zero := h _ hy
  rw [act_box T hD] at zero
  have expand : ∀ e ∈ exponentBoxFinset D, ∀ τ ∈ T, φ (affineWeylElementOf e τ) • opL e τ (affineWeylMonomial c) =
      φ (affineWeylElementOf e τ) • (monomial (exponentFinsupp (e + pe c τ)) 1 : MvPolynomial (P × Fin (2 * b + 1)) R) := by
    intro e he τ _
    rw [monomialOperator_apply, rename_mon, ← mon_add (e' := pe c τ) (nn_of_box he) (fun w _ => hcn w _), mon_monomial]
  have coef : ∀ e0 ∈ exponentBoxFinset D, ∀ τ0 ∈ T, φ (affineWeylElementOf e0 τ0) = 0 := by
    intro e0 he0 τ0 hτ0
    have := congrArg (coeff (exponentFinsupp (e0 + pe c τ0))) zero
    rw [Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun τ hτ => expand e he τ hτ] at this
    simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, coeff_zero] at this
    rw [Finset.sum_eq_single_of_mem e0 he0, Finset.sum_eq_single_of_mem τ0 hτ0] at this
    · simpa using this
    · intro τ hτ hne
      rw [if_neg, mul_zero]
      intro heq
      exact hne (sep hT hD0 ((mem_exponentBoxFinset _ _).1 he0) ((mem_exponentBoxFinset _ _).1 he0) hτ hτ0 heq).2
    · intro e he hne
      refine Finset.sum_eq_zero fun τ hτ => ?_
      rw [if_neg, mul_zero]
      intro heq
      exact hne (sep hT hD0 ((mem_exponentBoxFinset _ _).1 he) ((mem_exponentBoxFinset _ _).1 he0) hτ hτ0 heq).1
  funext x
  rw [← eta_of x]
  by_contra hne
  have hbox := hD _ _ hne
  obtain ⟨τ0, hτ0, hτσ⟩ := hT.1 (fun w => (x w).2)
  have h2 := hb (fun w => (x w).1) τ0 1 (τ0⁻¹ * fun w => (x w).2) (ProductParabolicWeylGroup P b).one_mem hτσ
  rw [permuteExponent_one, one_mul, mul_inv_cancel_left] at h2
  exact hne (h2.trans (coef _ ((mem_exponentBoxFinset _ _).2 hbox) τ0 hτ0))

end ArtinGaloisProofs.MonomialActionDictionary
