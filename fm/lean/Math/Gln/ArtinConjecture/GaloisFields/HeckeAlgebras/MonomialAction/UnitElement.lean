import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialAction.Linearity
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialActionDictionary
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {P : Type} {b : ℕ} {R : Type} [CommRing R]

theorem mwOf_injective {e e' : P → Fin (2 * b + 1) → ℤ} {σ σ' : P → Equiv.Perm (Fin (2 * b + 1))}
    (h : affineWeylElementOf e σ = affineWeylElementOf e' σ') : e = e' ∧ σ = σ' :=
  ⟨congrArg (fun x : MWt P b => fun w => (x w).1) h, congrArg (fun x : MWt P b => fun w => (x w).2) h⟩

theorem inLeviWeylGroup_of (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    InLeviWeylGroup (affineWeylElementOf e σ) ↔ e = 0 ∧ σ ∈ ProductParabolicWeylGroup P b := inLeviWeylGroup_iff _

theorem pe_eq_zero_iff (e : P → Fin (2 * b + 1) → ℤ) (v : P → Equiv.Perm (Fin (2 * b + 1))) : pe e v = 0 ↔ e = 0 := by
  constructor
  · intro h
    have := congrArg (fun f => pe f v⁻¹) h
    simp only [pe_pe_eq_pe_mul, inv_mul_cancel, permuteExponent_one] at this
    exact this.trans (permuteExponent_zero _)
  · rintro rfl; exact permuteExponent_zero _

theorem mul_mul_mem_productWeyl_iff {σ v v' : P → Equiv.Perm (Fin (2 * b + 1))} (hv : v ∈ ProductParabolicWeylGroup P b) (hv' : v' ∈ ProductParabolicWeylGroup P b) :
    v * σ * v' ∈ ProductParabolicWeylGroup P b ↔ σ ∈ ProductParabolicWeylGroup P b := by
  rw [Subgroup.mul_mem_cancel_right _ hv', Subgroup.mul_mem_cancel_left _ hv]

theorem tr_one {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T) :
    ∃ τ0 ∈ T, τ0 ∈ ProductParabolicWeylGroup P b ∧ ∀ τ ∈ T, τ ∈ ProductParabolicWeylGroup P b → τ = τ0 := by
  obtain ⟨τ0, h0, h1⟩ := hT.1 1
  rw [mul_one] at h1
  have h2 : τ0 ∈ ProductParabolicWeylGroup P b := by simpa using (ProductParabolicWeylGroup P b).inv_mem h1
  refine ⟨τ0, h0, h2, fun τ hτ hτH => (hT.2 τ0 h0 τ hτ ((ProductParabolicWeylGroup P b).mul_mem h1 hτH)).symm⟩

theorem sum_tr_one {M : Type} [AddCommMonoid M] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T)
    (F : (P → Equiv.Perm (Fin (2 * b + 1))) → M) (hF : ∀ τ ∈ ProductParabolicWeylGroup P b, F τ = F 1) :
    ∑ τ ∈ T, (if τ ∈ ProductParabolicWeylGroup P b then F τ else 0) = F 1 := by
  obtain ⟨τ0, h0, hH, hu⟩ := tr_one hT
  rw [Finset.sum_eq_single τ0]
  · rw [if_pos hH, hF τ0 hH]
  · intro τ hτ hne
    rw [if_neg]
    exact fun h => hne (hu τ hτ h)
  · exact fun h => absurd h0 h

theorem leviWeylIndicator_apply (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    (leviWeylIndicator (affineWeylElementOf e σ) : R) = if e = 0 ∧ σ ∈ ProductParabolicWeylGroup P b then 1 else 0 := by
  unfold leviWeylIndicator
  by_cases h : e = 0 ∧ σ ∈ ProductParabolicWeylGroup P b
  · rw [if_pos ((inLeviWeylGroup_of e σ).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((inLeviWeylGroup_of e σ).1 h')), if_neg h]

theorem biInvariant_leviWeylIndicator : BiInv (leviWeylIndicator : MWt P b → R) := by
  intro e σ v v' hv hv'
  rw [leviWeylIndicator_apply, leviWeylIndicator_apply, pe_eq_zero_iff, mul_mul_mem_productWeyl_iff hv hv']

theorem leviWeylIndicator_support : Sup (leviWeylIndicator : MWt P b → R) 0 := by
  intro e σ h w a
  rw [leviWeylIndicator_apply] at h
  split_ifs at h with h1
  · rw [h1.1]; simp
  · exact absurd rfl h

theorem affineWeylPolynomialAction_leviWeylIndicator [Fintype P] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T)
    {y : MvPolynomial (P × Fin (2 * b + 1)) R} (hy : IsBlockWeylInvariant y) : affineWeylPolynomialAction T leviWeylIndicator y = y := by
  rw [act_box T leviWeylIndicator_support, Finset.sum_eq_single (0 : P → Fin (2 * b + 1) → ℤ)]
  · calc ∑ τ ∈ T, (leviWeylIndicator (affineWeylElementOf 0 τ) : R) • opL (0 : P → Fin (2 * b + 1) → ℤ) τ y
          = ∑ τ ∈ T, (if τ ∈ ProductParabolicWeylGroup P b then y else 0) := Finset.sum_congr rfl fun τ _ => by
            rw [leviWeylIndicator_apply]
            by_cases h : τ ∈ ProductParabolicWeylGroup P b
            · rw [if_pos ⟨rfl, h⟩, if_pos h, one_smul, monomialOperator_apply, inv_fix hy h, mon_zero, one_mul]
            · rw [if_neg (fun h' => h h'.2), if_neg h, zero_smul]
      _ = y := sum_tr_one hT (fun _ => y) (fun _ _ => rfl)
  · intro e _ he
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [leviWeylIndicator_apply, if_neg (fun h => he h.1), zero_smul]
  · intro h; exact absurd ((mem_exponentBoxFinset _ _).2 fun w a => by simp) h

theorem finiteWeylIndicator_apply (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) :
    (finiteWeylIndicator (affineWeylElementOf e σ) : R) = if e = 0 then 1 else 0 := by
  unfold finiteWeylIndicator
  congr 1
  exact propext ⟨fun h => funext h, fun h w => congrFun h w⟩

theorem biInvariant_finiteWeylIndicator : BiInv (finiteWeylIndicator : MWt P b → R) := by
  intro e σ v v' _ _
  rw [finiteWeylIndicator_apply, finiteWeylIndicator_apply, pe_eq_zero_iff]

theorem finiteWeylIndicator_support : Sup (finiteWeylIndicator : MWt P b → R) 0 := by
  intro e σ h w a
  rw [finiteWeylIndicator_apply] at h
  split_ifs at h with h1
  · rw [h1]; simp
  · exact absurd rfl h

theorem affineWeylPolynomialAction_finiteWeylIndicator [Fintype P] (T : Finset (P → Equiv.Perm (Fin (2 * b + 1))))
    (y : MvPolynomial (P × Fin (2 * b + 1)) R) : affineWeylPolynomialAction T finiteWeylIndicator y = ∑ τ ∈ T, rename (placewisePermutation τ) y := by
  rw [act_box T finiteWeylIndicator_support, Finset.sum_eq_single (0 : P → Fin (2 * b + 1) → ℤ)]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    simp [finiteWeylIndicator_apply, monomialOperator_apply, mon_zero]
  · intro e _ he
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [finiteWeylIndicator_apply, if_neg he, zero_smul]
  · intro h; exact absurd ((mem_exponentBoxFinset _ _).2 fun w a => by simp) h

end ArtinGaloisProofs.MonomialActionDictionary
