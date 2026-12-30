import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.CoordinatePrimes
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.SpecialPrimeStatements
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MvPowerSeries IsLocalRing ArtinGalois.FA
namespace ArtinGaloisProofs.F8A_setup

section B0
variable (O : Type) [CommRing O] (m f : ℕ) [NeZero f]

def differenceSubstitution : Fin m × ZMod f → B0 O m f := fun v => if v.2 = 0 then X v else X v - X (v.1, 0)
def sumSubstitution : Fin m × ZMod f → B0 O m f := fun v => if v.2 = 0 then X v else X v + X (v.1, 0)

lemma haF : HasSubst (differenceSubstitution O m f) :=
  hasSubst_of_constantCoeff_zero (fun v => by unfold differenceSubstitution; split_ifs <;> simp)
lemma hbF : HasSubst (sumSubstitution O m f) :=
  hasSubst_of_constantCoeff_zero (fun v => by unfold sumSubstitution; split_ifs <;> simp)

lemma subst_ab (x : B0 O m f) :
    substAlgHom (haF O m f) (substAlgHom (hbF O m f) x) = x := by
  rw [substAlgHom_comp_substAlgHom_apply, coe_substAlgHom]
  have : (fun s => substAlgHom (haF O m f) (sumSubstitution O m f s)) = X := by
    funext s
    unfold sumSubstitution
    split_ifs with h
    · rw [substAlgHom_X]; unfold differenceSubstitution; rw [if_pos h]
    · rw [map_add, substAlgHom_X, substAlgHom_X]; unfold differenceSubstitution; rw [if_neg h, if_pos rfl]; ring
  rw [this, subst_self]
  rfl

lemma subst_changeOfVariables_left_inv (x : B0 O m f) :
    substAlgHom (hbF O m f) (substAlgHom (haF O m f) x) = x := by
  rw [substAlgHom_comp_substAlgHom_apply, coe_substAlgHom]
  have : (fun s => substAlgHom (hbF O m f) (differenceSubstitution O m f s)) = X := by
    funext s
    unfold differenceSubstitution
    split_ifs with h
    · rw [substAlgHom_X]; unfold sumSubstitution; rw [if_pos h]
    · rw [map_sub, substAlgHom_X, substAlgHom_X]; unfold sumSubstitution; rw [if_neg h, if_pos rfl]; ring
  rw [this, subst_self]
  rfl

def Psi : B0 O m f ≃+* B0 O m f :=
  RingEquiv.ofRingHom (substAlgHom (haF O m f)).toRingHom (substAlgHom (hbF O m f)).toRingHom
    (RingHom.ext fun x => subst_ab O m f x) (RingHom.ext fun x => subst_changeOfVariables_left_inv O m f x)

lemma Psi_apply (x : B0 O m f) : Psi O m f x = substAlgHom (haF O m f) x := rfl

lemma Psi_X (v : Fin m × ZMod f) : Psi O m f (X v) = differenceSubstitution O m f v := by
  rw [Psi_apply, substAlgHom_X]

lemma Psi_C (r : O) : Psi O m f (C r) = C r := by
  rw [Psi_apply, coe_substAlgHom, subst_C]

def e0 : Fin m ↪ Fin m × ZMod f := ⟨fun i => (i, 0), fun i j h => by simpa using h⟩

@[simp] lemma e0_apply (i : Fin m) : e0 m f i = (i, 0) := rfl

lemma diag_rename_e0 (z : MvPowerSeries (Fin m) O) : diag O m f (rename (e0 m f) z) = z := by
  unfold diag
  rw [rename_rename]
  exact rename_id_apply (R := O) z

lemma Psi_rename_e0 (z : MvPowerSeries (Fin m) O) :
    Psi O m f (rename (e0 m f) z) = rename (e0 m f) z := by
  rw [Psi_apply, coe_substAlgHom, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) (haF O m f)]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [subst_X (haF O m f)]
  unfold differenceSubstitution
  exact if_pos rfl

lemma diag_changedVariable_eq_zero (v : Fin m × ZMod f) (hv : v.2 ≠ 0) : diag O m f (differenceSubstitution O m f v) = 0 := by
  unfold differenceSubstitution diag
  rw [if_neg hv, map_sub, rename_X, rename_X, sub_self]

lemma range_e0 : {v : Fin m × ZMod f | v ∉ Set.range (e0 m f)} = {v | v.2 ≠ 0} := by
  ext ⟨i, g⟩
  simp only [Set.mem_ofPred_eq, Set.mem_range, e0_apply, not_exists, Prod.mk.injEq, not_and]
  constructor
  · intro h hg
    exact h i rfl hg.symm
  · intro hg j _ hj
    exact hg hj.symm

lemma ker_le_map (x : B0 O m f) (hx : diag O m f x = 0) :
    x ∈ (Ideal.span ((fun v => (X v : B0 O m f)) '' {v | v.2 ≠ 0})).map (Psi O m f) := by
  set y := (Psi O m f).symm x with hy
  set z := killCompl (R := O) (e0 m f) y
  have h1 := sub_rename_killCompl_mem (e0 m f) y
  rw [range_e0] at h1
  have h3 : (Ideal.span ((fun v => (X v : B0 O m f)) '' {v | v.2 ≠ 0})).map (Psi O m f) ≤
      RingHom.ker (diag O m f) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, Psi_X]
    exact diag_changedVariable_eq_zero O m f v hv
  have hxy : x = Psi O m f (y - rename (e0 m f) z) + rename (e0 m f) z := by
    rw [map_sub, Psi_rename_e0, hy, RingEquiv.apply_symm_apply]; ring
  have h2 := h3 (Ideal.mem_map_of_mem (Psi O m f) h1)
  rw [RingHom.mem_ker] at h2
  have hz : z = 0 := by
    have := congrArg (diag O m f) hxy
    rw [map_add, hx, diag_rename_e0] at this
    have h2' : (diag O m f) (Psi O m f (y - rename (e0 m f) z)) = 0 := h2
    rw [h2', zero_add] at this
    exact this.symm
  have h1' : y - rename (e0 m f) z ∈ Ideal.span ((fun v => (X v : B0 O m f)) '' {v | v.2 ≠ 0}) := h1
  rw [hz, map_zero, sub_zero] at h1'
  rw [hxy, hz, map_zero, sub_zero, add_zero]
  exact Ideal.mem_map_of_mem _ h1'
end B0

section SpQsec
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m f : ℕ) [NeZero f]

open Classical in
def V0 (J : Set (Fin m)) : Finset (Fin m × ZMod f) := Finset.univ.filter (fun v => v.2 ≠ 0 ∨ v.1 ∈ J)

lemma changedVariable_zero (i : Fin m) : differenceSubstitution O m f (i, 0) = X (i, 0) := by unfold differenceSubstitution; exact if_pos rfl

lemma q_eq (q : Ideal (B0 O m f)) (J : Set (Fin m))
    (hJ : q = RingHom.ker (diag O m f) ⊔ (maximalIdeal O).map (C : O →+* B0 O m f) ⊔
      Ideal.span ((fun i => (X (i, 0) : B0 O m f)) '' J)) :
    q = (coordinatePrime (V0 m f J)).map (Psi O m f) := by
  apply le_antisymm
  · rw [hJ]
    refine sup_le (sup_le ?_ ?_) ?_
    · intro x hx
      have h := ker_le_map O m f x hx
      refine Ideal.map_mono (le_trans (Ideal.span_mono (Set.image_mono ?_)) le_sup_right) h
      intro v hv
      have hv' : v.2 ≠ 0 := hv
      simp [V0, hv']
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, ← Psi_C]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr))
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe]
      show X (i, 0) ∈ _
      rw [← changedVariable_zero, ← Psi_X]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨(i, 0), by simp [V0, hi], rfl⟩))
  · rw [Ideal.map_le_iff_le_comap, coordinatePrime]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, Ideal.mem_comap, Psi_C, hJ]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr))
    · rw [Ideal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, Psi_X]
      have hv : v.2 ≠ 0 ∨ v.1 ∈ J := by simpa [V0] using hv
      by_cases h : v.2 = 0
      · have hvJ : v.1 ∈ J := hv.resolve_left (not_not.2 h)
        have : differenceSubstitution O m f v = X (v.1, 0) := by rw [← changedVariable_zero]; congr 1; ext <;> simp [h]
        rw [this, hJ]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨v.1, hvJ, rfl⟩)
      · rw [hJ]
        exact Ideal.mem_sup_left (Ideal.mem_sup_left (diag_changedVariable_eq_zero O m f v h))

lemma reg_of_eq {σ : Type*} [Fintype σ] [DecidableEq σ] (V : Finset σ)
    (P : Ideal (MvPowerSeries σ O)) [P.IsPrime] (h : P = coordinatePrime V) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  subst h
  exact isRegularLocalRing_coordinatePrime V

theorem A_regular (q : Ideal (B0 O m f)) [q.IsPrime] (hs : SpQ O m f q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  obtain ⟨J, hJ⟩ := hs
  have hc : q.comap (Psi O m f) = coordinatePrime (V0 m f J) := by
    rw [q_eq O m f q J hJ]
    exact Ideal.comap_map_of_bijective _ (Psi O m f).bijective
  haveI := reg_of_eq O (V0 m f J) (q.comap (Psi O m f)) hc
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (q.comap (Psi O m f))) (Localization.AtPrime q) (Psi O m f)
    ((Psi O m f).map_primeCompl_comap_eq q))
end SpQsec
end ArtinGaloisProofs.F8A_setup
