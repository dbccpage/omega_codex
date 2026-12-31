import Mathlib

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De

noncomputable section

open MvPowerSeries

section Ring

variable (R : Type*) [CommRing R]

def mulGroupLawSeries : MvPowerSeries (Option (Fin 1)) R :=
  X (some 0) + X none + X (some 0) * X none

theorem hasSubst_mulGroupLawSeries : HasSubst (fun _ : Fin 1 => mulGroupLawSeries R) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp [mulGroupLawSeries]

def unitEmbFinOne : Unit ↪ Fin 1 := ⟨fun _ => 0, fun _ _ _ => rfl⟩

section Ren

variable (A : Type*) [CommRing A]

def renameUnitToFinOne : MvPowerSeries Unit A →+* MvPowerSeries (Fin 1) A where
  toFun := rename (R := A) (⇑unitEmbFinOne)
  map_one' := (rename (R := A) (⇑unitEmbFinOne)).map_one
  map_mul' := (rename (R := A) (⇑unitEmbFinOne)).map_mul
  map_zero' := (rename (R := A) (⇑unitEmbFinOne)).map_zero
  map_add' := (rename (R := A) (⇑unitEmbFinOne)).map_add

theorem coeff_renameUnitToFinOne (p : MvPowerSeries Unit A) (n : ℕ) :
    coeff (Finsupp.single 0 n) (renameUnitToFinOne A p) = coeff (Finsupp.single () n) p := by
  have hJ : (Finsupp.single (0 : Fin 1) n) =
      Finsupp.embDomain unitEmbFinOne (Finsupp.single () n) := by
    rw [Finsupp.embDomain_single]
    rfl
  rw [hJ]
  exact coeff_embDomain_rename unitEmbFinOne p _

theorem renameUnitToFinOne_C (a : A) : renameUnitToFinOne A (C a) = C a :=
  rename_C _ a

end Ren

def mulTaylorMap :
    MvPowerSeries (Fin 1) R →+* MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R) :=
  (renameUnitToFinOne (MvPowerSeries (Fin 1) R)).comp
    ((optionEquivLeft (Fin 1) R).toRingEquiv.toRingHom.comp
      (substAlgHom (hasSubst_mulGroupLawSeries R)).toRingHom)

theorem mulTaylorMap_apply (f : MvPowerSeries (Fin 1) R) :
    mulTaylorMap R f = renameUnitToFinOne (MvPowerSeries (Fin 1) R)
      (optionEquivLeft (Fin 1) R (subst (fun _ => mulGroupLawSeries R) f)) := by
  simp [mulTaylorMap, coe_substAlgHom]

theorem finOne_eq_single_apply_zero (I : Fin 1 →₀ ℕ) : I = Finsupp.single 0 (I 0) := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  simp

theorem coeff_coeff (f : MvPowerSeries (Fin 1) R) (n : ℕ) (K : Fin 1 →₀ ℕ) :
    coeff K (coeff (Finsupp.single 0 n) (mulTaylorMap R f)) =
      coeff (K.optionElim n) (subst (fun _ => mulGroupLawSeries R) f) := by
  rw [mulTaylorMap_apply, coeff_renameUnitToFinOne, ← coeff_coeff_optionEquivLeft]
  rfl

def keepOneVarSubst (j : Option (Fin 1)) : Option (Fin 1) → MvPowerSeries (Fin 1) R :=
  fun i => if i = j then X 0 else 0

theorem hasSubst_ev (j : Option (Fin 1)) : HasSubst (keepOneVarSubst R j) :=
  hasSubst_of_constantCoeff_zero fun i => by
    unfold keepOneVarSubst
    split_ifs <;> simp

theorem coeff_subst_ev (j : Option (Fin 1)) (F : MvPowerSeries (Option (Fin 1)) R)
    (n : ℕ) :
    coeff (Finsupp.single 0 n) (subst (keepOneVarSubst R j) F) = coeff (Finsupp.single j n) F := by
  classical
  rw [coeff_subst (hasSubst_ev R j), finsum_eq_single _ (Finsupp.single j n)]
  · rw [Finsupp.prod_single_index (by simp)]
    simp [keepOneVarSubst, coeff_X_pow]
  · intro d hd
    by_cases h : ∃ s, s ≠ j ∧ d s ≠ 0
    · obtain ⟨s, hs, hds⟩ := h
      rw [Finsupp.prod, Finset.prod_eq_zero (i := s) (Finsupp.mem_support_iff.mpr hds)
        (by simp [keepOneVarSubst, hs, zero_pow hds]), map_zero, smul_zero]
    · push Not at h
      obtain ⟨m, rfl⟩ : ∃ m, d = Finsupp.single j m := by
        refine ⟨d j, ?_⟩
        ext s
        by_cases hs : s = j
        · subst hs
          simp
        · simp [Ne.symm hs, h s hs]
      rw [Finsupp.prod_single_index (by simp)]
      have hmn : m ≠ n := fun e => hd (by rw [e])
      simp [keepOneVarSubst, coeff_X_pow, hmn.symm]

theorem subst_ev_some :
    subst (keepOneVarSubst R (some 0)) (mulGroupLawSeries R) = X 0 := by
  have h := hasSubst_ev R (some 0)
  simp [mulGroupLawSeries, subst_add h, subst_mul h, subst_X h, keepOneVarSubst]

theorem subst_ev_none :
    subst (keepOneVarSubst R none) (mulGroupLawSeries R) = X 0 := by
  have h := hasSubst_ev R none
  simp [mulGroupLawSeries, subst_add h, subst_mul h, subst_X h, keepOneVarSubst]

theorem subst_ev_taylor (j : Option (Fin 1))
    (hj : subst (keepOneVarSubst R j) (mulGroupLawSeries R) = X 0) (f : MvPowerSeries (Fin 1) R) :
    subst (keepOneVarSubst R j) (subst (fun _ => mulGroupLawSeries R) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_mulGroupLawSeries R) (hasSubst_ev R j)]
  have e : (fun _ : Fin 1 => subst (keepOneVarSubst R j) (mulGroupLawSeries R)) =
      (X : Fin 1 → MvPowerSeries (Fin 1) R) := by
    funext s
    rw [hj, Subsingleton.elim s 0]
  rw [e, subst_self]
  rfl

theorem optionElim_single_eq_single_some (k : ℕ) :
    (Finsupp.single (0 : Fin 1) k).optionElim 0 = Finsupp.single (some 0) k := by
  ext i
  rcases i with _ | i
  · simp
  · rw [Subsingleton.elim i 0]
    simp

theorem constantCoeff_mulTaylorMap (f : MvPowerSeries (Fin 1) R) : constantCoeff (mulTaylorMap R f) = f := by
  ext K
  obtain ⟨k, rfl⟩ : ∃ k, K = Finsupp.single 0 k := ⟨K 0, finOne_eq_single_apply_zero K⟩
  rw [← coeff_zero_eq_constantCoeff_apply]
  have h0 : (0 : Fin 1 →₀ ℕ) = Finsupp.single 0 0 := by simp
  rw [h0, coeff_coeff, optionElim_single_eq_single_some, ← coeff_subst_ev R (some 0),
    subst_ev_taylor R _ (subst_ev_some R)]

theorem constantCoeff_coeff_mulTaylorMap (f : MvPowerSeries (Fin 1) R) (I : Fin 1 →₀ ℕ) :
    constantCoeff (coeff I (mulTaylorMap R f)) = coeff I f := by
  obtain ⟨n, rfl⟩ : ∃ n, I = Finsupp.single 0 n := ⟨I 0, finOne_eq_single_apply_zero I⟩
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff, Finsupp.optionElim_zero,
    ← coeff_subst_ev R none, subst_ev_taylor R _ (subst_ev_none R)]

theorem mulTaylorMap_C (c : R) : mulTaylorMap R (C c) = C (C c) := by
  have h1 := (substAlgHom (hasSubst_mulGroupLawSeries R)).commutes c
  rw [coe_substAlgHom, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at h1
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [mulTaylorMap_apply, h1, optionEquivLeft_C]
  exact renameUnitToFinOne_C _ _

end Ring

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De
