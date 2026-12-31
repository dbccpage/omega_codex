import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Descent.ChartPushforward
import Gln.AlgebraicGeometry.Resolution.Descent.ChartPushforwardFrozen
import Gln.AlgebraicGeometry.Resolution.Descent.PruneRel
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartTowers
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace ChartPushforward

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  {S S' : ChartSetup k Y pY}

theorem le_lenTarget (P : ChartPushforward S S') {i : ℕ} (hi : i ≤ S.len) : i ≤ S'.len := by
  rw [← P.len_eq]; exact hi

theorem lt_lenTarget (P : ChartPushforward S S') {i : ℕ} (hi : i < S.len) : i < S'.len := by
  rw [← P.len_eq]; exact hi

private def frozenTotalIsoAux (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] :
    ∀ i : ℕ, i ≤ S'.len → (S.frozenTotal i ≅ S'.frozenTotal i) := fun i =>
  Nat.rec (motive := fun n => n ≤ S'.len → (S.frozenTotal n ≅ S'.frozenTotal n))
    (fun _ => eqToIso (S.frozenTotal_zero.trans S'.frozenTotal_zero.symm))
    (fun n ih hn => coprod.mapIso (ih (Nat.le_of_succ_le hn))
      (P.frozenIso n (lt_of_lt_of_le (Nat.lt_succ_self n) hn))) i

theorem exists_frozenTotalIsoFamily (P : ChartPushforward S S')
    [AlgebraicGeometry.IsReduced Y] :
    ∃ e : ∀ i : ℕ, i ≤ S'.len → (S.frozenTotal i ≅ S'.frozenTotal i),
      (∀ h : (0 : ℕ) ≤ S'.len,
          (e 0 h).hom = eqToHom (S.frozenTotal_zero.trans S'.frozenTotal_zero.symm)) ∧
      (∀ (i : ℕ) (hi : i < S'.len),
          S.frozenTotalInl i ≫ (e (i + 1) hi).hom = (e i hi.le).hom ≫ S'.frozenTotalInl i) ∧
      (∀ (i : ℕ) (hi : i < S'.len),
          S.frozenTotalInr i ≫ (e (i + 1) hi).hom =
            (P.frozenIso i hi).hom ≫ S'.frozenTotalInr i) := by
  refine ⟨frozenTotalIsoAux P, fun _ => rfl, ?_, ?_⟩
  · intro i hi
    show (coprod.inl : S.frozenTotal i ⟶ S.frozenTotal i ⨿ S.frozenScheme i) ≫
        coprod.map (frozenTotalIsoAux P i hi.le).hom (P.frozenIso i hi).hom =
      (frozenTotalIsoAux P i hi.le).hom ≫
        (coprod.inl : S'.frozenTotal i ⟶ S'.frozenTotal i ⨿ S'.frozenScheme i)
    simp
  · intro i hi
    show (coprod.inr : S.frozenScheme i ⟶ S.frozenTotal i ⨿ S.frozenScheme i) ≫
        coprod.map (frozenTotalIsoAux P i hi.le).hom (P.frozenIso i hi).hom =
      (P.frozenIso i hi).hom ≫
        (coprod.inr : S'.frozenScheme i ⟶ S'.frozenTotal i ⨿ S'.frozenScheme i)
    simp

def frozenTotalIso (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.len) : S.frozenTotal i ≅ S'.frozenTotal i :=
  P.exists_frozenTotalIsoFamily.choose i hi

theorem frozenTotalIso_zero (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y]
    (h : (0 : ℕ) ≤ S'.len) :
    (P.frozenTotalIso 0 h).hom =
      eqToHom (S.frozenTotal_zero.trans S'.frozenTotal_zero.symm) :=
  P.exists_frozenTotalIsoFamily.choose_spec.1 h

@[reassoc]
theorem frozenTotalInl_frozenTotalIso_hom (P : ChartPushforward S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.len) :
    S.frozenTotalInl i ≫ (P.frozenTotalIso (i + 1) hi).hom =
      (P.frozenTotalIso i hi.le).hom ≫ S'.frozenTotalInl i :=
  P.exists_frozenTotalIsoFamily.choose_spec.2.1 i hi

@[reassoc]
theorem frozenTotalInr_frozenTotalIso_hom (P : ChartPushforward S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.len) :
    S.frozenTotalInr i ≫ (P.frozenTotalIso (i + 1) hi).hom =
      (P.frozenIso i hi).hom ≫ S'.frozenTotalInr i :=
  P.exists_frozenTotalIsoFamily.choose_spec.2.2 i hi

def totalIso (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.len) : S.totalSpace i ≅ S'.totalSpace i :=
  coprod.mapIso (P.descentDef4 i hi) (P.frozenTotalIso i hi)

theorem totalIso_hom (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.len) :
    (P.totalIso i hi).hom =
      coprod.map (P.descentDef4 i hi).hom (P.frozenTotalIso i hi).hom := rfl

@[reassoc]
theorem inl_totalIso_hom (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.len) :
    (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) ≫ (P.totalIso i hi).hom =
      (P.descentDef4 i hi).hom ≫ (coprod.inl : S'.resolutionDef17 i ⟶ S'.totalSpace i) := by
  rw [P.totalIso_hom i hi]
  simp

@[reassoc]
theorem inr_totalIso_hom (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.len) :
    (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) ≫ (P.totalIso i hi).hom =
      (P.frozenTotalIso i hi).hom ≫ (coprod.inr : S'.frozenTotal i ⟶ S'.totalSpace i) := by
  rw [P.totalIso_hom i hi]
  simp

private theorem comap_hom_inv {A B : Scheme.{u}} (e : A ≅ B) (I : B.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem comap_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).comap e.hom = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]

private theorem comap_map_iso {A B A' B' : Scheme.{u}} (eA : A ≅ A') (eB : B ≅ B')
    (u : A ⟶ B) (u' : A' ⟶ B') (hcomm : u ≫ eB.hom = eA.hom ≫ u')
    (J : A'.IdealSheafData) :
    (J.map u').comap eB.hom = (J.comap eA.hom).map u := by
  have hcomm' : u' ≫ eB.inv = eA.inv ≫ u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hcomm, Category.assoc, eB.hom_inv_id,
      Category.comp_id]
  refine le_antisymm ?_ ?_
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _
      (Scheme.IdealSheafData.le_map_iff_comap_le.mp le_rfl)
  · have key : ((J.comap eA.hom).map u).comap eB.inv ≤ J.map u' := by
      rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm',
        Scheme.IdealSheafData.comap_comp]
      have h2 : (((J.comap eA.hom).map u).comap u).comap eA.inv ≤
          (J.comap eA.hom).comap eA.inv :=
        Scheme.IdealSheafData.comap_mono eA.inv
          (Scheme.IdealSheafData.le_map_iff_comap_le.mp
            (le_rfl : (J.comap eA.hom).map u ≤ (J.comap eA.hom).map u))
      rw [comap_hom_inv eA J] at h2
      exact h2
    have h3 : (((J.comap eA.hom).map u).comap eB.inv).comap eB.hom ≤
        (J.map u').comap eB.hom :=
      Scheme.IdealSheafData.comap_mono eB.hom key
    rwa [comap_inv_hom eB] at h3

theorem comap_totalCenter (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.len) :
    (S'.totalCenter i).comap (P.totalIso i hi.le).hom = S.totalCenter i := by
  have h := comap_map_iso (P.descentDef4 i hi.le) (P.totalIso i hi.le)
      (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)
      (coprod.inl : S'.resolutionDef17 i ⟶ S'.totalSpace i)
      (P.inl_totalIso_hom i hi.le) (S'.resolutionDef9 i)
  rw [P.comap_aliveCenter i hi] at h
  exact h

private theorem totalIso_transition (P : ChartPushforward S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.len) :
    (P.totalIso (i + 1) hi).hom ≫ S'.transition i
      = S.transition i ≫ (P.totalIso i hi.le).hom := by
  refine coprod.hom_ext ?_ ?_
  · rw [P.inl_totalIso_hom_assoc (i + 1) hi, S'.transition_inl i, S.inl_transition_assoc i,
      P.inl_totalIso_hom i hi.le]
    exact P.aliveIso_hom_aliveMap_assoc i hi _
  · refine S.frozenTotal_succ_hom_ext i ?_ ?_
    · rw [P.inr_totalIso_hom_assoc (i + 1) hi, P.frozenTotalInl_frozenTotalIso_hom_assoc i hi,
        S'.frozenTotalInl_inr_transition i, S.frozenTotalInl_inr_transition_assoc i,
        P.inr_totalIso_hom i hi.le]
    · rw [P.inr_totalIso_hom_assoc (i + 1) hi, P.frozenTotalInr_frozenTotalIso_hom_assoc i hi,
        S'.frozenTotalInr_inr_transition i, S.frozenTotalInr_inr_transition_assoc i,
        P.inl_totalIso_hom i hi.le]
      exact P.frozenIso_hom_frozenι_assoc i hi _

theorem rawSeq_equiv (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup) :
    (S.rawSeq h).Equiv (S'.rawSeq h') := by
  refine ⟨P.len_eq, fun i hi => P.totalIso i (P.le_lenTarget hi), ?_, ?_, ?_⟩
  · show (P.totalIso 0 (Nat.zero_le _)).hom ≫ S'.totalIsoZero.hom = S.totalIsoZero.hom
    refine coprod.hom_ext ?_ ?_
    · rw [P.inl_totalIso_hom_assoc 0 (Nat.zero_le _), S'.inl_totalIsoZero_hom,
        S.inl_totalIsoZero_hom]
      exact P.aliveIso_zero_hom_aliveIsoZero
    · have hB : IsInitial (S.frozenTotal 0) := initialIsInitial
      exact hB.hom_ext _ _
  · intro i hi
    rw [chartRawSeq_blowupMap S' h' i, chartRawSeq_blowupMap S h i]
    exact P.totalIso_transition i (P.lt_lenTarget hi)
  · intro i hi
    exact P.comap_totalCenter i (P.lt_lenTarget hi)

theorem prunedSeq_equiv (P : ChartPushforward S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup) :
    (S.prunedSeq h).Equiv (S'.prunedSeq h') :=
  (P.rawSeq_equiv h h').prune

end ChartPushforward

end Hironaka

end
