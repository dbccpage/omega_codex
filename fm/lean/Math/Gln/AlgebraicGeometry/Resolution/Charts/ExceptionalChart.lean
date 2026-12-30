import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupChart
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupChartRules
import Gln.AlgebraicGeometry.Resolution.Charts.ChartSubst
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartRing
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}

theorem coord_mem_ideal (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (i : Fin m) (hi : i ∈ S) :
    c.coord i ∈ Z.ideal ⟨U, hU⟩ := by
  rw [EtaleChart.ideal_eq_span_coord c hU Z S hZ]
  exact Ideal.subset_span (Set.mem_image_of_mem c.coord (Finset.mem_coe.mpr hi))

theorem coord_class_eq_zero (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (i : Fin m) (hi : i ∈ S) :
    (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.coord i) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact coord_mem_ideal hU Z hZ i hi

theorem isAffineOpen_domain_of_isPullback (hU : IsAffineOpen U) (B : BlowupChart π c S s)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map) :
    IsAffineOpen B.domain := by
  have hUaff : IsAffine U.toScheme := hU
  have hA : IsAffine (affineSpaceOver k m) := inferInstance
  have hP : IsAffine (Limits.pullback (substMap k m S s) c.map) := inferInstance
  exact IsAffine.of_isIso hB.isoPullback.hom

private theorem excBase_aux (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) :
    ∀ a ∈ Z.ideal ⟨U, hU⟩,
      ((Ideal.Quotient.mk (Ideal.span {B.chart.coord s})).comp
          (π.appLE U B.domain B.domain_le).hom) a = 0 := by
  have key : Ideal.span (c.coord '' (S : Set (Fin m))) ≤
      Ideal.comap (π.appLE U B.domain B.domain_le).hom
        (Ideal.span {B.chart.coord s}) := by
    rw [Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    have hmem : (π.appLE U B.domain B.domain_le).hom (c.coord i) ∈
        Ideal.span {B.chart.coord s} := by
      by_cases his : i = s
      · subst his
        rw [BlowupChart.appLE_coord_self B]
        exact Ideal.mem_span_singleton_self _
      · rw [BlowupChart.appLE_coord_of_mem B i (Finset.mem_coe.mp hi) his]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact hmem
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rw [EtaleChart.ideal_eq_span_coord c hU Z S hZ] at ha
  exact Ideal.mem_comap.mp (key ha)

def excBase (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (_hs : s ∈ S) :
    (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+* (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart.coord s}) :=
  Ideal.Quotient.lift (Z.ideal ⟨U, hU⟩)
    ((Ideal.Quotient.mk (Ideal.span {B.chart.coord s})).comp
      (π.appLE U B.domain B.domain_le).hom)
    (excBase_aux hU Z hZ B)

theorem excBase_mk (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (a : Γ(X, U)) :
    excBase hU Z hZ B hs ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) =
      (Ideal.Quotient.mk (Ideal.span {B.chart.coord s}))
        ((π.appLE U B.domain B.domain_le).hom a) :=
  rfl

def excToQuot (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S) :
    MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
      (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart.coord s}) :=
  MvPolynomial.eval₂Hom (excBase hU Z hZ B hs)
    (fun t => (Ideal.Quotient.mk (Ideal.span {B.chart.coord s})) (B.chart.coord t.1))

theorem excToQuot_C (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (r : Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :
    excToQuot hU Z hZ B hs (MvPolynomial.C r) = excBase hU Z hZ B hs r :=
  MvPolynomial.eval₂Hom_C _ _ r

theorem excToQuot_X (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (t : ↥(S.erase s)) :
    excToQuot hU Z hZ B hs (MvPolynomial.X t) =
      (Ideal.Quotient.mk (Ideal.span {B.chart.coord s})) (B.chart.coord t.1) :=
  MvPolynomial.eval₂Hom_X' _ _ t

private def excVar (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleChart p U m) (SS : Finset (Fin m)) (ss : Fin m) (j : Fin m) :
    MvPolynomial ↥(SS.erase ss) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  if h : j ∈ SS.erase ss then MvPolynomial.X ⟨j, h⟩
  else MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.coord j))

private theorem excVar_of_mem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleChart p U m) (SS : Finset (Fin m)) (ss : Fin m) (j : Fin m)
    (h : j ∈ SS.erase ss) :
    excVar hU Z cc SS ss j = MvPolynomial.X ⟨j, h⟩ :=
  dif_pos h

private theorem excVar_of_not_mem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleChart p U m) (SS : Finset (Fin m)) (ss : Fin m) (j : Fin m)
    (h : j ∉ SS.erase ss) :
    excVar hU Z cc SS ss j =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.coord j)) :=
  dif_neg h

private def excEval (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleChart p U m) (SS : Finset (Fin m)) (ss : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+*
      MvPolynomial ↥(SS.erase ss) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
        MvPolynomial ↥(SS.erase ss) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)).comp
      (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)))
    (fun i => excVar hU Z cc SS ss i.down)

private theorem excEval_C (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleChart p U m) (SS : Finset (Fin m)) (ss : Fin m) (a : Γ(X, U)) :
    excEval hU Z cc SS ss (MvPolynomial.C a) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem excEval_X (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : EtaleChart p U m) (SS : Finset (Fin m)) (ss : Fin m) (j : Fin m) :
    excEval hU Z cc SS ss (MvPolynomial.X (ULift.up j)) = excVar hU Z cc SS ss j :=
  MvPolynomial.eval₂Hom_X' _ _ (ULift.up j)

private theorem excEval_presRel (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (i : Fin m) :
    excEval hU Z c S s (B.presRel i) = 0 := by
  have hpr : B.presRel i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i) * MvPolynomial.X (ULift.up s)
        else MvPolynomial.X (ULift.up i)) - MvPolynomial.C (c.coord i) := rfl
  have hsnot : s ∉ S.erase s := fun hc => (Finset.mem_erase.mp hc).1 rfl
  rw [hpr]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, excEval_X, excEval_X, excEval_C,
      excVar_of_not_mem hU Z c S s s hsnot,
      coord_class_eq_zero hU Z hZ s hs, coord_class_eq_zero hU Z hZ i h.1, map_zero,
      mul_zero, sub_zero]
  · have hnot : i ∉ S.erase s := fun hc =>
      h ⟨(Finset.mem_erase.mp hc).2, (Finset.mem_erase.mp hc).1⟩
    rw [if_neg h, map_sub, excEval_X, excEval_C,
      excVar_of_not_mem hU Z c S s i hnot, sub_self]

private theorem excEval_eq_zero_of_mem_span (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S) :
    ∀ a ∈ Ideal.span (Set.range B.presRel), excEval hU Z c S s a = 0 := by
  have hsub : Ideal.span (Set.range B.presRel) ≤ RingHom.ker (excEval hU Z c S s) := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    exact excEval_presRel hU Z hZ B hs i
  intro a ha
  exact RingHom.mem_ker.mp (hsub ha)

private def excLift (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map) :
    Γ(X₁, B.domain) →+* MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (Ideal.Quotient.lift (Ideal.span (Set.range B.presRel)) (excEval hU Z c S s)
      (excEval_eq_zero_of_mem_span hU Z hZ B hs)).comp
    (RingEquiv.ofBijective B.presQuotHom (B.bijective_presQuotHom hU hB)).symm.toRingHom

private theorem excLift_presHom (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map)
    (f : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    excLift hU Z hZ B hs hB (B.presHom f) = excEval hU Z c S s f := by
  have h1 : (RingEquiv.ofBijective B.presQuotHom (B.bijective_presQuotHom hU hB)).symm
      (B.presHom f) = (Ideal.Quotient.mk (Ideal.span (Set.range B.presRel))) f := by
    apply (RingEquiv.ofBijective B.presQuotHom (B.bijective_presQuotHom hU hB)).injective
    rw [RingEquiv.apply_symm_apply]
    exact (BlowupChart.presQuotHom_mk B f).symm
  have h2 : excLift hU Z hZ B hs hB (B.presHom f)
      = (Ideal.Quotient.lift (Ideal.span (Set.range B.presRel)) (excEval hU Z c S s)
          (excEval_eq_zero_of_mem_span hU Z hZ B hs))
          ((RingEquiv.ofBijective B.presQuotHom (B.bijective_presQuotHom hU hB)).symm
            (B.presHom f)) := rfl
  simp only [h2, h1, Ideal.Quotient.lift_mk]

private theorem excLift_coord (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map)
    (i : Fin m) :
    excLift hU Z hZ B hs hB (B.chart.coord i) = excVar hU Z c S s i := by
  rw [← BlowupChart.presHom_X B i, excLift_presHom, excEval_X]

private theorem excLift_coord_self (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map) :
    excLift hU Z hZ B hs hB (B.chart.coord s) = 0 := by
  rw [excLift_coord hU Z hZ B hs hB s,
    excVar_of_not_mem hU Z c S s s (fun hc => (Finset.mem_erase.mp hc).1 rfl),
    coord_class_eq_zero hU Z hZ s hs, map_zero]

private def excQuotLift (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart.coord s}) →+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  Ideal.Quotient.lift (Ideal.span {B.chart.coord s}) (excLift hU Z hZ B hs hB)
    (by
      intro a ha
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, excLift_coord_self hU Z hZ B hs hB, mul_zero])

private theorem excQuotLift_mk (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map)
    (a : Γ(X₁, B.domain)) :
    excQuotLift hU Z hZ B hs hB ((Ideal.Quotient.mk (Ideal.span {B.chart.coord s})) a)
      = excLift hU Z hZ B hs hB a :=
  rfl

theorem bijective_excToQuot (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map) :
    Function.Bijective (excToQuot hU Z hZ B hs) := by
  have hcomp : (excToQuot hU Z hZ B hs).comp (excEval hU Z c S s)
      = (Ideal.Quotient.mk (Ideal.span {B.chart.coord s})).comp B.presHom := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro a
      simp only [RingHom.comp_apply]
      rw [excEval_C, BlowupChart.presHom_C B a, excToQuot_C, excBase_mk]
    · rintro ⟨i⟩
      simp only [RingHom.comp_apply]
      rw [excEval_X, BlowupChart.presHom_X B i]
      by_cases h : i ∈ S.erase s
      · rw [excVar_of_mem hU Z c S s i h, excToQuot_X]
      · have hEq : (π.appLE U B.domain B.domain_le).hom (c.coord i) = B.chart.coord i := by
          by_cases his : i = s
          · subst his
            exact BlowupChart.appLE_coord_self B
          · exact BlowupChart.appLE_coord_of_not_mem B i
              (fun hi => h (Finset.mem_erase.mpr ⟨his, hi⟩))
        rw [excVar_of_not_mem hU Z c S s i h, excToQuot_C, excBase_mk, hEq]
  constructor
  · have hleft : (excQuotLift hU Z hZ B hs hB).comp (excToQuot hU Z hZ B hs)
        = RingHom.id (MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [excToQuot_C, excBase_mk, excQuotLift_mk, ← BlowupChart.presHom_C B a,
          excLift_presHom, excEval_C]
      · intro t
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [excToQuot_X, excQuotLift_mk, excLift_coord]
        exact excVar_of_mem hU Z c S s t.1 t.2
    intro x y hxy
    have hx : excQuotLift hU Z hZ B hs hB ((excToQuot hU Z hZ B hs) x) = x :=
      DFunLike.congr_fun hleft x
    have hy : excQuotLift hU Z hZ B hs hB ((excToQuot hU Z hZ B hs) y) = y :=
      DFunLike.congr_fun hleft y
    rw [← hx, ← hy, hxy]
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := B.surjective_presHom hU hB b
    exact ⟨excEval hU Z c S s f, DFunLike.congr_fun hcomp f⟩

def excRingEquiv (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart.coord s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (RingEquiv.ofBijective (excToQuot hU Z hZ B hs) (bijective_excToQuot hU Z hZ B hs hB)).symm

theorem excRingEquiv_symm_apply (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map)
    (f : MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) :
    (excRingEquiv hU Z hZ B hs hB).symm f = excToQuot hU Z hZ B hs f :=
  rfl

theorem excRingEquiv_mk_appLE (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map)
    (a : Γ(X, U)) :
    excRingEquiv hU Z hZ B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.chart.coord s}))
          ((π.appLE U B.domain B.domain_le).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) := by
  apply (excRingEquiv hU Z hZ B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, excRingEquiv_symm_apply, excToQuot_C, excBase_mk]

theorem excRingEquiv_mk_coord (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    excRingEquiv hU Z hZ B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.chart.coord s})) (B.chart.coord i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ := by
  apply (excRingEquiv hU Z hZ B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, excRingEquiv_symm_apply]
  exact (excToQuot_X hU Z hZ B hs ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩).symm

theorem excRingEquiv_mk_coord_self (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map) :
    excRingEquiv hU Z hZ B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.chart.coord s})) (B.chart.coord s)) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {B.chart.coord s})) (B.chart.coord s) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h, map_zero]

theorem excRingEquiv_mk_coord_of_not_mem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (B : BlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart.map (π.resLE U B.domain B.domain_le) (substMap k m S s) c.map)
    (i : Fin m) (hi : i ∉ S) :
    excRingEquiv hU Z hZ B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.chart.coord s})) (B.chart.coord i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.coord i)) := by
  have h : B.chart.coord i = (π.appLE U B.domain B.domain_le).hom (c.coord i) :=
    (BlowupChart.appLE_coord_of_not_mem B i hi).symm
  rw [h]
  exact excRingEquiv_mk_appLE hU Z hZ B hs hB (c.coord i)

theorem isAffineOpen_stdBlowupChart_domain (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : IsBlowup π Z) (hZ : restrictIdeal Z U = c.coordIdeal S) (hs : s ∈ S) :
    IsAffineOpen (stdBlowupChart π c S hπ hZ s hs).domain :=
  isAffineOpen_domain_of_isPullback hU (stdBlowupChart π c S hπ hZ s hs)
    (isPullback_stdBlowupChart π c S hπ hZ s hs)

def stdExcRingEquiv (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : IsBlowup π Z) (hZ : restrictIdeal Z U = c.coordIdeal S) (hs : s ∈ S) :
    (Γ(X₁, (stdBlowupChart π c S hπ hZ s hs).domain) ⧸
        Ideal.span {(stdBlowupChart π c S hπ hZ s hs).chart.coord s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  excRingEquiv hU Z hZ (stdBlowupChart π c S hπ hZ s hs) hs
    (isPullback_stdBlowupChart π c S hπ hZ s hs)

theorem stdExcRingEquiv_mk_appLE (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : IsBlowup π Z) (hZ : restrictIdeal Z U = c.coordIdeal S) (hs : s ∈ S)
    (a : Γ(X, U)) :
    stdExcRingEquiv hU hπ hZ hs
        ((Ideal.Quotient.mk
            (Ideal.span {(stdBlowupChart π c S hπ hZ s hs).chart.coord s}))
          ((π.appLE U (stdBlowupChart π c S hπ hZ s hs).domain
            (stdBlowupChart π c S hπ hZ s hs).domain_le).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  excRingEquiv_mk_appLE hU Z hZ (stdBlowupChart π c S hπ hZ s hs) hs
    (isPullback_stdBlowupChart π c S hπ hZ s hs) a

theorem stdExcRingEquiv_mk_coord (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : IsBlowup π Z) (hZ : restrictIdeal Z U = c.coordIdeal S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    stdExcRingEquiv hU hπ hZ hs
        ((Ideal.Quotient.mk
            (Ideal.span {(stdBlowupChart π c S hπ hZ s hs).chart.coord s}))
          ((stdBlowupChart π c S hπ hZ s hs).chart.coord i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ :=
  excRingEquiv_mk_coord hU Z hZ (stdBlowupChart π c S hπ hZ s hs) hs
    (isPullback_stdBlowupChart π c S hπ hZ s hs) i hi his

theorem stdExcRingEquiv_mk_coord_self (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : IsBlowup π Z) (hZ : restrictIdeal Z U = c.coordIdeal S) (hs : s ∈ S) :
    stdExcRingEquiv hU hπ hZ hs
        ((Ideal.Quotient.mk
            (Ideal.span {(stdBlowupChart π c S hπ hZ s hs).chart.coord s}))
          ((stdBlowupChart π c S hπ hZ s hs).chart.coord s)) = 0 :=
  excRingEquiv_mk_coord_self hU Z hZ (stdBlowupChart π c S hπ hZ s hs) hs
    (isPullback_stdBlowupChart π c S hπ hZ s hs)

theorem stdExcRingEquiv_mk_coord_of_not_mem (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : IsBlowup π Z) (hZ : restrictIdeal Z U = c.coordIdeal S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∉ S) :
    stdExcRingEquiv hU hπ hZ hs
        ((Ideal.Quotient.mk
            (Ideal.span {(stdBlowupChart π c S hπ hZ s hs).chart.coord s}))
          ((stdBlowupChart π c S hπ hZ s hs).chart.coord i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.coord i)) :=
  excRingEquiv_mk_coord_of_not_mem hU Z hZ (stdBlowupChart π c S hπ hZ s hs) hs
    (isPullback_stdBlowupChart π c S hπ hZ s hs) i hi

theorem exceptionalIdeal_ideal_stdBlowupChart_domain (hU : IsAffineOpen U)
    {Z : X.IdealSheafData} (hπ : IsBlowup π Z)
    (hZ : restrictIdeal Z U = c.coordIdeal S) (hs : s ∈ S) :
    (exceptionalIdeal π Z).ideal
        ⟨(stdBlowupChart π c S hπ hZ s hs).domain,
          isAffineOpen_stdBlowupChart_domain hU hπ hZ hs⟩ =
      Ideal.span {(stdBlowupChart π c S hπ hZ s hs).chart.coord s} := by
  rw [EtaleChart.ideal_eq_span_coord (stdBlowupChart π c S hπ hZ s hs).chart
      (isAffineOpen_stdBlowupChart_domain hU hπ hZ hs) (exceptionalIdeal π Z) {s}
      (BlowupChart.restrictIdeal_exceptionalIdeal (stdBlowupChart π c S hπ hZ s hs) Z hs hZ),
    Finset.coe_singleton, Set.image_singleton]

end Hironaka

end
