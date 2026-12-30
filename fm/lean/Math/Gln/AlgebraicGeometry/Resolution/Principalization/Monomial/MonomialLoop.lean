import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialCenter
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialMoveRules
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialOneStep
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def monomialTopTriple (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) : MarkedTriple.{u} :=
  @MarkedTriple.mk T.base T.instField (s.obj s.length)
    (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult (s.boundary s.length)

@[simp]
theorem monomialTopTriple_base (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (monomialTopTriple T s).base = T.base := rfl

@[simp]
theorem monomialTopTriple_scheme (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (monomialTopTriple T s).scheme = s.obj s.length := rfl

@[simp]
theorem monomialTopTriple_structMap (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (monomialTopTriple T s).structMap = s.proj s.length ≫ T.structMap := rfl

@[simp]
theorem monomialTopTriple_ideal (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (monomialTopTriple T s).ideal = s.ideal s.length := rfl

@[simp]
theorem monomialTopTriple_mult (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (monomialTopTriple T s).mult = T.mult := rfl

@[simp]
theorem monomialTopTriple_boundary (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (monomialTopTriple T s).boundary = s.boundary s.length := rfl

noncomputable abbrev monomialApprox (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u}) (n : ℕ) :
    MarkedBlowupData T.structMap T.ideal T.mult T.boundary :=
  MarkedBlowupData.monomialIterate hinv
    (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n

noncomputable abbrev monomialStop (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u}) : ℕ :=
  monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary

theorem minLevel_monomialTopTriple_ne_zero_of_stepOK (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (h : MarkedBlowupData.MonomialDef1 s) :
    minLevel (monomialTopTriple T s).ideal (monomialTopTriple T s).mult
      (monomialTopTriple T s).boundary ≠ 0 := by
  intro h0
  have hc : centerIdeal (s.ideal s.length) T.mult (s.boundary s.length) = ⊤ :=
    centerIdeal_eq_top_of_minLevel_eq_zero (s.ideal s.length) T.mult (s.boundary s.length) h0
  exact h.1 hc

theorem stepOK_of_minLevel_monomialTopTriple_ne_zero (hGeom : MonomialGeomInputs.{u})
    (T : MarkedTriple.{u}) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hs : MonomialStep.IsLocallyMonomialTriple (monomialTopTriple T s))
    (h : minLevel (monomialTopTriple T s).ideal (monomialTopTriple T s).mult
      (monomialTopTriple T s).boundary ≠ 0) :
    MarkedBlowupData.MonomialDef1 s :=
  centerIdeal_stepOK hGeom hs h

private theorem monomialTopTriple_eq_of_length (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (n : ℕ) (hn : s.length = n) :
    monomialTopTriple T s =
      @MarkedTriple.mk T.base T.instField (s.obj n) (s.proj n ≫ T.structMap) (s.ideal n) T.mult
        (s.boundary n) := by
  subst hn
  rfl

private theorem markedTriple_mk_comap_eqToHom {k : Type u} [instk : Field k] {A B : Scheme.{u}}
    (hAB : A = B) (q : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData) :
    @MarkedTriple.mk k instk A (eqToHom hAB ≫ q) (J.comap (eqToHom hAB)) m
        (List.map (fun D => D.comap (eqToHom hAB)) E) =
      @MarkedTriple.mk k instk B q J m E := by
  subst hAB
  refine MarkedTriple.mk_eq_mk _ _ ?_ ?_ ?_ <;> simp

private theorem monomialStep_eq_self_of_not_stepOK {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (h : ¬ MarkedBlowupData.MonomialDef1 s) :
    MarkedBlowupData.monomialStep hinv s = s := by
  unfold MarkedBlowupData.monomialStep
  rw [dif_neg h]

private theorem isLocallyMonomialTriple_monomialTopTriple_monomialStep
    (hGeom : MonomialGeomInputs.{u}) (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hs : MonomialStep.IsLocallyMonomialTriple (monomialTopTriple T s)) :
    MonomialStep.IsLocallyMonomialTriple
      (monomialTopTriple T (MarkedBlowupData.monomialStep hinv s)) := by
  by_cases hstep : MarkedBlowupData.MonomialDef1 s
  · have hlen := MarkedBlowupData.monomialStep_length hinv s hstep
    have hobj := MarkedBlowupData.monomialStep_obj_succ hinv s hstep
    have hideal := MarkedBlowupData.monomialStep_ideal_succ hinv s hstep
    have hbdry := MarkedBlowupData.monomialStep_boundary_succ hinv s hstep
    have hproj := MarkedBlowupData.monomialStep_proj_succ hinv s hstep
    have hmin := minLevel_monomialTopTriple_ne_zero_of_stepOK T s hstep
    have key : monomialTopTriple T (MarkedBlowupData.monomialStep hinv s) =
        monomialStepTriple (monomialTopTriple T s) := by
      rw [monomialTopTriple_eq_of_length T (MarkedBlowupData.monomialStep hinv s) (s.length + 1)
          hlen, hproj, hideal, hbdry]
      simp only [Category.assoc]
      exact markedTriple_mk_comap_eqToHom hobj _ _ _ _
    rw [key]
    exact isLocallyMonomialTriple_monomialStepTriple hGeom hs hmin
  · rw [monomialStep_eq_self_of_not_stepOK hinv s hstep]
    exact hs

theorem isLocallyMonomialTriple_monomialTopTriple_monomialApprox
    (hGeom : MonomialGeomInputs.{u}) (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hT : MonomialStep.IsLocallyMonomialTriple T) (n : ℕ) :
    MonomialStep.IsLocallyMonomialTriple (monomialTopTriple T (monomialApprox hinv T n)) := by
  induction n with
  | zero =>
    have h0 : monomialApprox hinv T 0 =
        emptyMarkedData T.structMap T.ideal T.mult T.boundary :=
      MarkedBlowupData.monomialIterate_zero hinv _
    rw [h0]
    have hT0 : monomialTopTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary) = T := by
      rw [monomialTopTriple_eq_of_length T (emptyMarkedData T.structMap T.ideal T.mult T.boundary) 0
        (emptyMarkedData_length T.structMap T.ideal T.mult T.boundary)]
      exact MarkedTriple.mk_eq_mk T.scheme T.mult (Category.id_comp T.structMap)
        (emptyMarkedData_ideal T.structMap T.ideal T.mult T.boundary 0)
        (emptyMarkedData_boundary T.structMap T.ideal T.mult T.boundary 0)
    rw [hT0]
    exact hT
  | succ n ih =>
    have hstep : monomialApprox hinv T (n + 1) =
        MarkedBlowupData.monomialStep hinv (monomialApprox hinv T n) :=
      MarkedBlowupData.monomialIterate_succ hinv _ n
    rw [hstep]
    exact isLocallyMonomialTriple_monomialTopTriple_monomialStep hGeom hinv T
      (monomialApprox hinv T n) ih

theorem minLevel_monomialTopTriple_monomialApprox_ne_zero (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (n : ℕ) (hn : n < monomialStop hinv T) :
    minLevel (monomialTopTriple T (monomialApprox hinv T n)).ideal
        (monomialTopTriple T (monomialApprox hinv T n)).mult
        (monomialTopTriple T (monomialApprox hinv T n)).boundary ≠ 0 := by
  refine minLevel_monomialTopTriple_ne_zero_of_stepOK T (monomialApprox hinv T n) ?_
  exact stepOK_of_lt_monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary n hn

private theorem monomialTopTriple_monomialStep (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hstep : MarkedBlowupData.MonomialDef1 s) :
    monomialTopTriple T (MarkedBlowupData.monomialStep hinv s) =
      monomialStepTriple (monomialTopTriple T s) := by
  have hlen := MarkedBlowupData.monomialStep_length hinv s hstep
  have hobj := MarkedBlowupData.monomialStep_obj_succ hinv s hstep
  have hideal := MarkedBlowupData.monomialStep_ideal_succ hinv s hstep
  have hbdry := MarkedBlowupData.monomialStep_boundary_succ hinv s hstep
  have hproj := MarkedBlowupData.monomialStep_proj_succ hinv s hstep
  simp only [monomialTopTriple]
  rw [hlen, hideal, hbdry, hproj]
  simp only [Category.assoc]
  exact @markedTriple_mk_comap_eqToHom T.base T.instField _ _ hobj _ _ _ _

private theorem exists_stalls_emptyMarkedData (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hT : MonomialStep.IsLocallyMonomialTriple T) :
    ∃ n : ℕ, MarkedBlowupData.Stalls hinv
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n := by
  by_contra hcon
  have hstepAll : ∀ n : ℕ, MarkedBlowupData.MonomialDef1 (monomialApprox hinv T n) := by
    intro n
    by_contra hn
    exact hcon ⟨n, (MarkedBlowupData.monomial_lemma12 hinv
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n).mpr hn⟩
  have hloc : ∀ n : ℕ, MonomialStep.IsLocallyMonomialTriple
      (monomialTopTriple T (monomialApprox hinv T n)) :=
    fun n => isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv T hT n
  have hmin : ∀ n : ℕ,
      minLevel (monomialTopTriple T (monomialApprox hinv T n)).ideal
        (monomialTopTriple T (monomialApprox hinv T n)).mult
        (monomialTopTriple T (monomialApprox hinv T n)).boundary ≠ 0 :=
    fun n => minLevel_monomialTopTriple_ne_zero_of_stepOK T (monomialApprox hinv T n) (hstepAll n)
  have hmono : ∀ n : ℕ, monomialTopTriple T (monomialApprox hinv T (n + 1)) =
      monomialStepTriple (monomialTopTriple T (monomialApprox hinv T n)) := by
    intro n
    have hit : monomialApprox hinv T (n + 1) =
        MarkedBlowupData.monomialStep hinv (monomialApprox hinv T n) :=
      MarkedBlowupData.monomialIterate_succ hinv
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n
    rw [hit]
    exact monomialTopTriple_monomialStep hinv T (monomialApprox hinv T n) (hstepAll n)
  have hdim : ∀ n : ℕ,
      schemeDim (monomialTopTriple T (monomialApprox hinv T n)).scheme ≤ T.dim := by
    intro n
    induction n with
    | zero =>
      have h0 : monomialApprox hinv T 0 = emptyMarkedData T.structMap T.ideal T.mult T.boundary :=
        MarkedBlowupData.monomialIterate_zero hinv
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary)
      have hsc : (monomialTopTriple T (monomialApprox hinv T 0)).scheme = T.scheme := by
        rw [monomialTopTriple_scheme, h0, emptyMarkedData_obj]
      exact le_of_eq (congrArg schemeDim hsc)
    | succ n ih =>
      rw [hmono n]
      exact le_trans (schemeDim_monomialStepTriple_le hGeom (hloc n) (hmin n)) ih
  have hdec : ∀ n : ℕ,
      monomialInvariant T.dim (monomialTopTriple T (monomialApprox hinv T (n + 1))) <
        monomialInvariant T.dim (monomialTopTriple T (monomialApprox hinv T n)) := by
    intro n
    have h' : minLevel (monomialStepTriple (monomialTopTriple T (monomialApprox hinv T n))).ideal
        (monomialStepTriple (monomialTopTriple T (monomialApprox hinv T n))).mult
        (monomialStepTriple (monomialTopTriple T (monomialApprox hinv T n))).boundary ≠ 0 := by
      rw [← hmono n]
      exact hmin (n + 1)
    rw [hmono n]
    exact monomialInvariant_lt hGeom (hloc n) (hmin n) (hdim n) h'
  have main : ∀ a : Lex (ℕ × Lex (ℕ × ℕ)), Acc (· < ·) a → ∀ n : ℕ,
      monomialInvariant T.dim (monomialTopTriple T (monomialApprox hinv T n)) = a → False := by
    intro a ha
    induction ha with
    | intro x hx ih =>
      intro n hn
      refine ih (monomialInvariant T.dim
        (monomialTopTriple T (monomialApprox hinv T (n + 1)))) ?_ (n + 1) rfl
      rw [← hn]
      exact hdec n
  exact main (monomialInvariant T.dim (monomialTopTriple T (monomialApprox hinv T 0)))
    (wellFounded_lt.apply _) 0 rfl

theorem minLevel_monomialTopTriple_monomialApprox_stop_eq_zero (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hT : MonomialStep.IsLocallyMonomialTriple T) :
    minLevel (monomialTopTriple T (monomialApprox hinv T (monomialStop hinv T))).ideal
        (monomialTopTriple T (monomialApprox hinv T (monomialStop hinv T))).mult
        (monomialTopTriple T (monomialApprox hinv T (monomialStop hinv T))).boundary = 0 := by
  by_contra hne
  have hstall := stalls_monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary
    (exists_stalls_emptyMarkedData hGeom hinv T hT)
  have hnot := (MarkedBlowupData.monomial_lemma12 hinv
    (emptyMarkedData T.structMap T.ideal T.mult T.boundary) (monomialStop hinv T)).mp hstall
  exact hnot (stepOK_of_minLevel_monomialTopTriple_ne_zero hGeom T
    (monomialApprox hinv T (monomialStop hinv T))
    (isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv T hT
      (monomialStop hinv T)) hne)

theorem not_stepOK_monomialApprox_monomialStop (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hT : MonomialStep.IsLocallyMonomialTriple T) :
    ¬ MarkedBlowupData.MonomialDef1 (monomialApprox hinv T (monomialStop hinv T)) := by
  intro h
  have h0 : minLevel (monomialTopTriple T (monomialApprox hinv T (monomialStop hinv T))).ideal
      (monomialTopTriple T (monomialApprox hinv T (monomialStop hinv T))).mult
      (monomialTopTriple T (monomialApprox hinv T (monomialStop hinv T))).boundary = 0 :=
    minLevel_monomialTopTriple_monomialApprox_stop_eq_zero hGeom hinv T hT
  exact minLevel_monomialTopTriple_ne_zero_of_stepOK T
    (monomialApprox hinv T (monomialStop hinv T)) h h0

theorem stalls_monomialApprox_monomialStop (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hT : MonomialStep.IsLocallyMonomialTriple T) :
    MarkedBlowupData.Stalls hinv
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) (monomialStop hinv T) := by
  refine (MarkedBlowupData.monomial_lemma12 hinv
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) (monomialStop hinv T)).mpr ?_
  exact not_stepOK_monomialApprox_monomialStop hGeom hinv T hT

theorem exists_stalls_monomialLoop (hGeom : MonomialGeomInputs.{u}) (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (hT : MonomialStep.IsLocallyMonomialTriple T) :
    ∃ n : ℕ, MarkedBlowupData.Stalls hinv
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n :=
  ⟨monomialStop hinv T, stalls_monomialApprox_monomialStop hGeom hinv T hT⟩

theorem monomialPrincipalization_length (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u}) :
    (monomialPrincipalization hinv T).length = monomialStop hinv T := by
  rw [monomialPrincipalization_apply, MarkedBlowupData.toMarkedSeq_length, monomialSeq_length]

theorem monomialPrincipalization_trivial (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      coSupport T.ideal T.mult = ∅ → (monomialPrincipalization hinv T).length = 0 := by
  intro T hT hcs
  have hmin : minLevel T.ideal T.mult T.boundary = 0 :=
    minLevel_eq_zero_of_coSupport_eq_empty hT.valid hcs
  have hT0 : monomialTopTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary) = T := by
    rw [monomialTopTriple_eq_of_length T (emptyMarkedData T.structMap T.ideal T.mult T.boundary) 0
      (emptyMarkedData_length T.structMap T.ideal T.mult T.boundary)]
    exact MarkedTriple.mk_eq_mk T.scheme T.mult (Category.id_comp T.structMap)
      (emptyMarkedData_ideal T.structMap T.ideal T.mult T.boundary 0)
      (emptyMarkedData_boundary T.structMap T.ideal T.mult T.boundary 0)
  have hns : ¬ MarkedBlowupData.MonomialDef1
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) := by
    intro hstep
    have h := minLevel_monomialTopTriple_ne_zero_of_stepOK T
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hstep
    rw [hT0] at h
    exact h hmin
  have hzero : MarkedBlowupData.monomialStopAt hinv
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) = 0 :=
    MarkedBlowupData.monomialStopAt_eq_zero_of_not_stepOK hinv
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hns
  rw [monomialPrincipalization_length]
  exact (monomialStopIndex_eq_monomialStopAt hinv T.structMap T.ideal T.mult T.boundary).trans hzero

theorem monomialPrincipalization_resolves (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      MarkedBlowupSeq.Resolves (monomialPrincipalization hinv T) := by
  intro T hT
  have hmon : MonomialStep.IsLocallyMonomialTriple
      (monomialTopTriple T (monomialApprox hinv T (monomialStop hinv T))) :=
    isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv T hT (monomialStop hinv T)
  have hzero := minLevel_monomialTopTriple_monomialApprox_stop_eq_zero hGeom hinv T hT
  have hcs := coSupport_eq_empty_of_minLevel_eq_zero hGeom hmon hzero
  refine (MarkedBlowupSeq.resolves_iff _).mpr ?_
  rw [monomialPrincipalization_apply, MarkedBlowupData.toMarkedSeq_finalIdeal]
  exact hcs

private theorem support_comap_eqToHom_nonempty {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (hJ : (J.support : Set ↥B).Nonempty) :
    ((J.comap (eqToHom h)).support : Set ↥A).Nonempty := by
  subst h
  obtain ⟨x, hx⟩ := hJ
  exact ⟨x, Scheme.IdealSheafData.mem_support_comap.mpr (by simpa using hx)⟩

theorem monomialPrincipalization_center_nonempty (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (monomialPrincipalization hinv T).length,
        (((monomialPrincipalization hinv T).center i).support :
          Set ↥((monomialPrincipalization hinv T).obj i)).Nonempty := by
  intro T hT i hi
  rw [monomialPrincipalization_length] at hi
  have hlen : i < monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary := hi
  have hs := isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv T hT i
  have hmin := minLevel_monomialTopTriple_monomialApprox_ne_zero hinv T i hlen
  have hne : ((centerIdeal (monomialTopTriple T (monomialApprox hinv T i)).ideal
      (monomialTopTriple T (monomialApprox hinv T i)).mult
      (monomialTopTriple T (monomialApprox hinv T i)).boundary).support :
      Set ↥(monomialTopTriple T (monomialApprox hinv T i)).scheme).Nonempty := by
    rw [support_centerIdeal hGeom hs hmin]
    exact centerSet_nonempty hGeom hs hmin
  have hsupp : ((MarkedBlowupData.topCenter (monomialApprox hinv T i)).support :
      Set ↥((monomialApprox hinv T i).obj (monomialApprox hinv T i).length)).Nonempty := hne
  rw [monomialPrincipalization_apply, MarkedBlowupData.toMarkedSeq_center,
    monomialSeq_center hinv T.structMap T.ideal T.mult T.boundary i hlen]
  exact support_comap_eqToHom_nonempty
    (monomialSeq_obj hinv T.structMap T.ideal T.mult T.boundary i (Nat.le_of_lt hlen))
    (MarkedBlowupData.topCenter (monomialApprox hinv T i)) hsupp

private theorem support_topCenter_subset_boundaryUnion (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hT : MonomialStep.IsLocallyMonomialTriple T) (i : ℕ) (hi : i < monomialStop hinv T) :
    ((MarkedBlowupData.topCenter (monomialApprox hinv T i)).support :
        Set ↥((monomialApprox hinv T i).obj (monomialApprox hinv T i).length)) ⊆
      ⋃ D ∈ (monomialApprox hinv T i).boundary (monomialApprox hinv T i).length,
        ((D.support : Set ↥((monomialApprox hinv T i).obj (monomialApprox hinv T i).length))) :=
  support_centerIdeal_subset_boundary hGeom
    (isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv T hT i)
    (minLevel_monomialTopTriple_monomialApprox_ne_zero hinv T i hi)

theorem monomialPrincipalization_center_subset_boundaryLocus (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (monomialPrincipalization hinv T).length,
        ↑((monomialPrincipalization hinv T).center i).support ⊆
          MarkedBlowupSeq.boundaryLocus (monomialPrincipalization hinv T) i := by
  intro T hT i hi
  have hiN : i < monomialStop hinv T := by
    rwa [monomialPrincipalization_length] at hi
  have hcent := monomialSeq_center hinv T.structMap T.ideal T.mult T.boundary i hiN
  have hbd := monomialSeq_boundary hinv T.structMap T.ideal T.mult T.boundary i (Nat.le_of_lt hiN)
  rw [monomialPrincipalization_apply]
  intro x hx
  rw [MarkedBlowupData.toMarkedSeq_center, hcent] at hx
  refine (MarkedBlowupSeq.mem_boundaryLocus_iff _ _ _).mpr ?_
  rw [MarkedBlowupData.toMarkedSeq_boundary, hbd]
  obtain ⟨D, hD, hxD⟩ :=
    Set.mem_iUnion₂.mp
      (support_topCenter_subset_boundaryUnion hGeom hinv T hT i hiN
        (Scheme.IdealSheafData.mem_support_comap.mp hx))
  exact ⟨_, List.mem_map.mpr ⟨D, hD, rfl⟩, Scheme.IdealSheafData.mem_support_comap.mpr hxD⟩

private theorem topCenter_eq_centerIdeal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : MarkedBlowupData p I m E) :
    MarkedBlowupData.topCenter d =
      centerIdeal (d.ideal d.length) m (d.boundary d.length) := rfl

private theorem centerIdeal_comap_eqToHom {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (m : ℕ) (E : List Y.IdealSheafData) :
    centerIdeal (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      (centerIdeal J m E).comap (eqToHom h) := by
  subst h
  simp

theorem monomialPrincipalization_center_eq (_hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (monomialPrincipalization hinv T).length,
        (monomialPrincipalization hinv T).center i =
          centerIdeal ((monomialPrincipalization hinv T).ideal i) T.mult
            ((monomialPrincipalization hinv T).boundary i) := by
  intro T _ i hi
  rw [monomialPrincipalization_length hinv T] at hi
  have hi' : i < monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary := hi
  have hle : i ≤ monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary := le_of_lt hi'
  have hobj := monomialSeq_obj hinv T.structMap T.ideal T.mult T.boundary i hle
  rw [monomialPrincipalization_apply, MarkedBlowupData.toMarkedSeq_center,
    MarkedBlowupData.toMarkedSeq_ideal, MarkedBlowupData.toMarkedSeq_boundary,
    monomialSeq_center hinv T.structMap T.ideal T.mult T.boundary i hi',
    monomialSeq_ideal hinv T.structMap T.ideal T.mult T.boundary i hle,
    monomialSeq_boundary hinv T.structMap T.ideal T.mult T.boundary i hle,
    topCenter_eq_centerIdeal]
  exact (centerIdeal_comap_eqToHom hobj _ T.mult _).symm

private theorem minLevel_comap_eqToHom {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (m : ℕ) (E : List B.IdealSheafData) :
    minLevel (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      minLevel J m E := by
  subst h
  simp

theorem monomialPrincipalization_minLevel_ne_zero (_hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (monomialPrincipalization hinv T).length,
        minLevel ((monomialPrincipalization hinv T).ideal i) T.mult
          ((monomialPrincipalization hinv T).boundary i) ≠ 0 := by
  intro T _ i hi
  rw [monomialPrincipalization_length] at hi
  have hlt : i < monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary := hi
  have hle : i ≤ monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary := Nat.le_of_lt hlt
  have hmin : minLevel
      ((MarkedBlowupData.monomialIterate hinv
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) i).ideal
        (MarkedBlowupData.monomialIterate hinv
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) i).length) T.mult
      ((MarkedBlowupData.monomialIterate hinv
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) i).boundary
        (MarkedBlowupData.monomialIterate hinv
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) i).length) ≠ 0 :=
    minLevel_monomialTopTriple_monomialApprox_ne_zero hinv T i hlt
  have hEq := minLevel_comap_eqToHom
      (monomialSeq_obj hinv T.structMap T.ideal T.mult T.boundary i hle)
      ((MarkedBlowupData.monomialIterate hinv
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) i).ideal
        (MarkedBlowupData.monomialIterate hinv
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) i).length) T.mult
      ((MarkedBlowupData.monomialIterate hinv
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) i).boundary
        (MarkedBlowupData.monomialIterate hinv
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) i).length)
  rw [monomialPrincipalization_apply, MarkedBlowupData.toMarkedSeq_ideal,
    MarkedBlowupData.toMarkedSeq_boundary,
    monomialSeq_ideal hinv T.structMap T.ideal T.mult T.boundary i hle,
    monomialSeq_boundary hinv T.structMap T.ideal T.mult T.boundary i hle]
  intro h0
  exact hmin (hEq.symm.trans h0)

private theorem isMonomialNear_comap_eqToHom {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (F : List Y.IdealSheafData) (m : ℕ)
    (hmon : ∀ y ∈ coSupport J m, MonomialStep.IsMonomialNear F J y)
    (x : ↥X) (hx : x ∈ coSupport (J.comap (eqToHom h)) m) :
    MonomialStep.IsMonomialNear (List.map (fun D => D.comap (eqToHom h)) F)
      (J.comap (eqToHom h)) x := by
  subst h
  have hx' : x ∈ coSupport J m := by simpa using hx
  simpa using hmon x hx'

theorem monomialPrincipalization_monomial_near (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i ≤ (monomialPrincipalization hinv T).length,
        ∀ x ∈ coSupport ((monomialPrincipalization hinv T).ideal i) T.mult,
          MonomialStep.IsMonomialNear ((monomialPrincipalization hinv T).boundary i)
            ((monomialPrincipalization hinv T).ideal i) x := by
  intro T hT i hi
  have hiN : i ≤ monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary := by
    rwa [monomialPrincipalization_length] at hi
  have hid := monomialSeq_ideal hinv T.structMap T.ideal T.mult T.boundary i hiN
  have hbd := monomialSeq_boundary hinv T.structMap T.ideal T.mult T.boundary i hiN
  have hmon : ∀ y ∈ coSupport ((monomialApprox hinv T i).ideal
        (monomialApprox hinv T i).length) T.mult,
      MonomialStep.IsMonomialNear
        ((monomialApprox hinv T i).boundary (monomialApprox hinv T i).length)
        ((monomialApprox hinv T i).ideal (monomialApprox hinv T i).length) y :=
    (isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv T hT i).monomialNear
  rw [monomialPrincipalization_apply]
  intro x hx
  rw [MarkedBlowupData.toMarkedSeq_ideal, hid] at hx
  rw [MarkedBlowupData.toMarkedSeq_ideal, MarkedBlowupData.toMarkedSeq_boundary, hid, hbd]
  refine isMonomialNear_comap_eqToHom _ _ _ T.mult ?_ x hx
  exact hmon

theorem monomial_lemma5 (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (monomialPrincipalization hinv T).length,
        PrincCert ((monomialPrincipalization hinv T).obj i)
          (MarkedBlowupSeq.stageMap (monomialPrincipalization hinv T) i)
          ((monomialPrincipalization hinv T).ideal i) T.mult
          (MarkedBlowupSeq.boundaryLocus (monomialPrincipalization hinv T) i)
          ((monomialPrincipalization hinv T).center i) := by
  intro T hT i hi
  exact PrincCert.memory
    (monomialPrincipalization_center_subset_boundaryLocus hGeom hinv T hT i hi)

private theorem key_le_of_key_lt {n n' : ℕ} {a : MonomialStep.Key n} {b : MonomialStep.Key n'}
    (h : MonomialStep.Key.Lt a b) : MonomialStep.Key.Le a b := by
  unfold MonomialStep.Key.Le
  exact Or.inl h

private theorem comap_eqToHom_refl {A : Scheme.{u}} (h : A = A)
    (D : A.IdealSheafData) : D.comap (eqToHom h) = D := by
  rw [eqToHom_refl]
  simp

private theorem map_comap_eqToHom_refl {A : Scheme.{u}} (h : A = A)
    (E : List A.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) E = E := by
  induction E with
  | nil => rfl
  | cons _ _ _ => simp

private theorem key_le_comap_eqToHom {A B A' B' : Scheme.{u}} (h : A = B) (h' : A' = B')
    (m : ℕ) (J : B.IdealSheafData) (E : List B.IdealSheafData)
    (J' : B'.IdealSheafData) (E' : List B'.IdealSheafData)
    (hle : MonomialStep.Key.Le (MonomialStep.key J m E) (MonomialStep.key J' m E')) :
    MonomialStep.Key.Le
      (MonomialStep.key (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E))
      (MonomialStep.key (J'.comap (eqToHom h')) m
        (List.map (fun D => D.comap (eqToHom h')) E')) := by
  subst h
  subst h'
  rw [map_comap_eqToHom_refl rfl E, map_comap_eqToHom_refl rfl E',
    comap_eqToHom_refl rfl J, comap_eqToHom_refl rfl J']
  exact hle

theorem monomialPrincipalization_key_le (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ t : ℕ, t + 1 < (monomialPrincipalization hinv T).length →
        (MonomialStep.key ((monomialPrincipalization hinv T).ideal t) T.mult
            ((monomialPrincipalization hinv T).boundary t)).Le
          (MonomialStep.key ((monomialPrincipalization hinv T).ideal (t + 1)) T.mult
            ((monomialPrincipalization hinv T).boundary (t + 1))) := by
  intro T hT t ht
  rw [monomialPrincipalization_length hinv T] at ht
  have ht1 : t + 1 < monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary := ht
  have ht0 : t < monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary :=
    Nat.lt_of_succ_lt ht1
  have hstep : MarkedBlowupData.MonomialDef1 (monomialApprox hinv T t) :=
    stepOK_of_lt_monomialStopIndex hinv T.structMap T.ideal T.mult T.boundary t ht0
  have hiter : monomialApprox hinv T (t + 1) =
      MarkedBlowupData.monomialStep hinv (monomialApprox hinv T t) :=
    MarkedBlowupData.monomialIterate_succ hinv
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) t
  have hTop : monomialTopTriple T (monomialApprox hinv T (t + 1)) =
      monomialStepTriple (monomialTopTriple T (monomialApprox hinv T t)) := by
    rw [hiter]
    exact monomialTopTriple_monomialStep hinv T (monomialApprox hinv T t) hstep
  have hloc := isLocallyMonomialTriple_monomialTopTriple_monomialApprox hGeom hinv T hT t
  have hmin := minLevel_monomialTopTriple_monomialApprox_ne_zero hinv T t ht0
  have hmin1 := minLevel_monomialTopTriple_monomialApprox_ne_zero hinv T (t + 1) ht1
  have hdich := minLevel_monomialStepTriple_eq_zero_or_key_lt hGeom hloc hmin
  rw [← hTop] at hdich
  have hlt : MonomialStep.Key.Lt
      (MonomialStep.key (monomialTopTriple T (monomialApprox hinv T t)).ideal T.mult
        (monomialTopTriple T (monomialApprox hinv T t)).boundary)
      (MonomialStep.key (monomialTopTriple T (monomialApprox hinv T (t + 1))).ideal T.mult
        (monomialTopTriple T (monomialApprox hinv T (t + 1))).boundary) := by
    rcases hdich with h | h
    · exact absurd h hmin1
    · exact h
  have hle := key_le_of_key_lt hlt
  rw [monomialPrincipalization_apply,
    MarkedBlowupData.toMarkedSeq_ideal, MarkedBlowupData.toMarkedSeq_ideal,
    MarkedBlowupData.toMarkedSeq_boundary, MarkedBlowupData.toMarkedSeq_boundary,
    monomialSeq_ideal hinv T.structMap T.ideal T.mult T.boundary t (Nat.le_of_lt ht0),
    monomialSeq_ideal hinv T.structMap T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt ht1),
    monomialSeq_boundary hinv T.structMap T.ideal T.mult T.boundary t (Nat.le_of_lt ht0),
    monomialSeq_boundary hinv T.structMap T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt ht1)]
  exact key_le_comap_eqToHom _ _ T.mult _ _ _ _ hle

structure MonomialLoopSpec (F : Principalization.{u}) : Prop where
  center_subset_boundaryLocus :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (F T).length,
        ↑((F T).center i).support ⊆ MarkedBlowupSeq.boundaryLocus (F T) i
  cert :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (F T).length,
        PrincCert ((F T).obj i) (MarkedBlowupSeq.stageMap (F T) i) ((F T).ideal i) T.mult
          (MarkedBlowupSeq.boundaryLocus (F T) i) ((F T).center i)
  center_eq :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (F T).length,
        (F T).center i = centerIdeal ((F T).ideal i) T.mult ((F T).boundary i)
  minLevel_ne_zero :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (F T).length, minLevel ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  key_le :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ t : ℕ, t + 1 < (F T).length →
        (MonomialStep.key ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (MonomialStep.key ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  monomial_near :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i ≤ (F T).length,
        ∀ x ∈ coSupport ((F T).ideal i) T.mult,
          MonomialStep.IsMonomialNear ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i < (F T).length, (((F T).center i).support : Set ↥((F T).obj i)).Nonempty
  resolves :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      MarkedBlowupSeq.Resolves (F T)
  trivial_of_coSupport_empty :
    ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      coSupport T.ideal T.mult = ∅ → (F T).length = 0

theorem monomialLoopSpec_monomialPrincipalization (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u}) : MonomialLoopSpec (monomialPrincipalization hinv) :=
  { center_subset_boundaryLocus :=
      monomialPrincipalization_center_subset_boundaryLocus hGeom hinv
    cert := monomial_lemma5 hGeom hinv
    center_eq := monomialPrincipalization_center_eq hGeom hinv
    minLevel_ne_zero := monomialPrincipalization_minLevel_ne_zero hGeom hinv
    key_le := monomialPrincipalization_key_le hGeom hinv
    monomial_near := monomialPrincipalization_monomial_near hGeom hinv
    center_nonempty := monomialPrincipalization_center_nonempty hGeom hinv
    resolves := monomialPrincipalization_resolves hGeom hinv
    trivial_of_coSupport_empty := monomialPrincipalization_trivial hinv }

end Hironaka

end
