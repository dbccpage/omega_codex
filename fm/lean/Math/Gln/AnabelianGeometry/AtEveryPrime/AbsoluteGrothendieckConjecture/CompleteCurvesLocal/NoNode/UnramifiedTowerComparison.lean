import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.UnramifiedTowerComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.RegularForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Forms

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProductAtEveryPrime Pre0AtEveryPrime PreAtEveryPrime SurfaceWeightOneHomsAtEveryPrime GaloisTheoryStatementAtEveryPrime closedSurfaceTowers_Gal_atEveryPrime closedSurfaceTowers_Om_atEveryPrime)
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (hg : GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : FinitelyRamifiedPretowerAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV

theorem form_unique_of_mem_weightOneHoms_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) {g g' : T.KK} (h : T.IsDifferentialFormOf V w g) (h' : T.IsDifferentialFormOf V w g') :
    g = g' := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.unique h h'

theorem exists_form_of_mem_weightOneHoms_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) : ∃ g, T.IsDifferentialFormOf V w g := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.exists

theorem isForm_add_mul_of_isForm_atEveryPrime {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) (hw' : w' ∈ SurfaceWeightOneHomsAtEveryPrime A V) {g g' : T.KK} (h : T.IsDifferentialFormOf V w g)
    (h' : T.IsDifferentialFormOf V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SurfaceWeightOneHomsAtEveryPrime A V ∧
      T.IsDifferentialFormOf V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem isForm_finset_sum_of_isForm_atEveryPrime {n : ℕ} {w : Fin n → X.F → ℂ_[p]} {g : Fin n → T.KK} {w0 : X.F → ℂ_[p]} (h0 : w0 ∈ SurfaceWeightOneHomsAtEveryPrime A V)
    (hw : ∀ j, w j ∈ SurfaceWeightOneHomsAtEveryPrime A V) (h : ∀ j, T.IsDifferentialFormOf V (w j) (g j)) (a : Fin n → Qb p) (S : Finset (Fin n)) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ SurfaceWeightOneHomsAtEveryPrime A V ∧
      T.IsDifferentialFormOf V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨g0, hg0⟩ := exists_form_of_mem_weightOneHoms_atEveryPrime hg ho T hV h0
    simpa using isForm_add_mul_of_isForm_atEveryPrime hg ho T hV h0 h0 hg0 hg0 (-1)
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := isForm_add_mul_of_isForm_atEveryPrime hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨mem_WK_congr₂_atEveryPrime h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      om_congr₃_atEveryPrime _ h2 fun v _ => add_comm _ _⟩

theorem form_eq_sum_spanning_family_atEveryPrime {n : ℕ} {w : Fin n → X.F → ℂ_[p]} {g : Fin n → T.KK} (hw : ∀ j, w j ∈ SurfaceWeightOneHomsAtEveryPrime A V)
    (h : ∀ j, T.IsDifferentialFormOf V (w j) (g j)) {u : X.F → ℂ_[p]} (hu : u ∈ SurfaceWeightOneHomsAtEveryPrime A V) {z : T.KK} (hz : T.IsDifferentialFormOf V u z)
    {c : Fin n → Qb p} (hc : ∀ v ∈ V, u v = ∑ j, algebraMap (Qb p) ℂ_[p] (c j) * w j v) :
    z = ∑ j, algebraMap (Qb p) T.KK (c j) * g j :=
  form_unique_of_mem_weightOneHoms_atEveryPrime hg ho T hV hu hz (om_congr₃_atEveryPrime _ (isForm_finset_sum_of_isForm_atEveryPrime hg ho T hV hu hw h c Finset.univ).2 fun v hv => (hc v hv).symm)

end

theorem n_same_atEveryPrime (hF : FixedElementsStatementAtEveryPrime p) (hL : LevelStatementAtEveryPrime p) (hP : Pts1AtEveryPrime A) (T : PreAtEveryPrime A) (h1 : T.Tower) (h2 : T.HasOpenGroup) (T' : FinitelyRamifiedPretowerAtEveryPrime A)
    {N0 : Subgroup X.F} (hN0 : IsOpen (N0 : Set X.F)) (h3 : TwoAtEveryPrime T'.toPre0AtEveryPrime N0) (N : Subgroup X.F)
    (hN : IsOpen (N : Set X.F)) : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V ≤ N ∧ T.SameRatioCurve T'.toPre0AtEveryPrime V := by
  have hG := closedSurfaceTowers_Gal_atEveryPrime p
  have hO := closedSurfaceTowers_Om_atEveryPrime p
  have hO1 := closedSurfaceTowers_Om1_atEveryPrime p
  obtain ⟨N1, a1, a2, a3⟩ := hF X A T h1 h2
  obtain ⟨V0, hV0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((hN.inter a1).inter hN0)
    ⟨⟨N.one_mem, N1.one_mem⟩, N0.one_mem⟩
  obtain ⟨V, hV, hn, c0, c1, c2⟩ : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ N ∧ V ≤ N1 ∧ V ≤ N0 :=
    ⟨V0.toSubgroup, V0.isOpen, inferInstance, fun v hv => (hV0 hv).1.1, fun v hv => (hV0 hv).1.2,
      fun v hv => (hV0 hv).2⟩
  refine ⟨V, hV, c0, ?_⟩
  obtain ⟨m, w, Ω, _, _, _, _, θ, Y, hS, hθ, hY, hz⟩ := hP V hV hn
  have := (hG X A T.toPre0AtEveryPrime V hV).1
  have := (hG X A T'.toPre0AtEveryPrime V hV).1
  have := (hG X A T'.toPre0AtEveryPrime V hV).2.1
  have := (hG X A T'.toPre0AtEveryPrime N0 hN0).1
  choose g hg using fun j => exists_om₃_atEveryPrime hG hO T hV (hS.1 j)
  choose g' hg' using fun j => exists_form_of_mem_weightOneHoms_atEveryPrime hG hO1 T' hV (hS.1 j)
  obtain ⟨-, -, d1⟩ := hL X A T V m w Ω θ Y g hV (c1.trans a2) (a3 V hV hn c1) hS hθ hY hg
    fun io => hz (toFinitelyRamifiedPretowerAtEveryPrime T) g io hg
  choose g0 hg0 using fun j => (((hO1 X A T' V hV).1 _ (hS.1 j)).2 _ (hg' j)).2.1.imp fun _ h => h.1
  have hsp : ∀ z ∈ T'.Frm N0, ∃ z0 ∈ Submodule.span (Qb p) (Set.range g0), (z0 : T'.KK) = z := by
    rintro z ⟨u, hu, hz⟩
    obtain ⟨u1, u2⟩ := (((hO1 X A T' N0 hN0).1 _ hu).2 _ hz).2.2.1 V hV c2
    obtain ⟨c, hc⟩ := hS.2 u u1
    refine ⟨∑ j, c j • g0 j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
    rw [form_eq_sum_spanning_family_atEveryPrime hG hO1 T' hV hS.1 hg' u1 u2 hc, IntermediateField.coe_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, ← hg0]; rfl
  obtain ⟨a, ha, b, hb, hi⟩ := h3
  obtain ⟨a, ha0, rfl⟩ := hsp a ha
  obtain ⟨b, hb0, rfl⟩ := hsp b hb
  have hi0 : LinearIndependent (Qb p) ![a, b] :=
    LinearIndependent.of_comp ((T'.M V).val.toLinearMap.restrictScalars (Qb p))
      (by convert hi using 1; funext i; fin_cases i <;> rfl)
  obtain ⟨φ, hφ⟩ := n_zero (Qb p) (T'.M V) Ω g0 θ hθ ha0 hb0 hi0
  obtain ⟨io', hio⟩ : ∃ io : T'.KK →ₐ[Qb p] Ω, ∀ j, io (g' j) = φ (g0 j) := by
    letI : Algebra (T'.M V) Ω := (φ : T'.M V →+* Ω).toAlgebra
    let j : T'.KK →ₐ[T'.M V] Ω := IsAlgClosed.lift
    refine ⟨⟨j, fun s => (j.commutes (algebraMap (Qb p) (T'.M V) s)).trans (φ.commutes s)⟩, fun l => ?_⟩
    rw [← hg0]
    exact j.commutes (g0 l)
  have hne : g' ≠ 0 := fun e => by
    have a2 : Submodule.span (Qb p) (Set.range g0) = ⊥ := Submodule.span_eq_bot.mpr (by
      rintro _ ⟨j, rfl⟩
      exact Subtype.ext ((hg0 j).trans (congrFun e j)))
    rw [a2] at ha0
    exact hi0.ne_zero 0 ha0
  obtain ⟨y, hy, la', e2'⟩ := hz T' g' io' hg' hne (by simpa only [hio] using hφ)
  have e1' : la' ≠ 0 := fun e => hne (funext fun j => (map_eq_zero io').1 (by rw [e2', e, zero_mul]))
  obtain ⟨io, la, e1, e2⟩ := d1 y hy
  intro n u z z' hu d f hf
  refine aeval_homogeneous_eq_zero_iff z z' io io' e1 e1' (fun j => ?_) hf
  obtain ⟨c, hc⟩ := hS.2 _ (hu j).1
  rw [form_eq_sum_of_class_eq_sum_atEveryPrime hG hO T hV hS.1 hg (hu j).1 (hu j).2.1 hc, form_eq_sum_spanning_family_atEveryPrime hG hO1 T' hV hS.1 hg' (hu j).1 (hu j).2.2 hc]
  exact proportional_sum g g' io io' la la' y e2 e2' c

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N
