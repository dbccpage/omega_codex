import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.RegularForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Defs


namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_WK_congr₂_atEveryPrime {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) (h : ∀ v ∈ V, w v = w' v) :
    w' ∈ SurfaceWeightOneHomsAtEveryPrime A V := by
  obtain ⟨h1, h2, U, hU, h3⟩ := hw
  refine ⟨h1.congr fun v hv => (h v hv).symm, fun v hv v' hv' => ?_, U, hU, fun u hu v hv => ⟨(h3 u hu v hv).1, ?_⟩⟩
  · rw [← h v hv, ← h v' hv', ← h _ (V.mul_mem hv hv'), h2 v hv v' hv']
  · rw [← h v hv, ← h _ (h3 u hu v hv).1, (h3 u hu v hv).2]

theorem om_congr₃_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} {g : T.KK} (hw : T.IsDifferentialFormOf V w g)
    (h : ∀ v ∈ V, w v = w' v) : T.IsDifferentialFormOf V w' g := by
  obtain ⟨n, c, P, h1, h2, h3⟩ := hw
  exact ⟨n, c, P, h1, fun v hv => (h v hv).symm.trans (h2 v hv), h3⟩

theorem exists_place_over₃_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (b : Place (Qb p) (T.M V)) :
    ∃ O : Place (Qb p) T.KK, O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨O, hO⟩ := AbsoluteGrothendieck.CrossedProductTowers.DE.exists_valuationSubring_comap_eq₁₆ (algebraMap (T.M V) T.KK) b.1
  refine ⟨⟨O, fun c => ?_, fun h => ?_⟩, hO⟩
  · have h1 : algebraMap (Qb p) (T.M V) c ∈ b.1 := b.2.1 c
    rw [← hO, ValuationSubring.mem_comap] at h1
    exact h1
  · apply b.2.2
    rw [← hO, h]
    ext z
    simp

theorem inertia_generator_eq_one_atEveryPrime (T : PreAtEveryPrime A) {V : Subgroup X.F} {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) : ν = 1 := by
  have hν : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
  obtain ⟨-, h1, h2⟩ := (h.1 ν).1 hν
  have h1' : SemidirectProduct.inl ν ∈ T.E := h1
  have h3 := T.cusp O ⟨_, h1'⟩ rfl fun z => by simpa only [Pre0AtEveryPrime.a, dif_pos h1'] using h2 z
  exact SemidirectProduct.inl_injective ((congrArg Subtype.val h3).trans (map_one _).symm)

section
variable (hg : GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV

theorem om_unique₂_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) {g g' : T.KK} (h : T.IsDifferentialFormOf V w g) (h' : T.IsDifferentialFormOf V w g') :
    g = g' := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.unique h h'

theorem exists_om₃_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) : ∃ g, T.IsDifferentialFormOf V w g := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.exists

theorem om_add_smul₂_atEveryPrime {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) (hw' : w' ∈ SurfaceWeightOneHomsAtEveryPrime A V) {g g' : T.KK} (h : T.IsDifferentialFormOf V w g)
    (h' : T.IsDifferentialFormOf V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SurfaceWeightOneHomsAtEveryPrime A V ∧
      T.IsDifferentialFormOf V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem om_sum₃_atEveryPrime {n : ℕ} {w : Fin n → X.F → ℂ_[p]} {g : Fin n → T.KK} {w0 : X.F → ℂ_[p]} (h0 : w0 ∈ SurfaceWeightOneHomsAtEveryPrime A V)
    (hw : ∀ j, w j ∈ SurfaceWeightOneHomsAtEveryPrime A V) (h : ∀ j, T.IsDifferentialFormOf V (w j) (g j)) (a : Fin n → Qb p) (S : Finset (Fin n)) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ SurfaceWeightOneHomsAtEveryPrime A V ∧
      T.IsDifferentialFormOf V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨g0, hg0⟩ := exists_om₃_atEveryPrime hg ho T hV h0
    simpa using om_add_smul₂_atEveryPrime hg ho T hV h0 h0 hg0 hg0 (-1)
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := om_add_smul₂_atEveryPrime hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨mem_WK_congr₂_atEveryPrime h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      om_congr₃_atEveryPrime _ h2 fun v _ => add_comm _ _⟩

theorem form_eq_sum_of_class_eq_sum_atEveryPrime {n : ℕ} {w : Fin n → X.F → ℂ_[p]} {g : Fin n → T.KK} (hw : ∀ j, w j ∈ SurfaceWeightOneHomsAtEveryPrime A V)
    (h : ∀ j, T.IsDifferentialFormOf V (w j) (g j)) {u : X.F → ℂ_[p]} (hu : u ∈ SurfaceWeightOneHomsAtEveryPrime A V) {z : T.KK} (hz : T.IsDifferentialFormOf V u z)
    {c : Fin n → Qb p} (hc : ∀ v ∈ V, u v = ∑ j, algebraMap (Qb p) ℂ_[p] (c j) * w j v) :
    z = ∑ j, algebraMap (Qb p) T.KK (c j) * g j :=
  om_unique₂_atEveryPrime hg ho T hV hu hz (om_congr₃_atEveryPrime _ (om_sum₃_atEveryPrime hg ho T hV hu hw h c Finset.univ).2 fun v hv => (hc v hv).symm)

theorem om_regular_atEveryPrime [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) {g : T.KK}
    (h : T.IsDifferentialFormOf V w g) : ∃ g0 : T.M V, (g0 : T.KK) = g ∧ g0 ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V)) := by
  obtain ⟨g0, h0, h1⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  refine ⟨g0, h0, or_iff_not_imp_left.mpr fun hne b => ?_⟩
  obtain ⟨O, hO⟩ := exists_place_over₃_atEveryPrime T V b
  obtain ⟨ν, hν, -⟩ := ((hg X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
  refine ((h1 b O ν hO hν).1.resolve_left hne).2 ?_
  have h2 := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h2
  rw [inertia_generator_eq_one_atEveryPrime T hν]
  exact left_eq_add.mp h2

end

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
