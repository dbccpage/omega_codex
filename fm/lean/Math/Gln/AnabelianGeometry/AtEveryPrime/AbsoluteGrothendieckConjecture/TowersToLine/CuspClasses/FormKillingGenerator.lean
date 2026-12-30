import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_weightOne_congr_atEveryPrime {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) (h : ∀ v ∈ V, w v = w' v) :
    w' ∈ WeightOneHomomorphismsAtEveryPrime A V := by
  obtain ⟨h1, h2, U, hU, h3⟩ := hw
  refine ⟨h1.congr fun v hv => (h v hv).symm, fun v hv v' hv' => ?_, U, hU, fun u hu v hv => ⟨(h3 u hu v hv).1, ?_⟩⟩
  · rw [← h v hv, ← h v' hv', ← h _ (V.mul_mem hv hv'), h2 v hv v' hv']
  · rw [← h v hv, ← h _ (h3 u hu v hv).1, (h3 u hu v hv).2]

theorem characterDifferential_congr_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} {g : T.KK} (hw : T.IsFormOfHomomorphism V w g)
    (h : ∀ v ∈ V, w v = w' v) : T.IsFormOfHomomorphism V w' g := by
  obtain ⟨n, c, P, h1, h2, h3⟩ := hw
  exact ⟨n, c, P, h1, fun v hv => (h v hv).symm.trans (h2 v hv), h3⟩

section
variable (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV

theorem characterDifferential_unique_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g g' : T.KK} (h : T.IsFormOfHomomorphism V w g) (h' : T.IsFormOfHomomorphism V w g') : g = g' := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.unique h h'

theorem exists_characterDifferential_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) : ∃ g, T.IsFormOfHomomorphism V w g := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.exists

theorem characterDifferential_mem_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.KK} (h : T.IsFormOfHomomorphism V w g) : g ∈ T.M V := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨g0, h0, -⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  exact h0 ▸ g0.2

theorem characterDifferential_restrict_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.KK} (h : T.IsFormOfHomomorphism V w g) {V' : Subgroup X.F}
    (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) : w ∈ WeightOneHomomorphismsAtEveryPrime A V' ∧ T.IsFormOfHomomorphism V' w g := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.1 V' hV' hle

theorem characterDifferential_add_smul_atEveryPrime {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) (hw' : w' ∈ WeightOneHomomorphismsAtEveryPrime A V) {g g' : T.KK} (h : T.IsFormOfHomomorphism V w g)
    (h' : T.IsFormOfHomomorphism V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHomomorphismsAtEveryPrime A V ∧
      T.IsFormOfHomomorphism V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem characterDifferential_smul_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.KK} (h : T.IsFormOfHomomorphism V w g) (s : Qb p) :
    (fun v => algebraMap (Qb p) ℂ_[p] s * w v) ∈ WeightOneHomomorphismsAtEveryPrime A V ∧
      T.IsFormOfHomomorphism V (fun v => algebraMap (Qb p) ℂ_[p] s * w v) (algebraMap (Qb p) T.KK s * g) := by
  obtain ⟨h1, h2⟩ := characterDifferential_add_smul_atEveryPrime hg ho T hV hw hw h h (s - 1)
  have e : ∀ v ∈ V, w v + algebraMap (Qb p) ℂ_[p] (s - 1) * w v = algebraMap (Qb p) ℂ_[p] s * w v := fun v _ => by
    rw [map_sub, map_one]; ring
  have e2 : g + algebraMap (Qb p) T.KK (s - 1) * g = algebraMap (Qb p) T.KK s * g := by rw [map_sub, map_one]; ring
  exact ⟨mem_weightOne_congr_atEveryPrime h1 e, e2 ▸ characterDifferential_congr_atEveryPrime _ h2 e⟩

theorem characterDifferential_sum_atEveryPrime {n : ℕ} {w : Fin (n + 1) → X.F → ℂ_[p]} {g : Fin (n + 1) → T.KK} (hw : ∀ j, w j ∈ WeightOneHomomorphismsAtEveryPrime A V)
    (h : ∀ j, T.IsFormOfHomomorphism V (w j) (g j)) (a : Fin (n + 1) → Qb p) (S : Finset (Fin (n + 1))) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ WeightOneHomomorphismsAtEveryPrime A V ∧
      T.IsFormOfHomomorphism V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using characterDifferential_smul_atEveryPrime hg ho T hV (hw 0) (h 0) 0
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := characterDifferential_add_smul_atEveryPrime hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨mem_weightOne_congr_atEveryPrime h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      characterDifferential_congr_atEveryPrime _ h2 fun v _ => add_comm _ _⟩

theorem value_at_generator_eq_zero_iff_regular₂_atEveryPrime [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.M V}
    (h : T.IsFormOfHomomorphism V w g) {b : Place (Qb p) (T.M V)} {O : Place (Qb p) T.KK} {ν : X.F}
    (hb : O.1.comap (algebraMap (T.M V) T.KK) = b.1) (hν : T.Gen V O ν) {t : T.M V} (ht : IsUnif b t) :
    algebraMap (Qb p) ℂ_[p] (placeResidue b g) = w ν ∧ (w ν = 0 ↔ g / dx (Qb p) (T.M V) t ∈ b.1) ∧
      g / dx (Qb p) (T.M V) t * t ∈ b.1 := by
  obtain ⟨g0, h0, h1⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  obtain rfl : g0 = g := Subtype.ext h0
  obtain ⟨h2, h3⟩ := h1 b O ν hb hν
  have hdx := dx_ne_zero_of_uniformiser b ht
  have hle : b.1.valuation t ≤ 1 := ht.2.1.le
  have hpos : 0 < b.1.valuation t := (Valuation.pos_iff _).mpr ht.1
  by_cases hz : g0 = 0
  · subst hz
    refine ⟨h3, ⟨fun _ => by simp, fun h4 => ?_⟩, by simp⟩
    rw [← h3, dlog_resF_eq_zero_of_isRegularAt b ⟨t, ht, hdx, h4⟩, map_zero]
  obtain ⟨h4, h5⟩ := h2.resolve_left hz
  have o1 := ((FunctionFieldAdelesRiemannRoch.w63_Ord (Qb p) (T.M V)).1 b t g0 ht hz).2
  have o2 := ((FunctionFieldAdelesRiemannRoch.w63_Ord (Qb p) (T.M V)).1 b t _ ht (div_ne_zero hz hdx)).1
  rw [← o1] at o2
  refine ⟨h3, ⟨fun h6 => ?_, fun h6 => ?_⟩, ?_⟩
  · rw [← b.1.valuation_le_one_iff, o2]
    exact zpow_le_one₀ hpos hle (h5 h6)
  · rw [← h3, dlog_resF_eq_zero_of_isRegularAt b ⟨t, ht, hdx, h6⟩, map_zero]
  · rw [← b.1.valuation_le_one_iff, map_mul, o2, ← zpow_add_one₀ hpos.ne']
    exact zpow_le_one₀ hpos hle (by omega)

theorem exists_form_ne_zero_killing_generator_atEveryPrime {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) (hVN : V ≤ N) (h2 : TwoAtEveryPrime T.toPre0AtEveryPrime N)
    {O : Place (Qb p) T.KK} {ν : X.F} (hν : T.Gen V O ν) :
    ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A N, ∃ g, T.IsFormOfHomomorphism N w g ∧ g ≠ 0 ∧ w ν = 0 := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨g, ⟨w, hw, h⟩, g', ⟨w', hw', h'⟩, hi⟩ := h2
  obtain ⟨b, hb⟩ := exists_place_below₃_atEveryPrime hg T.toPre0AtEveryPrime hV O
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  obtain ⟨a1, a2⟩ := characterDifferential_restrict_atEveryPrime hg ho T hN hw h hV hVN
  obtain ⟨a1', a2'⟩ := characterDifferential_restrict_atEveryPrime hg ho T hN hw' h' hV hVN
  have r1 := (value_at_generator_eq_zero_iff_regular₂_atEveryPrime hg ho T hV a1 (g := ⟨g, characterDifferential_mem_atEveryPrime hg ho T hV a1 a2⟩) a2 hb hν ht).1
  have r2 := (value_at_generator_eq_zero_iff_regular₂_atEveryPrime hg ho T hV a1' (g := ⟨g', characterDifferential_mem_atEveryPrime hg ho T hV a1' a2'⟩) a2' hb hν ht).1
  generalize placeResidue b (⟨g, characterDifferential_mem_atEveryPrime hg ho T hV a1 a2⟩ : T.M V) = r at r1
  generalize placeResidue b (⟨g', characterDifferential_mem_atEveryPrime hg ho T hV a1' a2'⟩ : T.M V) = r' at r2
  rw [LinearIndependent.pair_iff] at hi
  by_cases hr : r' = 0
  · refine ⟨w', hw', g', h', fun h0 => ?_, by rw [← r2, hr, map_zero]⟩
    exact one_ne_zero (hi 0 1 (by simp [h0])).2
  · obtain ⟨b1, b2⟩ := characterDifferential_add_smul_atEveryPrime hg ho T hN hw hw' h h' (-(r / r'))
    refine ⟨_, b1, _, b2, fun h0 => ?_, ?_⟩
    · exact one_ne_zero (hi 1 (-(r / r')) (by rw [one_smul, Algebra.smul_def]; exact h0)).1
    · change w ν + _ * w' ν = 0
      rw [← r1, ← r2, ← map_mul, ← map_add, neg_mul, div_mul_cancel₀ _ hr, add_neg_cancel, map_zero]

end

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
