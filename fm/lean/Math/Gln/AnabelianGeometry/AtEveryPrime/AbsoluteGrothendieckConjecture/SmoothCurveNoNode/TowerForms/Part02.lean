import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.TowerForms.Part02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.TowerForms.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main

section

namespace AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}
variable (p)

def _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.HyperplanePointGivesBlockAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    z.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z g → g ≠ 0 → GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io → ∑ j, z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
      ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
        ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V ∧ (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
          (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left)

end

end AbsoluteGrothendieck.TowerFormsPoints

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.place_stabiliser_mem_cusp_group_atEveryPrime (hc : CentraliserPropertiesAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) {O : Place (Qb p) T.KK} {c : Fin X.n} {t d : X.F} (hd : d ≠ 1)
    (hm : T.MapsPlaceTo₃ d O O) (hI : d ∈ Cyc (t * X.x c * t⁻¹)) {d' : X.F} (hm' : T.MapsPlaceTo₃ d' O O) :
    d' ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨ν, hν, -⟩ := ((AbsoluteGrothendieck.SmoothCurveNoNode.R.gal1AtEveryPrime p X A T.toPre0AtEveryPrime ⊤ isOpen_univ).2.2.2.2.2.1 O).2
  exact (hc X c t d hI hd).2.1 ν ((hν.1 d).2 ⟨trivial, hm⟩) ((hν.1 d').2 ⟨trivial, hm'⟩)

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_generator_at_branch_point_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (hc : CentraliserPropertiesAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {O : Place (Qb p) T.KK} {c : Fin X.n} {t d : X.F} (hd : d ≠ 1) (hm : T.MapsPlaceTo₃ d O O)
    (hI : d ∈ Cyc (t * X.x c * t⁻¹)) :
    ∃ ν, T.Gen V O ν ∧ ν ≠ 1 ∧ ν ∈ V ∧ T.MapsPlaceTo₃ ν O O ∧ ν ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨ν, hν, -⟩ := ((hg X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
  obtain ⟨k, h0, hk⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime hV d
  have h1 := (hν.1 ν).mp (self_cyc ν)
  refine ⟨ν, hν, fun h => ?_, h1.1, h1.2, AbsoluteGrothendieck.SmoothCurveNoNode.R.place_stabiliser_mem_cusp_group_atEveryPrime hc T hd hm hI h1.2⟩
  have h2 := (hν.1 _).mpr ⟨hk, movesPlace_pow_atEveryPrime _ hm k⟩
  have h3 : Cyc (1 : X.F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
  rw [h] at h2
  exact (hc X c t d hI hd).1 k h0 (h3 h2)

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.stabiliser_normalises_cusp_group_atEveryPrime (hc : CentraliserPropertiesAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) {O : Place (Qb p) T.KK} {c : Fin X.n} {t v ν y : X.F}
    {U V : Subgroup X.F} (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hVU : V ≤ U) (hyV : y ∈ V) (hv : v ∈ V)
    (hν : ν ≠ 1) (hνV : ν ∈ V) (hm : T.MapsPlaceTo₃ ν O O) (hI : ν ∈ Cyc (v * t * X.x c * (v * t)⁻¹)) (e : T.E)
    (he : ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1) (heV : (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ V)
    (hk : ∀ w ∈ V, A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right w ∈ V) :
    (v⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right v) * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right y *
      (v⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right v)⁻¹ ∈ Cyc y := by
  set f := v⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right v with hf
  have hfV : f ∈ V := V.mul_mem (V.mul_mem (V.inv_mem hv) heV) (hk v hv)
  have hvt : v * t * X.x c * (v * t)⁻¹ = v * (t * X.x c * t⁻¹) * v⁻¹ := by group
  have h1 := AbsoluteGrothendieck.SmoothCurveNoNode.R.place_stabiliser_mem_cusp_group_atEveryPrime hc T hν hm hI (movesPlace_twisted_conj_atEveryPrime T.toPre0AtEveryPrime hm e he)
  rw [hvt, cyc_conj_iff] at h1 hI
  have h2 : v⁻¹ * ν * v ∈ Cyc y := by
    rw [hy]
    exact ⟨hI, hVU (V.mul_mem (V.mul_mem (V.inv_mem hv) hνV) hv)⟩
  have h3 := conj_mem_cyc_conj_of_mem₄ f (map_mem_cyc_map₂ (A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right).toMonoidHom
    (A.cont.comp (Continuous.prodMk_right _)) h2)
  have h4 : f * (A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right).toMonoidHom (v⁻¹ * ν * v) * f⁻¹ =
      v⁻¹ * ((e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν * ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹) * v := by
    simp only [hf, MulEquiv.coe_toMonoidHom, map_mul, map_inv]
    group
  rw [h4] at h3
  have h5 : v⁻¹ * ((e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν * ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹) * v ≠ 1 := by
    intro h
    apply hν
    apply (A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right).injective
    rw [map_one]
    have h6 : A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν = ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹ * v *
      (v⁻¹ * ((e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right ν * ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹) * v) * v⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A).left := by group
    rw [h6, h]
    group
  rw [hy]
  exact ⟨(hc X c t _ h1 h5).2.1 _ h3 (self_cyc _), hVU (V.mul_mem (V.mul_mem hfV (hk y hyV)) (V.inv_mem hfV))⟩

end

end AbsoluteGrothendieck.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : AbsoluteGrothendieck.SmoothCurveNoNode.ConnectingDifferentialPropertiesAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_unique_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g g' : T.KK} (h : T.IsFormOfHomomorphism V w g) (h' : T.IsFormOfHomomorphism V w g') : g = g' := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.unique h h'

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_tower_form_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) : ∃ g, T.IsFormOfHomomorphism V w g := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact ((ho X A T V hV).1 w hw).1.exists

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.KK} (h : T.IsFormOfHomomorphism V w g) : g ∈ T.M V := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨g0, h0, -⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  exact h0 ▸ g0.2

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_restrict_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.KK} (h : T.IsFormOfHomomorphism V w g) {V' : Subgroup X.F}
    (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) : w ∈ WeightOneHomomorphismsAtEveryPrime A V' ∧ T.IsFormOfHomomorphism V' w g := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.1 V' hV' hle

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_add_smul_atEveryPrime {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) (hw' : w' ∈ WeightOneHomomorphismsAtEveryPrime A V) {g g' : T.KK} (h : T.IsFormOfHomomorphism V w g)
    (h' : T.IsFormOfHomomorphism V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHomomorphismsAtEveryPrime A V ∧
      T.IsFormOfHomomorphism V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_smul_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.KK} (h : T.IsFormOfHomomorphism V w g) (s : Qb p) :
    (fun v => algebraMap (Qb p) ℂ_[p] s * w v) ∈ WeightOneHomomorphismsAtEveryPrime A V ∧
      T.IsFormOfHomomorphism V (fun v => algebraMap (Qb p) ℂ_[p] s * w v) (algebraMap (Qb p) T.KK s * g) := by
  obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_add_smul_atEveryPrime hg ho T hV hw hw h h (s - 1)
  have e : ∀ v ∈ V, w v + algebraMap (Qb p) ℂ_[p] (s - 1) * w v = algebraMap (Qb p) ℂ_[p] s * w v := fun v _ => by
    rw [map_sub, map_one]; ring
  have e2 : g + algebraMap (Qb p) T.KK (s - 1) * g = algebraMap (Qb p) T.KK s * g := by rw [map_sub, map_one]; ring
  exact ⟨mem_weightOne_congr_atEveryPrime h1 e, e2 ▸ characterDifferential_congr_atEveryPrime _ h2 e⟩

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_sum_atEveryPrime {n : ℕ} {w : Fin (n + 1) → X.F → ℂ_[p]} {g : Fin (n + 1) → T.KK} (hw : ∀ j, w j ∈ WeightOneHomomorphismsAtEveryPrime A V)
    (h : ∀ j, T.IsFormOfHomomorphism V (w j) (g j)) (a : Fin (n + 1) → Qb p) (S : Finset (Fin (n + 1))) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ WeightOneHomomorphismsAtEveryPrime A V ∧
      T.IsFormOfHomomorphism V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_smul_atEveryPrime hg ho T hV (hw 0) (h 0) 0
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_add_smul_atEveryPrime hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨mem_weightOne_congr_atEveryPrime h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      characterDifferential_congr_atEveryPrime _ h2 fun v _ => add_comm _ _⟩

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_value_at_generator_atEveryPrime [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.M V}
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

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_ne_zero_form_killing_generator_atEveryPrime {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) (hVN : V ≤ N) (h2 : TwoAtEveryPrime T.toPre0AtEveryPrime N)
    {O : Place (Qb p) T.KK} {ν : X.F} (hν : T.Gen V O ν) :
    ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A N, ∃ g, T.IsFormOfHomomorphism N w g ∧ g ≠ 0 ∧ w ν = 0 := by
  haveI := (hg X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨g, ⟨w, hw, h⟩, g', ⟨w', hw', h'⟩, hi⟩ := h2
  obtain ⟨b, hb⟩ := exists_place_below₃_atEveryPrime hg T.toPre0AtEveryPrime hV O
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  obtain ⟨a1, a2⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_restrict_atEveryPrime hg ho T hN hw h hV hVN
  obtain ⟨a1', a2'⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_restrict_atEveryPrime hg ho T hN hw' h' hV hVN
  have r1 := (AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_value_at_generator_atEveryPrime hg ho T hV a1 (g := ⟨g, AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime hg ho T hV a1 a2⟩) a2 hb hν ht).1
  have r2 := (AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_value_at_generator_atEveryPrime hg ho T hV a1' (g := ⟨g', AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime hg ho T hV a1' a2'⟩) a2' hb hν ht).1
  generalize placeResidue b (⟨g, AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime hg ho T hV a1 a2⟩ : T.M V) = r at r1
  generalize placeResidue b (⟨g', AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime hg ho T hV a1' a2'⟩ : T.M V) = r' at r2
  rw [LinearIndependent.pair_iff] at hi
  by_cases hr : r' = 0
  · refine ⟨w', hw', g', h', fun h0 => ?_, by rw [← r2, hr, map_zero]⟩
    exact one_ne_zero (hi 0 1 (by simp [h0])).2
  · obtain ⟨b1, b2⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_add_smul_atEveryPrime hg ho T hN hw hw' h h' (-(r / r'))
    refine ⟨_, b1, _, b2, fun h0 => ?_, ?_⟩
    · exact one_ne_zero (hi 1 (-(r / r')) (by rw [one_smul, Algebra.smul_def]; exact h0)).1
    · change w ν + _ * w' ν = 0
      rw [← r1, ← r2, ← map_mul, ← map_add, neg_mul, div_mul_cancel₀ _ hr, add_neg_cancel, map_zero]

end

end

end AbsoluteGrothendieck.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.omZ_scale_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : AbsoluteGrothendieck.SmoothCurveNoNode.ConnectingDifferentialPropertiesAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (z : PtAtEveryPrime M)
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V) {g : Fin (M.d + 1) → T.KK} (h : OmZAtEveryPrime T.toPre0AtEveryPrime z g)
    (J : Set (Fin (M.d + 1))) (N : ℕ) :
    OmZAtEveryPrime T.toPre0AtEveryPrime (z.scale J N) fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l := fun l =>
  characterDifferential_congr_atEveryPrime _ (AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_smul_atEveryPrime hg ho T M.ex.1 (hw l) (h l) (scaledLatticeFactor p J N l)).2 fun v _ => (form_scale₂_atEveryPrime z J N l _).symm

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_points_tendsto_branch_place_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : AbsoluteGrothendieck.SmoothCurveNoNode.ConnectingDifferentialPropertiesAtEveryPrime p) (hl : LimitProperties) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (z : PtAtEveryPrime M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)] (hn : HyperplanePointsTendToPlace (Qb p) (T.M M.V))
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V) {g : Fin (M.d + 1) → T.KK} (h : OmZAtEveryPrime T.toPre0AtEveryPrime z g)
    (J : Set (Fin (M.d + 1))) {O : Place (Qb p) T.KK} {ν : X.F} (hν : T.Gen M.V O ν)
    (hold : ∀ j ∈ J, form (z.c j) (M.ab ν) = 0) (hnew : ∃ l, form (z.c l) (M.ab ν) ≠ 0) (hne : ∃ j ∈ J, g j ≠ 0) :
    ∃ io : ℕ → (T.KK →+* z.G.CC), (∀ N, IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G (io N)) ∧
      (∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∑ l, z.G.θ l * io N (algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l) = 0) ∧
      ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) (hyperfilter ℕ) (𝓝 0) := by
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime hg ho T hV (hw l) (h l)⟩
  obtain ⟨b, hb⟩ := exists_place_below₃_atEveryPrime hg T.toPre0AtEveryPrime hV O
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  have hdx := dx_ne_zero_of_uniformiser b ht
  have hv := fun l => (AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_value_at_generator_atEveryPrime hg ho T hV (hw l) (g := g0 l) (h l) hb hν ht).2.1
  obtain ⟨l, hl0⟩ := hnew
  obtain ⟨φ, h1, h2⟩ := hn z.G.CC _ g0 z.G.θ J b (fun N => (p : Qb p) ^ N) (scaledLatticeFactor p J) (hyperfilter ℕ) (algebraicIndependent_theta_over_algClosure z.G)
    (by obtain ⟨j, hj, h0⟩ := hne; exact ⟨j, hj, fun h1 => h0 (congrArg Subtype.val h1)⟩)
    ⟨l, fun hl => hl0 (hold l hl), fun j hj => by
      have a1 := (b.1.valuation_le_one_iff _).mpr ((hv j).mp (hold j hj))
      have a2 : 1 < b.1.valuation (g0 l / dx (Qb p) (T.M M.V) t) :=
        lt_of_not_ge fun h3 => hl0 ((hv l).mpr ((b.1.valuation_le_one_iff _).mp h3))
      have a3 := a1.trans_lt a2
      rw [map_div₀, map_div₀] at a3
      exact (div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).mpr hdx)).mp a3⟩
    (fun N => ⟨pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), fun j =>
      ⟨fun hj => if_pos hj, fun hj => if_neg hj⟩⟩)
    (by
      simp only [map_pow, map_natCast, norm_pow, z.G.norm_p]
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_).mono_left Nat.hyperfilter_le_atTop
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  obtain ⟨io, h3, h4⟩ := exists_embeddings_tendsto_place₂_atEveryPrime hg hl T.toPre0AtEveryPrime hV O z.G (hyperfilter ℕ) (fun N => (φ N : T.M M.V →+* z.G.CC))
    (fun N s => (φ N).commutes s) fun a => by
      refine Iff.trans ?_ (h2 a)
      refine (valuation_lt_one_iff_map_of_inv_mem_iff b.1 O.1 (algebraMap (T.M M.V) T.KK) a ?_).symm
      rw [← hb]
      rfl
  refine ⟨io, fun N => (h3 N).1, h1.mono fun N hN => ?_, h4⟩
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) hN
  congr 1
  refine Eq.trans ?_ ((h3 N).2 (scaledLatticeFactor p J N l • g0 l))
  congr 1
  exact (Algebra.smul_def _ _).symm

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_two_auts_agree_on_generators_atEveryPrime (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) {V : Subgroup X.F} {n : ℕ} (G : GaussField₂ p n)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hc : OrbitCountBound (Qb p) (T.M V)) (g : Fin n → T.M V) (hne : g ≠ 0)
    (J : Set (Fin n)) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (hB : GensAtEveryPrime T.toPre0AtEveryPrime V B U)
    (hgB : ∀ l, (g l : T.KK) ∈ B) :
    ∃ d : ℕ, ∀ (N : ℕ) (io : T.KK →+* G.CC), IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime G io →
      ∑ l, G.θ l * io (algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l) = 0 →
      ∀ (σ : Fin (d + 1) → RingAut G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p), (∀ i, u i ∈ U ∧ G.IsIsometricAutomorphismOver (σ i) (u i)) →
        ∃ i j, i ≠ j ∧ ∀ b ∈ B, σ i (io b) = σ j (io b) := by
  classical
  letI := gaussFieldAlgebraOverPadicAlgCl G
  obtain ⟨m, f, hf, hsp⟩ : ∃ (m : ℕ) (f : Fin m → T.M V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · refine (hne (funext fun l => ?_)).elim
      have : g l ∈ Submodule.span (Qb p) (Set.range f) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      simpa using this
    · exact h
  refine ⟨(FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) f).toNat, fun N io hio h0 σ u hσ => ?_⟩
  obtain ⟨hfin, hcard, -⟩ := hc G.CC n m (fun l => scaledLatticeFactor p J N l • g l) G.θ f (algebraicIndependent_theta_over_algClosure G) hf hm (by
    rw [hsp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨l, rfl⟩
      have : g l = (scaledLatticeFactor p J N l : Qb p)⁻¹ • scaledLatticeFactor p J N l • g l := by rw [smul_smul, inv_mul_cancel₀ (scaledLatticeFactor_ne_zero J N l), one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rintro _ ⟨l, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  choose e he1 he2 he3 using fun i => hB.2.2.2 (u i) (hσ i).1
  have hinv : ∀ i, ∀ b ∈ B, T.act (e i)⁻¹ b = b := fun i b hb => by
    conv_lhs => rw [← he3 i b hb]
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hK : ∀ i s, σ i (io (T.act (e i)⁻¹ (algebraMap (Qb p) T.KK s))) = G.io (algebraMap (Qb p) ℂ_[p] s) := fun i s => by
    rw [T.semi, hio, (hσ i).2.2.1]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans ?_
    have : ((((e i)⁻¹ : T.E) : ArithSemidirectProduct₂AtEveryPrime A).right : padicAbsGaloisGroup p) = (u i : padicAbsGaloisGroup p)⁻¹ := by rw [← he2]; simp
    rw [this]
    exact congrArg (algebraMap (Qb p) ℂ_[p]) ((u i : padicAbsGaloisGroup p).apply_symm_apply s)
  let φ : Fin ((FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) f).toNat + 1) → (T.M V →ₐ[Qb p] G.CC) := fun i =>
    { ((σ i).toRingHom.comp (io.comp (T.act (e i)⁻¹ : T.KK ≃+* T.KK).toRingHom)).comp (algebraMap (T.M V) T.KK) with
      commutes' := hK i }
  have hφ : ∀ i a, φ i a = σ i (io (T.act (e i)⁻¹ a)) := fun i a => rfl
  have hmem : ∀ i, φ i ∈ HyperplanePointSet (Qb p) (fun l => scaledLatticeFactor p J N l • g l) G.θ := fun i => by
    change ∑ l, G.θ l * φ i (scaledLatticeFactor p J N l • g l) = 0
    rw [← map_zero (σ i), ← h0, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, hφ, hinv i _ (hgB l), map_mul, map_mul, map_mul, (hσ i).2.2.2, hio,
      (hσ i).2.2.1]
    congr 2
    exact congrArg G.io (smul_sc0 (u i : padicAbsGaloisGroup p) J N l).symm
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i ≠ j ∧ φ i = φ j := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective φ := fun i j h => by_contra fun h' => hcon i j h' h
    have := Set.ncard_le_ncard (s := Set.range φ) (by rintro _ ⟨i, rfl⟩; exact hmem i) hfin
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  refine ⟨i, j, hij, fun b hb => ?_⟩
  have := congrArg (fun ψ => ψ ⟨b, hB.2.1 b hb⟩) h
  simp only [hφ] at this
  rwa [hinv i b hb, hinv j b hb] at this

end

end AbsoluteGrothendieck.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.limit_class_eq_cusp_class_atEveryPrime (htw : TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p) (descentField1 : CentraliserPropertiesAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    (hle : M'.V ≤ M.V) {μ0 C : ℝ} (h0 : 0 < μ0) (𝒰 : Ultrafilter ℕ)
    (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (𝒰 : Filter ℕ), (s.scale N).Fine μ C)
    {O : Place (Qb p) T.KK} {c : Fin X.n} {t v ν y : X.F} {U : Subgroup X.F}
    (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hVU : M'.V ≤ U) (hyV : y ∈ M'.V) (hv : v ∈ M'.V)
    (hν : ν ≠ 1) (hνV : ν ∈ M'.V) (hm : T.MapsPlaceTo₃ ν O O) (hI : ν ∈ Cyc (v * t * X.x c * (v * t)⁻¹))
    (α : Fin (M.d + 1) → ℂ_[p]) {H : Subgroup (padicInertiaSubgroup p)} (hH : z'.Grp H)
    (hα : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, v * X.ρ σ y * v⁻¹ ∈ Cyc y → ∀ j,
      form (z.c j) (M.ab v) = α j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α j)
    (io : ℕ → (T.KK →+* z'.G.CC))
    (hio : ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) 𝒰 (𝓝 0)) (B : Finset T.KK) (d : ℕ)
    (hd : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ (σ : Fin (d + 1) → RingAut z'.G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p),
      (∀ i, u i ∈ H ∧ z'.G.IsIsometricAutomorphismOver (σ i) (u i)) → ∃ i j, i ≠ j ∧ ∀ b ∈ B, σ i (io N b) = σ j (io N b))
    (x : ℕ → z'.G.CC) (κ0 : z.G.CC) (hx : Tendsto x 𝒰 (𝓝 (s.φ κ0)))
    (hsec : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ (σ : RingAut z'.G.CC) (u : padicInertiaSubgroup p), u ∈ H → z'.G.IsIsometricAutomorphismOver σ u →
      (∀ b ∈ B, σ (io N b) = io N b) → ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M'.V ∧
        (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧ (∀ a, σ (io N a) = io N (T.act e a)) ∧
        z'.G.io (chi p u) * σ (x N) - x N = - betaAtShiftedPointAtEveryPrime s N (M'.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left)) :
    κ0 = ∑ j, z.G.θ j * z.G.io (α j) + z.β (M.ab v) := by
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  set x1 := ∑ j, z.G.θ j * z.G.io (α j) + z.β (M.ab v) with hx1
  have key := htw hp _ z'.G H (s.φ κ0 - s.φ x1) d hH.1 fun σ u hσ => ?_
  · exact s.φ.injective (sub_eq_zero.mp key)
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ ij ∈ (Set.univ : Set (Fin (d + 1) × Fin (d + 1))),
      ij.1 ≠ ij.2 ∧ ∀ b ∈ B, σ ij.1 (io N b) = σ ij.2 (io N b) := hd.mono fun N h => by
    obtain ⟨i, j, h⟩ := h σ u hσ
    exact ⟨(i, j), trivial, h⟩
  obtain ⟨⟨i, j⟩, -, hij⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp h1
  refine ⟨i, j, hij.exists.choose_spec.1, ?_⟩
  have hu : (u j)⁻¹ * u i ∈ H := H.mul_mem (H.inv_mem (hσ j).1) (hσ i).1
  have hov : z'.G.IsIsometricAutomorphismOver ((σ j)⁻¹ * σ i) (((u j)⁻¹ * u i : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := ov_inv_mul z'.G (hσ i).2 (hσ j).2
  have hi : ∀ a, σ j (((σ j)⁻¹ * σ i) a) = σ i a := fun a => by rw [← RingAut.mul_apply, mul_inv_cancel_left]
  generalize (σ j)⁻¹ * σ i = τ at hov hi
  have huw : u i = u j * ((u j)⁻¹ * u i) := by group
  generalize (u j)⁻¹ * u i = w at hu hov huw
  let w0 : X.H0 := ⟨w, hH.2.1 hu⟩
  let w1 : A.G1 := ⟨w, (A.mem w).mp w0.2⟩
  have hρ : A.ρ1 w1 = X.ρ w0 := A.res w0 w1 rfl
  have h2 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ e : T.E, ((e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M'.V ∧ (e : ArithSemidirectProduct₂AtEveryPrime A).right = w1 ∧
      ∀ a, τ (io N a) = io N (T.act e a)) ∧
      z'.G.io (chi p w) * τ (x N) - x N = - betaAtShiftedPointAtEveryPrime s N (M'.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left) := by
    filter_upwards [hij, hsec] with N a b
    obtain ⟨e, e1, e2, e3, e4⟩ := b τ w hu hov fun b hb => (σ j).injective (by rw [hi]; exact a.2 b hb)
    exact ⟨e, ⟨e1, Subtype.ext e2, e3⟩, e4⟩
  obtain ⟨e, he⟩ := h2.choice
  obtain ⟨e0, a1, a2, a3, a4⟩ := exists_limit_element_preserving_place_atEveryPrime T.toPre0AtEveryPrime M'.ex.1 O 𝒰 io hio τ hov.1 w1 e (he.mono fun N h => h.1)
  have b1 := twisted_difference_limit_atEveryPrime s hle h0 𝒰 hF x _ _ hx τ hov.1 _ _ a3 a1 (he.mono fun N h => ⟨h.1.1, h.2⟩)
  have hk : ∀ a ∈ M'.V, A.ρ1 (e0 : ArithSemidirectProduct₂AtEveryPrime A).right a ∈ M'.V := fun a ha => by
    rw [a2, hρ]; exact (hH.2.2.1 w0 hu a).mpr ha
  have b2 := AbsoluteGrothendieck.SmoothCurveNoNode.R.stabiliser_normalises_cusp_group_atEveryPrime descentField1 T hy hVU hyV hv hν hνV hm hI e0 a4 a1 hk
  have b3 := hle (M'.V.mul_mem (M'.V.mul_mem (M'.V.inv_mem hv) a1) (hk v hv))
  rw [a2, hρ] at b2 b3
  have b4 := twisted_difference_moved_cusp_class_atEveryPrime s hle hH τ w0 hu hov α hv a1 (hα w0 hu _ b3 b2)
  have b5 : z'.G.io (chi p w) * τ (s.φ κ0 - s.φ x1) = s.φ κ0 - s.φ x1 := by
    rw [map_sub]
    linear_combination b1 - b4
  have b6 := congrArg (σ j) b5
  rw [map_mul, hi, (hσ j).2.2.1, smul_chi] at b6
  rw [← b6, huw, Subgroup.coe_mul, chi_mul₂, map_mul, mul_assoc]

end

end AbsoluteGrothendieck.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.key_branches_through_one_class_atEveryPrime (h : InAtEveryPrime p) (h71 : CuspClassMultiplicityOneAtEveryPrime p) (h3 : AbsoluteGrothendieck.SmoothCurveNoNode.R.HyperplanePointGivesBlockAtEveryPrime p) (hge : GeneratorsOpenStabiliserAtEveryPrime p) (htw : TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p)
    (descentField1 : CentraliserPropertiesAtEveryPrime p) (hpow : PadicPowersAtEveryPrime p) (hper : PerfectnessStatementAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (hl : LimitProperties)
    (hn : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], HyperplanePointsTendToPlace (Qb p) M ∧ OrbitCountBound (Qb p) M) :
    AbsoluteGrothendieck.SmoothCurveNoNode.KeyBranchesThroughOneClassAtEveryPrime p := by
  classical
  intro X A c0 c t N hn2 hat hI hN
  obtain ⟨U, y, M, z, α, H, hU, hUN, hMU, hyM, hy, hz, hab0, hfac, hm1, hH, hα⟩ := h71 X A c0 c t N hat hI hN
  obtain ⟨M', z', s, hk, hfull, hz', -⟩ := h.stepEx X A M z hz 0
  have hV : ∀ v, v ∈ M'.V ↔ v ∈ M.V := fun v => by
    rw [s.hV v, hk]
    simp
  have hle : M'.V ≤ M.V := fun v hv => (hV v).mp hv
  have hVo : IsOpen (M'.V : Set X.F) := M'.ex.1
  obtain ⟨⟨μ0, h0, hsep⟩, ⟨C, hC⟩, -⟩ := h.step X M M' z z' s
  have hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.scale N).Fine μ C := fun μ a b =>
    (hC μ a fun κ κ' c1 c2 c3 => hsep κ κ' c1 c2 (c3.trans b)).filter_mono Nat.hyperfilter_le_atTop
  choose XX hXX using fun i => (h.cl X M' (s.pt i)).2.2.2.1
  refine ⟨M', M'.d + 1, z'.G, fun i => - (s.pt i).eta (Classical.epsilon fun x0 => x0 ∈ XX i ∧
    (s.scale i).Clu x0 (∑ j, z.G.θ j * z.G.io (α j))), hfull, hle.trans (hMU.trans hUN), ?_⟩
  intro T h2 O v d hv hd hmv hdI
  have hvt : v * (t * X.x c * t⁻¹) * v⁻¹ = v * t * X.x c * (v * t)⁻¹ := by group
  rw [hvt] at hdI
  obtain ⟨ν, hν, hν1, hνV, hνm, hνI⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_generator_at_branch_point_atEveryPrime h.gal descentField1 T hVo hd hmv hdI
  haveI := (h.gal X A T.toPre0AtEveryPrime M'.V hVo).1
  have hw := (hsp X A M' z' hz').1
  choose g hg using fun l => AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_tower_form_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T hVo (hw l)
  have hνy : ν ∈ Cyc (v * y * v⁻¹) := by
    rw [cyc_conj_iff, hy]
    rw [← hvt, cyc_conj_iff] at hνI
    exact ⟨hνI, hMU (hle (M'.V.mul_mem (M'.V.mul_mem (M'.V.inv_mem hv) hνV) hv))⟩
  have hy' : v * y * v⁻¹ ∈ M'.V := (hV _).mpr (hab0 v (hMU (hle hv))).1
  obtain ⟨a, ha⟩ := (hpow X _ ν).1.mp hνy
  have ha0 : GaussFieldAbelConverse.zc p a ≠ 0 := fun h1 => by
    have h4 : a = 0 := by
      have h5 : ((a : ℤ_[p]) : ℚ_[p]) = 0 := (algebraMap ℚ_[p] ℂ_[p]).injective (h1.trans (map_zero _).symm)
      exact Subtype.ext h5
    exact hν1 ((hpow X _ ν).2.1 (h4 ▸ ha))
  have hpw : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A M'.V, w ν = GaussFieldAbelConverse.zc p a * w (v * y * v⁻¹) := fun w hw => by
    simpa using (hpow X _ ν).2.2 a M'.V w ha hVo hw.1 hw.2.1 1 (by simpa using hy') hνV
  have hold : ∀ j ∈ Set.range s.ι, form (z'.c j) (M'.ab ν) = 0 := by
    rintro _ ⟨j, rfl⟩
    have h4 := hpw _ (hw (s.ι j))
    rw [h4, s.hc, ← s.hπ _ hy', (hab0 v (hMU (hle hv))).2]
    simp [form]
  have hnew : ∃ l, form (z'.c l) (M'.ab ν) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he, h4⟩ := (h.cl X M' z').2.1
    have h5 := h4 (M'.ab ν)
    simp only [PtAtEveryPrime.β, hcon, map_zero, mul_zero, Finset.sum_const_zero, norm_zero] at h5
    have h6 : ‖M'.ab ν‖ ≤ 0 := by
      by_contra h7
      exact absurd h5 (not_le.mpr (mul_pos he (not_le.mp h7)))
    exact hν1 (hper X A M' hn2 hfull ν hνV ⟨c, _, hνI⟩ (norm_le_zero_iff.mp h6))
  have hne : ∃ j ∈ Set.range s.ι, g j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hwN, g1, hg1, hg0, hwν⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_ne_zero_form_killing_generator_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T hVo hN (hle.trans (hMU.trans hUN)) h2 hν
    obtain ⟨hwU, -⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_restrict_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T hN hwN hg1 hU hUN
    obtain ⟨hwM, -⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_restrict_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T hN hwN hg1 M.ex.1 (hMU.trans hUN)
    obtain ⟨hwV, hgV⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_restrict_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T hN hwN hg1 hVo (hle.trans (hMU.trans hUN))
    have h4 : w y = 0 := by
      have h5 := hpw w hwV
      rw [hwν] at h5
      have h6 := (mul_eq_zero.mp h5.symm).resolve_left ha0
      have hyV := (hV y).mpr hyM
      have h7 := hwV.2.1 _ hy' v hv
      rw [inv_mul_cancel_right, hwV.2.1 v hv y hyV, h6] at h7
      simpa using h7
    obtain ⟨b, hb⟩ := (hsp X A M z hz).2 w hwM (Or.inr (hfac w hwU h4))
    have h5 := (AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_sum_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T hVo (fun j => hw (s.ι j)) (fun j => hg (s.ι j)) b Finset.univ).2
    have h6 := AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_unique_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T hVo hwV hgV (characterDifferential_congr_atEveryPrime _ h5 fun u hu => by
      rw [hb u (hle hu)]
      exact Finset.sum_congr rfl fun j _ => by rw [s.hc, ← s.hπ _ hu])
    exact hg0 (h6.trans (Finset.sum_eq_zero fun j _ => by rw [hcon _ ⟨j, rfl⟩, mul_zero]))
  obtain ⟨io, hio1, hio2, hio3⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_points_tendsto_branch_place_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) hl T z' (hn _).1 hw hg _ hν hold hnew hne
  obtain ⟨B, U1, hB0, hB⟩ := hge X A T.toPre0AtEveryPrime M'.V (Finset.univ.image g) hVo fun b hb => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hb
    exact AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T hVo (hw l) (hg l)
  obtain ⟨U2, hU2, -⟩ := (h.cl X M' z').2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ (U2 ⊓ H) : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB.1.inter (hU2.1.inter hH)
  have hB' := gens_of_le_of_isOpen_atEveryPrime _ hB hUo inf_le_left
  have hG' := grp_of_le_of_isOpen_atEveryPrime z' hU2 hUo (inf_le_right.trans inf_le_left)
  obtain ⟨j0, -, hj0⟩ := hne
  obtain ⟨dd, hdd⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_two_auts_agree_on_generators_atEveryPrime T z'.G (hn _).2 (fun l => ⟨g l, AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T hVo (hw l) (hg l)⟩)
    (fun h1 => hj0 (congrArg Subtype.val (congrFun h1 j0))) (Set.range s.ι) B _ hB'
    fun l => hB0 (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hc3 := hio2.mono fun i hi => h3 X A T M' (s.pt i) _ B _ (io i) (alg_scale_atEveryPrime z' _ i hz')
    (AbsoluteGrothendieck.SmoothCurveNoNode.R.omZ_scale_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T z' hw hg _ i) (fun h1 => hj0 ((mul_eq_zero.mp (congrFun h1 j0)).resolve_left
      ((map_ne_zero _).mpr (scaledLatticeFactor_ne_zero _ i j0)))) hB' (scale_grp_atEveryPrime z' _ i hG') (hio1 i) hi
  obtain ⟨x, hx⟩ := Eventually.choice (β := z'.G.CC) hc3
  obtain ⟨q, hq⟩ := Eventually.choice (β := z'.G.De → X.F) hx
  obtain ⟨κ0, hκ1, hκ2⟩ := exists_limit_of_nearest_classes_atEveryPrime h.cl s h0 _ hF x (hq.mono fun i hi => hi.1)
  have hpar := AbsoluteGrothendieck.SmoothCurveNoNode.R.limit_class_eq_cusp_class_atEveryPrime htw descentField1 T s hle h0 _ hF hy (hle.trans hMU) ((hV y).mpr hyM) hv hν1 hνV hνm hνI α hG'
    (fun σ hσ => hα σ hσ.2.2) io hio3 B dd (hio2.mono fun i hi => hdd i (io i) (hio1 i) hi) x κ0 hκ1
    (hq.mono fun i hi => hi.2.2.2)
  refine ⟨io, q, ?_, hio3⟩
  filter_upwards [hq, hκ2, hF μ0 h0 le_rfl] with i a1 a2 a3
  obtain ⟨κ, b1, b2⟩ := a2
  have b3 := eta_eq_of_over_multiplicity_one_class_atEveryPrime h.cl (s.scale i) hk a3 (XX i) (hXX i) _ hm1 (x i) a1.1 κ (eqv_beta_trans₂_atEveryPrime z ⟨_, hpar⟩ b1) b2
  refine ⟨a1.2.1, ?_⟩
  exact (neg_eq_iff_eq_neg.mp (a1.2.2.1.symm.trans b3))

end

end AbsoluteGrothendieck.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.form_pullback_at_point_atEveryPrime (h : InAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (z : PtAtEveryPrime M) (hz : z.Alg A)
    {g : Fin (M.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC} {q : G.De → X.F}
    (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (hx : io T.x ∈ L)
    (j : Fin (M.d + 1)) (k : Fin n) :
    G.frm (z.c j) (fun i => G.hy (fun δ => M.ab (q δ)) i k) * G.θ k = io (g j) * D k (io T.x) := by
  haveI := (h.gal X A T.toPre0AtEveryPrime M.V M.ex.1).1
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  have h1 := (((((AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) X A T M.V M.ex.1).1 _ ((hsp X A M z hz).1 j)).2 _ (hg j)).1 _ (z.c j) M.ab hP.2.2.1
    (fun _ _ => rfl) n G io q L x0 F hL D hq.1 hq.2.1 hx hD hq.2.2.2).2 k
  simpa using h1

end

end AbsoluteGrothendieck.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.pt_cntAlg_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : AbsoluteGrothendieck.SmoothCurveNoNode.ConnectingDifferentialPropertiesAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (z : PtAtEveryPrime M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)] (hc : OrbitCountBound (Qb p) (T.M M.V))
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V) {g : Fin (M.d + 1) → T.KK}
    (h : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (hne : g ≠ 0) (io : T.KK →+* z.G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) (L : Subfield z.G.CC)
    (hL : ∀ c : Qb p, z.G.io (algebraMap (Qb p) ℂ_[p] c) ∈ L) (hθ : ∀ j, z.G.θ j ∈ L) :
    ∀ a ∈ T.M M.V, isAlgebraicOverSubfield L (io a) := by
  classical
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime hg ho T hV (hw l) (h l)⟩
  obtain ⟨m, f, hf, hsp⟩ : ∃ (m : ℕ) (f : Fin m → T.M M.V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g0) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g0)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g0)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g0))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · refine (hne (funext fun l => ?_)).elim
      have : g0 l ∈ Submodule.span (Qb p) (Set.range f) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      have h1 : g0 l = 0 := by simpa using this
      have h2 := congrArg (fun y : T.M M.V => (y : T.KK)) h1
      simpa [g0] using h2
    · exact hpos
  let φ : T.M M.V →ₐ[Qb p] z.G.CC := { io.comp (algebraMap (T.M M.V) T.KK) with commutes' := hio }
  obtain ⟨-, -, halg⟩ := hc z.G.CC (M.d + 1) m g0 z.G.θ f (algebraicIndependent_theta_over_algClosure z.G) hf hm hsp
  have hφ : φ ∈ HyperplanePointSet (Qb p) g0 z.G.θ := h0
  intro a ha
  exact halg φ hφ L hL hθ ⟨a, ha⟩

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.coordinate_not_mem_constants_of_hyperplane_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : AbsoluteGrothendieck.SmoothCurveNoNode.ConnectingDifferentialPropertiesAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (z : PtAtEveryPrime M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)]
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V) {g : Fin (M.d + 1) → T.KK}
    (h : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (hne : g ≠ 0) (io : T.KK →+* z.G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) : io T.toPre0AtEveryPrime.x ∉ z.G.C' := by
  classical
  intro hx
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  let E : IntermediateField (Qb p) T.KK := (z.G.C'.comap io).toIntermediateField fun s => by
    rw [Subfield.mem_comap, hio]
    exact (z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hle : IntermediateField.adjoin (Qb p) {algebraMap (RatFunc (Qb p)) T.KK RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr hx
  have hr : ∀ r : RatFunc (Qb p), io (algebraMap (RatFunc (Qb p)) T.KK r) ∈ z.G.C' := fun r =>
    hle (pt_rat r)
  have hmem : ∀ j, io (g j) ∈ z.G.C' := by
    intro j
    refine pt_mem_of_alg _ z.G.C'_alg ?_
    let g0 : T.M M.V := ⟨g j, AbsoluteGrothendieck.SmoothCurveNoNode.R.tower_form_mem_field_atEveryPrime hg ho T hV (hw j) (h j)⟩
    obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) g0
    let ψ : T.M M.V →+* z.G.CC := io.comp (algebraMap (T.M M.V) T.KK)
    refine ⟨Q.map (ψ.comp (algebraMap (RatFunc (Qb p)) (T.M M.V))), (hQm.map _).ne_zero, fun n => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hr _
    · rw [Polynomial.eval_map, show io (g j) = ψ g0 from rfl, ← Polynomial.hom_eval₂, hQ, map_zero]
  have hli := (algebraicIndependent_theta_over_constants z.G (k := z.G.C') fun c => c.2).linearIndependent
  have hz := Fintype.linearIndependent_iff.mp hli (fun j => ⟨io (g j), hmem j⟩) (by
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl)
  refine hne (funext fun j => ?_)
  have := congrArg Subtype.val (hz j)
  exact io.injective (by simpa using this)

end

end AbsoluteGrothendieck.TowerFormsPoints.PT

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.TowerFormsPoints.PT in
theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.hyperplanePointGivesClass_of_span_atEveryPrime (h : InAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (hge : GeneratorsOpenStabiliserAtEveryPrime p) : AbsoluteGrothendieck.SmoothCurveNoNode.R.HyperplanePointGivesBlockAtEveryPrime p := by
  classical
  intro X A T M z g B U io hAlg hOm hg0 hThetaQuotientGenerators hGrp hOvK hθ
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  have := (h.gal X A T.toPre0AtEveryPrime M.V hV).1
  have hw := (hsp X A M z hAlg).1
  have hyp169 := pt_H0_le z.G U
  have hCFF : ∀ c ∈ z.G.C', c ∈ z.G.FF := fun c hc => by
    rw [← SetLike.mem_coe, z.G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Set.mem_union_left _ hc))
  have hx0 : isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io T.x) := by
    have h1 := AbsoluteGrothendieck.SmoothCurveNoNode.R.pt_cntAlg_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T z (FunctionFieldLemmas.orbitCountBound_of_functionField _ _) hw hOm hg0 io hOvK hθ
      (Subfield.closure ((fixedConstantsThetaField z.G U : Set z.G.CC) ∪
        Set.range fun c : Qb p => z.G.io (algebraMap (Qb p) ℂ_[p] c)))
      (fun c => Subfield.subset_closure (Set.mem_union_right _ ⟨c, rfl⟩))
      (fun j => Subfield.subset_closure (Set.mem_union_left _ (pt_θ_H0 z.G U j)))
      T.x ((T.M M.V).algebraMap_mem RatFunc.X)
    exact pt_alg_trans _ _ (by rintro _ ⟨c, rfl⟩; exact isAlgebraicOverSubfield_fixedConstantsThetaField z.G U c) h1
  have hMH0 : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ T.M V', isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io b) :=
    fun V' hV' => isAlgebraicOverSubfield_embedding_of_coordinate_atEveryPrime h.gal T.toPre0AtEveryPrime hV' z.G io hOvK _ hx0 (isAlgebraicOverSubfield_fixedConstantsThetaField z.G U)
  have hnotC := AbsoluteGrothendieck.SmoothCurveNoNode.R.coordinate_not_mem_constants_of_hyperplane_atEveryPrime h.gal (AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) T z hw hOm hg0 io hOvK hθ
  obtain ⟨x0, F, hL, hx0a, hSin, hyp515⟩ := DerivationsRegularForms.exists_primitive_element_gaussField z.G (fixedConstantsThetaField z.G U) hyp169 (B.image io) (by
    intro s hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    exact hMH0 M.V hV b (hThetaQuotientGenerators.2.1 b hb))
  let Ar : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL) :=
    { io := z.G.io
      io_norm := z.G.io_norm
      memIffMemRangeEmbedding := z.G.memIffMemRangeEmbedding
      U := U
      U_open := hGrp.1
      H0 := fixedConstantsThetaField z.G U
      H0_eq := rfl
      x_alg := hx0a
      H := Subfield.closure ((fixedConstantsThetaField z.G U : Set z.G.CC) ∪ {x0})
      H_eq := rfl
      H_le := Subfield.closure_mono (Set.union_subset_union_left _ fun a ha => hyp169 ha) }
  have hBH : ∀ b ∈ B, io b ∈ Ar.H := fun b hb => hSin _ (Finset.mem_image_of_mem io hb)
  have hHalg : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ T.M V', isAlgebraicOverSubfield Ar.H (io b) := by
    intro V' hV' b hb
    obtain ⟨q, hq0, hq, hqs⟩ := hMH0 V' hV' b hb
    exact ⟨q, hq0, fun k => Subfield.subset_closure (Set.mem_union_left _ (hq k)), hqs⟩
  have hxL : io T.x ∈ Subfield.closure ((z.G.FF : Set z.G.CC) ∪ {x0}) := by
    let E' : IntermediateField (Qb p) T.KK :=
      ((Subfield.closure ((z.G.FF : Set z.G.CC) ∪ {x0})).comap io).toIntermediateField fun s => by
        rw [Subfield.mem_comap, hOvK]
        exact Subfield.subset_closure (Set.mem_union_left _ (hCFF _ ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)))
    have hle : IntermediateField.adjoin (Qb p) (B : Set T.KK) ≤ E' :=
      IntermediateField.adjoin_le_iff.mpr fun b hb => Ar.H_le (hBH b hb)
    exact hle (hThetaQuotientGenerators.2.2.1 _ ((T.M M.V).algebraMap_mem RatFunc.X))
  obtain ⟨⟨res, hres⟩, -, -, -, hR⟩ := h.res p z.G.CC (z.G.ext hL) Ar
  obtain ⟨-, hR1, -, -, hR5, -⟩ := hR res hres
  choose E hE1 hE2 hE3 using fun σ : isometricAutFixing Ar.H => pt_lift_atEveryPrime h.gal T.toPre0AtEveryPrime hV hThetaQuotientGenerators z.G io hOvK σ.1 (res σ) (res σ).2
    (fun a => hres σ a) fun b hb => σ.2.2 _ (hBH b hb)
  let cc : RingAut z.G.CC → X.F := fun σ => if hσ : σ ∈ isometricAutFixing Ar.H then (E ⟨σ, hσ⟩ : ArithSemidirectProduct₂AtEveryPrime A).left else 1
  have hcc : ∀ σ : isometricAutFixing Ar.H, cc σ.1 = (E σ : ArithSemidirectProduct₂AtEveryPrime A).left := fun σ => dif_pos σ.2
  have hmul : ∀ σ τ, E (σ * τ) = E σ * E τ := fun σ τ => pt_lift_uniq_atEveryPrime T.toPre0AtEveryPrime z.G io (σ * τ).1 _ _ (hE3 _) fun a => by
    rw [map_mul, RingAut.mul_apply, ← hE3, ← hE3]
    rfl
  obtain ⟨-, hP⟩ := h.pt X M z _ x0 F hL Ar res cc rfl hres hGrp (fun σ => hcc σ ▸ hE1 σ)
    (fun σ τ u hu => by
      rw [hcc, hcc, hcc, hmul, Subgroup.coe_mul, SemidirectProduct.mul_left, A.res u _ ((hE2 σ).trans (by rw [hu]))])
    fun W hW => by
      simp only [hcc]
      exact pt_fact_atEveryPrime h.gal hge T.toPre0AtEveryPrime z.G io hOvK _ Ar rfl res hres hR5 hGrp.2.1 hHalg E hE2 hE3 W hW
  have hmem : ∀ σ : RingAut z.G.CC, (∀ a, ‖σ a‖ = ‖a‖) → (∀ a ∈ fixedConstantsThetaField z.G U, σ a = a) → (∀ b ∈ B, σ (io b) = io b) →
      σ ∈ isometricAutFixing Ar.H := fun σ h1 h2 h3 => ⟨h1, pt_fix_closure σ _ (by
    rintro a (ha | ha)
    · exact h2 a ha
    · rw [Set.mem_singleton_iff.mp ha]
      refine pt_fix_closure σ _ ?_ x0 hyp515
      rintro s (hs | hs)
      · exact h2 s hs
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        exact h3 b hb)⟩
  have hup : ∀ s, isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) s → isAlgebraicOverSubfield z.G.FF s := fun s ⟨q, a1, a2, a3⟩ =>
    ⟨q, a1, fun k => hyp169 (a2 k), a3⟩
  have hpt : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io fun δ => cc δ.1 := by
    refine ⟨hOvK, hnotC, hup _ hx0, B.image io, fun s hs => ?_, fun σ hσ => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact hup _ (hMH0 M.V hV b (hThetaQuotientGenerators.2.1 b hb))
    · have h1 := hmem σ.1 σ.2.1 (fun a ha => σ.2.2 a (hyp169 ha)) fun b hb => hσ _ (Finset.mem_image_of_mem io hb)
      have h2 := pt_res_eq Ar res hres ⟨σ.1, h1⟩ 1 fun a => by
        refine (σ.2.2 _ (hCFF _ ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))).trans ?_
        exact congrArg z.G.io (one_smul (padicAbsGaloisGroup p) a).symm
      have h3 : (E ⟨σ.1, h1⟩ : ArithSemidirectProduct₂AtEveryPrime A).right = 1 := Subtype.ext ((hE2 _).trans (by rw [h2]; rfl))
      have h4 : (SemidirectProduct.inl (E ⟨σ.1, h1⟩ : ArithSemidirectProduct₂AtEveryPrime A).left : ArithSemidirectProduct₂AtEveryPrime A) = E ⟨σ.1, h1⟩ := by
        ext
        · rfl
        · rw [h3]; rfl
      have h5 : (E ⟨σ.1, h1⟩ : ArithSemidirectProduct₂AtEveryPrime A).left ∈ T.D := by
        change SemidirectProduct.inl _ ∈ T.E
        rw [h4]
        exact (E _).2
      have h6 : cc σ.1 = (E ⟨σ.1, h1⟩ : ArithSemidirectProduct₂AtEveryPrime A).left := hcc ⟨σ.1, h1⟩
      beta_reduce
      rw [h6]
      refine ⟨⟨h5, hE1 _⟩, fun a => ?_⟩
      rw [geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime h5, show (⟨_, h5⟩ : T.E) = E ⟨σ.1, h1⟩ from Subtype.ext h4]
      exact hE3 ⟨σ.1, h1⟩ a
  obtain ⟨D, hD⟩ := ((h.hy _ M.h z.G).2.2 _ x0 F hL).1
  have hpull := AbsoluteGrothendieck.SmoothCurveNoNode.R.form_pullback_at_point_atEveryPrime h hsp T z hAlg hOm z.G hpt hL hD hxL
  have hθ0 : ∀ k, z.G.θ k ≠ 0 := fun k h0 => by simpa [h0] using norm_theta_eq_one₂ z.G k
  obtain ⟨x, a1, a2, a3⟩ := hP (fun h0 => by
      obtain ⟨k, hk⟩ := (((h.pnt X A T.toPre0AtEveryPrime).2 _ z.G io hOvK hnotC).2 _ x0 F hL D hxL hD).1
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hg0
      have h1 := hpull j k
      rw [h0] at h1
      exact mul_ne_zero ((map_ne_zero io).mpr hj) hk (by simpa [GaussField₂.frm] using h1.symm))
    fun k => by
      refine mul_right_cancel₀ (hθ0 k) ?_
      rw [Finset.sum_mul, zero_mul]
      simp only [mul_assoc, hpull]
      simp only [← mul_assoc, ← Finset.sum_mul, hθ, zero_mul]
  refine ⟨x, _, a1, hpt, a2, fun σ u hu hov hB => ?_⟩
  have h1 := hmem σ hov.1 (pt_fix_H0 z.G U σ u hu hov) hB
  have h2 := pt_res_eq Ar res hres ⟨σ, h1⟩ u hov.2.1
  have h3 := a3 ⟨σ, h1⟩
  rw [h2, hcc] at h3
  exact ⟨E ⟨σ, h1⟩, hE1 _, (hE2 _).trans (by rw [h2]), hE3 ⟨σ, h1⟩, h3⟩

end

end AbsoluteGrothendieck.TowerFormsPoints.KY

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.pullback_agree_of_same_class_atEveryPrime (h : InAtEveryPrime p) (hSp : AlgebraicFormsSpanAtEveryPrime p) (M : ModAtEveryPrime X) (hfull : M.IsFull) {n : ℕ} (G : GaussField₂ p n)
    (T T' : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (q q' : G.De → X.F)
    (hP : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) (hP' : IsPtAtEveryPrime T'.toPre0AtEveryPrime M.V G io' q')
    (hE : G.hy (fun δ => M.ab (q δ)) = G.hy (fun δ => M.ab (q' δ)))
    (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    (D : Fin n → G.CC → G.CC) (hx : io T.x ∈ L) (hx' : io' T'.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A M.V) {g : T.KK} {g' : T'.KK} (hg : T.IsFormOfHomomorphism M.V w g)
    (hg' : T'.IsFormOfHomomorphism M.V w g') (k : Fin n) : io g * D k (io T.x) = io' g' * D k (io' T'.x) := by
  have hMV : IsOpen (M.V : Set X.F) := M.ex.1
  obtain ⟨c, hc⟩ := exists_form_ab_eq_of_weightOne_atEveryPrime h hSp M hfull hw
  haveI := (h.gal X A T.toPre0AtEveryPrime M.V hMV).1
  have d1 := ((((AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) X A T M.V hMV).1 w hw).2 g hg).1 M.h c M.ab (forall_isHom_ab_atEveryPrime M) hc
    n G io q L x0 F hL D hP.1 hP.2.1 hx hD hP.2.2.2
  haveI := (h.gal X A T'.toPre0AtEveryPrime M.V hMV).1
  have d2 := ((((AbsoluteGrothendieck.SmoothCurveNoNode.R.om1AtEveryPrime p) X A T' M.V hMV).1 w hw).2 g' hg').1 M.h c M.ab (forall_isHom_ab_atEveryPrime M) hc
    n G io' q' L x0 F hL D hP'.1 hP'.2.1 hx' hD hP'.2.2.2
  have e1 := d1.2 k
  have e2 := d2.2 k
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul] at e1 e2
  rw [← e1, ← e2, hE]

end

end AbsoluteGrothendieck.TowerFormsPoints.S8

end

section

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_factor_pair_of_same_class_atEveryPrime (h : InAtEveryPrime p) (hSp : AlgebraicFormsSpanAtEveryPrime p) (hFL : FiniteSetInFiniteExtension p) (M : ModAtEveryPrime X) (hfull : M.IsFull) {n : ℕ}
    (G : GaussField₂ p n) (T T' : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (q q' : G.De → X.F)
    (hP : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) (hP' : IsPtAtEveryPrime T'.toPre0AtEveryPrime M.V G io' q')
    (hE : G.hy (fun δ => M.ab (q δ)) = G.hy (fun δ => M.ab (q' δ))) :
    ∃ α β : G.CC, α ≠ 0 ∧ ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHomomorphismsAtEveryPrime A M.V → T.IsFormOfHomomorphism M.V w g →
      T'.IsFormOfHomomorphism M.V w g' → io g * α = io' g' * β := by
  classical
  obtain ⟨L, x0, F, hL, D, hsub, hD, -, hnz⟩ := hFL n G {io T.x, io' T'.x} (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hP.2.2.1
    · rw [Finset.mem_singleton.mp hs]; exact hP'.2.2.1)
  have hx : io T.x ∈ L := hsub _ (Finset.mem_insert_self _ _)
  have hx' : io' T'.x ∈ L := hsub _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨k, hk⟩ := hnz _ hx hP.2.1
  exact ⟨_, _, hk, fun w g g' hw hg hg' =>
    AbsoluteGrothendieck.SmoothCurveNoNode.R.pullback_agree_of_same_class_atEveryPrime h hSp M hfull G T T' io io' q q' hP hP' hE L x0 F hL D hx hx' hD hw hg hg' k⟩

end

end AbsoluteGrothendieck.TowerFormsPoints.S8

end

namespace AbsoluteGrothendieck.SmoothCurveNoNode.R
open AbsoluteGrothendieck.TowerFormsPoints
variable (p : ℕ) [Fact p.Prime]

theorem c31AtEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) : HyperplanePointGivesBlockAtEveryPrime p := hyperplanePointGivesClass_of_span_atEveryPrime h (algebraicFormsSpan_holds₉_atEveryPrime p h) (generatorsOpenStabiliser_holds₄_atEveryPrime p h)

theorem key1AtEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) : KeyBranchesThroughOneClassAtEveryPrime p :=
  key_branches_through_one_class_atEveryPrime h (cuspClassMultiplicityOne_holds_atEveryPrime p h) (c31AtEveryPrime p h) (generatorsOpenStabiliser_holds₄_atEveryPrime p h) (twistedConjugationAction_holds₆_atEveryPrime p h) (genusZeroGroupCentreless_holds_atEveryPrime p h) (padicPowers_holds₃_atEveryPrime p) (perfectnessStatement_holds₃_atEveryPrime p h)
    (algebraicFormsSpan_holds₉_atEveryPrime p h) limitSetNonemptyStable_holds₂ fun M => ⟨hyperplanePointsTendToPlace_holds _ M, orbitCountBound_holds₅ _ M⟩

end AbsoluteGrothendieck.SmoothCurveNoNode.R
