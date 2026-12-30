import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.DiscretePoints
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
open BoundedContinuousFunction
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X)
variable (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p)

def boundedUnramifiedFunctionsAtEveryPrime : Subalgebra ℚ_[p] (boundedChartFunctions c) where
  carrier := {a | ∃ f ∈ c.Rb, ∀ V : c.Y, a V = algebraMap (Qb p) ℂ_[p] (X.ev V f)}
  mul_mem' := fun ⟨f, hf, h⟩ ⟨g, hg, k⟩ => ⟨f * g, (boundedUnramifiedSubring₂AtEveryPrime c ev hp).mul_mem hf hg, fun V => by
    rw [bas_ev_mul_atEveryPrime ev hp V.2.1 (hf.2.choose_spec V V.2).1 (hg.2.choose_spec V V.2).1, map_mul, ← h, ← k]; rfl⟩
  add_mem' := fun ⟨f, hf, h⟩ ⟨g, hg, k⟩ => ⟨f + g, (boundedUnramifiedSubring₂AtEveryPrime c ev hp).add_mem hf hg, fun V => by
    rw [bas_ev_add_atEveryPrime ev hp V.2.1 (hf.2.choose_spec V V.2).1 (hg.2.choose_spec V V.2).1, map_add, ← h, ← k]; rfl⟩
  algebraMap_mem' q := ⟨X.c (algebraMap _ _ q), const_mem_boundedUnramified_atEveryPrime ev hp _, fun V => by
    rw [bas_ev_c_atEveryPrime ev hp V.2.1, ← IsScalarTower.algebraMap_apply]; rfl⟩

abbrev boundedUnramifiedClosureAtEveryPrime : Subalgebra ℚ_[p] (boundedChartFunctions c) := (boundedUnramifiedFunctionsAtEveryPrime c ev hp).topologicalClosure
variable {c}

def chartPointInvSMulAtEveryPrime (s : c.G) (V : c.Y) : c.Y := ⟨s.1⁻¹ • V.1, bas_smul_Y_atEveryPrime ev hp (inv_mem s.2) V.2⟩

def chartFunctionActionAtEveryPrime (s : c.G) (a : boundedChartFunctions c) : boundedChartFunctions c :=
  ofNormedAddCommGroupDiscrete (fun V => X.res s • a (chartPointInvSMulAtEveryPrime ev hp s V)) ‖a‖ fun V => by rw [norm_padicAbsGalois_smul]; exact a.norm_coe_le_norm _

theorem chartFunctionAction_apply_atEveryPrime (s : c.G) (a : boundedChartFunctions c) (V : discreteChartPoints c) : chartFunctionActionAtEveryPrime ev hp s a V = X.res s • a (chartPointInvSMulAtEveryPrime ev hp s V) := rfl

theorem continuous_chartFunctionAction_atEveryPrime (s : c.G) : Continuous (chartFunctionActionAtEveryPrime ev hp s) := by
  refine (LipschitzWith.mk_one fun a b => (dist_le dist_nonneg).2 fun V => ?_).continuous
  rw [chartFunctionAction_apply_atEveryPrime, chartFunctionAction_apply_atEveryPrime, dist_padicAbsGalois_smul]
  exact dist_coe_le_dist _

theorem chartFunctionAction_mem_boundedUnramifiedClosure_atEveryPrime (s : c.G) (a : boundedUnramifiedClosureAtEveryPrime c ev hp) : chartFunctionActionAtEveryPrime ev hp s a ∈ boundedUnramifiedClosureAtEveryPrime c ev hp := by
  refine Set.MapsTo.closure (s := boundedUnramifiedFunctionsAtEveryPrime c ev hp) (t := boundedUnramifiedFunctionsAtEveryPrime c ev hp) ?_ (continuous_chartFunctionAction_atEveryPrime ev hp s) a.2
  rintro a ⟨f, hf, h⟩
  refine ⟨s.1 f, map_mem_boundedUnramified_atEveryPrime ev hp s.2 hf, fun V => ?_⟩
  have hW := (chartPointInvSMulAtEveryPrime ev hp s V).2
  have h1 := bas_ev_smul_atEveryPrime ev hp hW.1 s.1 (hf.2.choose_spec _ hW).1
  have h2 : s.1 • (chartPointInvSMulAtEveryPrime ev hp s V).1 = V.1 := smul_inv_smul _ _
  rw [h2] at h1
  refine (chartFunctionAction_apply_atEveryPrime ev hp s a V).trans ((congrArg (X.res s • ·) (h (chartPointInvSMulAtEveryPrime ev hp s V))).trans ?_)
  rw [h1]
  exact padicAbsGalois_smul_coe _ _

@[reducible] def boundedUnramifiedClosureActionAtEveryPrime : MulSemiringAction c.G (boundedUnramifiedClosureAtEveryPrime c ev hp) where
  smul s a := ⟨chartFunctionActionAtEveryPrime ev hp s a, chartFunctionAction_mem_boundedUnramifiedClosure_atEveryPrime ev hp s a⟩
  one_smul a := Subtype.ext (BoundedContinuousFunction.ext fun V => by
    have h : chartPointInvSMulAtEveryPrime ev hp 1 V = V := Subtype.ext (by simp [chartPointInvSMulAtEveryPrime])
    change X.res 1 • a.1 (chartPointInvSMulAtEveryPrime ev hp 1 V) = _
    rw [map_one, h]
    exact one_smul (padicAbsGaloisGroup p) _)
  mul_smul s t a := Subtype.ext (BoundedContinuousFunction.ext fun V => by
    have h : chartPointInvSMulAtEveryPrime ev hp (s * t) V = chartPointInvSMulAtEveryPrime ev hp t (chartPointInvSMulAtEveryPrime ev hp s V) := Subtype.ext (by simp [chartPointInvSMulAtEveryPrime, mul_smul])
    change X.res (s.1 * t.1) • a.1 (chartPointInvSMulAtEveryPrime ev hp (s * t) V) = X.res s • X.res t • a.1 (chartPointInvSMulAtEveryPrime ev hp t (chartPointInvSMulAtEveryPrime ev hp s V))
    rw [map_mul, h]
    exact mul_smul (X.res s.1) (X.res t.1) _)
  smul_zero s := Subtype.ext (BoundedContinuousFunction.ext fun _ => smul_zero (X.res s))
  smul_add s _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => smul_add (X.res s) _ _)
  smul_one s := Subtype.ext (BoundedContinuousFunction.ext fun _ => smul_one (X.res s))
  smul_mul s _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => smul_mul' (X.res s) _ _)

def boundedUnramifiedClosureEvalAtEveryPrime (V : c.Y) : boundedUnramifiedClosureAtEveryPrime c ev hp →+* ℂ_[p] where
  toFun a := a.1 V
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem algebraMap_mem_boundedUnramifiedClosure_atEveryPrime (z : ℂ_[p]) : algebraMap ℂ_[p] (boundedChartFunctions c) z ∈ boundedUnramifiedClosureAtEveryPrime c ev hp := by
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact (boundedUnramifiedFunctionsAtEveryPrime c ev hp).isClosed_topologicalClosure.preimage (continuous_algebraMap _ _)
  | ih a => exact subset_closure ⟨X.c a, const_mem_boundedUnramified_atEveryPrime ev hp a, fun V => by rw [bas_ev_c_atEveryPrime ev hp V.2.1]; rfl⟩

open Classical in
def toBoundedUnramifiedClosureAtEveryPrime (f : X.Ω) : boundedUnramifiedClosureAtEveryPrime c ev hp :=
  if h : f ∈ c.Rb then ⟨ofNormedAddCommGroupDiscrete (fun V : c.Y => algebraMap (Qb p) ℂ_[p] (X.ev V f)) h.2.choose fun V =>
    (PadicComplex.norm_extends p _).trans_le (h.2.choose_spec V.1 V.2).2, subset_closure ⟨f, h, fun _ => rfl⟩⟩ else 0

theorem toBoundedUnramifiedClosure_apply_atEveryPrime {f : X.Ω} (h : f ∈ c.Rb) (V : c.Y) : (toBoundedUnramifiedClosureAtEveryPrime ev hp f).1 V = algebraMap (Qb p) ℂ_[p] (X.ev V f) := by
  rw [toBoundedUnramifiedClosureAtEveryPrime, dif_pos h]; rfl

theorem dense_toBoundedUnramifiedClosure_atEveryPrime : Dense (toBoundedUnramifiedClosureAtEveryPrime (c := c) ev hp '' c.Rb) := by
  rw [Subtype.dense_iff]
  refine closure_mono ?_
  rintro a ⟨f, hf, h⟩
  exact ⟨_, ⟨f, hf, rfl⟩, BoundedContinuousFunction.ext fun V => (toBoundedUnramifiedClosure_apply_atEveryPrime ev hp hf V).trans (h V).symm⟩

theorem isUltrametricDist_boundedUnramifiedClosure_atEveryPrime : IsUltrametricDist (boundedUnramifiedClosureAtEveryPrime c ev hp) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b =>
    (norm_le (f := a.1 + b.1) (le_max_of_le_left (norm_nonneg _))).2 fun V =>
      (IsUltrametricDist.norm_add_le_max (a.1 V) (b.1 V)).trans (max_le_max (a.1.norm_coe_le_norm V) (b.1.norm_coe_le_norm V))

def completedChartRingOfFunctionsAtEveryPrime : CompletedChartRing c where
  A := boundedUnramifiedClosureAtEveryPrime c ev hp
  u := isUltrametricDist_boundedUnramifiedClosure_atEveryPrime ev hp
  cp := (boundedUnramifiedFunctionsAtEveryPrime c ev hp).isClosed_topologicalClosure.completeSpace_coe
  ac := boundedUnramifiedClosureActionAtEveryPrime ev hp
  e := boundedUnramifiedClosureEvalAtEveryPrime ev hp
  k := (algebraMap ℂ_[p] (boundedChartFunctions c)).codRestrict (boundedUnramifiedClosureAtEveryPrime c ev hp) (algebraMap_mem_boundedUnramifiedClosure_atEveryPrime ev hp)
  j := toBoundedUnramifiedClosureAtEveryPrime ev hp
  nm a M := by
    have : Nonempty (discreteChartPoints c) := (bas_Y_nonempty_atEveryPrime c ev hp).to_subtype
    exact norm_le_of_nonempty (f := a.1)
  eq s V W a h := by
    have h1 : chartPointInvSMulAtEveryPrime ev hp s W = V := Subtype.ext (by simp [chartPointInvSMulAtEveryPrime, h])
    change X.res s • a.1 (chartPointInvSMulAtEveryPrime ev hp s W) = X.res s • a.1 V
    rw [h1]
  ek _ _ := rfl
  ej _ h V := toBoundedUnramifiedClosure_apply_atEveryPrime ev hp h V
  de := dense_toBoundedUnramifiedClosure_atEveryPrime ev hp

omit ev hp in
theorem completedChartRingExists_of_maximumPrinciple_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime → LaurentPolynomialChartBoundAtEveryPrime → MaximumPrinciple₂AtEveryPrime → CompletedChartRingExistsAtEveryPrime := fun ev _ _ _ _ _ _ hp _ => ⟨completedChartRingOfFunctionsAtEveryPrime ev hp⟩

end ProPGrothendieck.SenTheoryCharts
