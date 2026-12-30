import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
def skR : X.Q →* Module.End ℂ_[p] X.F where
  toFun x := LinearMap.funLeft ℂ_[p] ℂ_[p] (· * x)
  map_one' := LinearMap.ext fun f => funext fun y => congrArg f (mul_one y)
  map_mul' x x' := LinearMap.ext fun f => funext fun y => congrArg f (mul_assoc y x x').symm
def leftTranslation (x : X.Q) : Module.End ℂ_[p] X.F := LinearMap.funLeft ℂ_[p] ℂ_[p] (x * ·)
def actionPullback (e : X.E) : Module.End ℂ_[p] X.F := LinearMap.funLeft ℂ_[p] ℂ_[p] (X.κ e)
@[simp] theorem rightTranslation_apply₃ (x y : X.Q) (f : X.F) : skR x f y = f (y * x) := rfl
@[simp] theorem leftTranslation_apply (x y : X.Q) (f : X.F) : leftTranslation x f y = f (x * y) := rfl
@[simp] theorem actionPullback_apply (e : X.E) (y : X.Q) (f : X.F) : actionPullback e f y = f (X.κ e y) := rfl
variable (X) in
def skA : GeneratorFreeAlgebra X →ₐ[ℚ_[p]] Module.End ℂ_[p] X.F := FreeAlgebra.lift ℚ_[p] fun k => skR (X.z k) - 1
theorem rightDifferenceHom_generator (k : X.I) : skA X (FreeAlgebra.ι ℚ_[p] k) = skR (X.z k) - 1 := FreeAlgebra.lift_ι_apply _ _
theorem sk_pair (t : GeneratorFreeAlgebra X) (f : X.F) (y) : skA X t f y =
    (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) t).coeff.sum fun q c => c • f (y * q) := by
  have : skA X = (MonoidAlgebra.lift ℚ_[p] _ _ skR).comp (FreeAlgebra.lift ℚ_[p] fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) :=
    FreeAlgebra.hom_ext (funext fun k => by simp [skA])
  rw [this, AlgHom.comp_apply, MonoidAlgebra.lift_apply]
  simp [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
theorem symbol_iff_eval_eq_rightDifferenceHom {w : GeometricWordSpace X} {m δ} : HasLeadingTerm₃ w m δ ↔ ∀ f, IsKilledByAugmentationPower ⊤ (m + 2) f → ∀ i, ev w f (X.z i) = skA X (δ i) f 1 := by
  simp only [HasLeadingTerm₃, sk_pair, one_mul]
theorem rightDifferenceHom_leftTranslation (t : GeneratorFreeAlgebra X) (f : X.F) (x y) : skA X t (leftTranslation x f) y = skA X t f (x * y) := by simp only [sk_pair, leftTranslation_apply, mul_assoc]
theorem sk_zero {f : X.F} : IsKilledByAugmentationPower ⊤ 0 f ↔ f = 0 := ⟨fun h => h.2 [] rfl (by simp), fun h => h ▸ (evP ⊤ 0).zero_mem⟩
theorem sk_con {f : X.F} (h : Continuous f) (l) : Continuous (IteratedDifference₂ l f) := by
  induction l with
  | nil => exact h
  | cons x l i => exact (i.comp (continuous_const_mul x)).sub i
theorem iteratedDifference_rightTranslation_sub_one₂ (l) (f : X.F) (x y) : IteratedDifference₂ l ((skR x - 1 : Module.End ℂ_[p] X.F) f) y = IteratedDifference₂ l f (y * x) - IteratedDifference₂ l f y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l i => simp only [IteratedDifference₂, i, mul_assoc]; ring
theorem iteratedDifference_leftTranslation_sub_one (l) (f : X.F) (x) : IteratedDifference₂ l ((leftTranslation x - 1 : Module.End ℂ_[p] X.F) f) = IteratedDifference₂ (l ++ [x]) f := by
  induction l with
  | nil => rfl
  | cons a l i => simp only [List.cons_append, IteratedDifference₂, i]
theorem degreeBelow_rightTranslation_sub_one {c} {f : X.F} (h : IsKilledByAugmentationPower ⊤ (c + 1) f) (x) : IsKilledByAugmentationPower ⊤ c ((skR x - 1 : Module.End ℂ_[p] X.F) f) := by
  refine ⟨(h.1.comp (continuous_mul_const x)).sub h.1, fun l u _ => funext fun y => ?_⟩
  have := congrFun (h.2 ((y * x * y⁻¹) :: l) (by simp [u]) (by simp)) y
  rw [iteratedDifference_rightTranslation_sub_one₂]
  simpa [IteratedDifference₂] using this
theorem degreeBelow_leftTranslation_sub_one {c} {f : X.F} (h : IsKilledByAugmentationPower ⊤ (c + 1) f) (x) : IsKilledByAugmentationPower ⊤ c ((leftTranslation x - 1 : Module.End ℂ_[p] X.F) f) :=
  ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l u _ => (iteratedDifference_leftTranslation_sub_one l f x).trans (h.2 _ (by simp [u]) (by simp))⟩
theorem degreeBelow_succ_of_leftTranslation {c} {f : X.F} (a : Continuous f) (h : ∀ x, IsKilledByAugmentationPower ⊤ c ((leftTranslation x - 1 : Module.End ℂ_[p] X.F) f)) : IsKilledByAugmentationPower ⊤ (c + 1) f := by
  refine ⟨a, fun l u _ => ?_⟩
  obtain rfl | ⟨l, x, rfl⟩ := l.eq_nil_or_concat'
  · simp at u
  · exact (iteratedDifference_leftTranslation_sub_one l f x).symm.trans ((h x).2 l (by simpa using u) (by simp))
theorem degreeBelow_succ_of_rightTranslation_generators {c} {f : X.F} (a : Continuous f) (h : ∀ i, IsKilledByAugmentationPower ⊤ c ((skR (X.z i) - 1 : Module.End ℂ_[p] X.F) f)) : IsKilledByAugmentationPower ⊤ (c + 1) f := by
  refine ⟨a, ?_⟩
  rintro (_ | ⟨x, l⟩) u -
  · simp at u
  have := mem_of_isClosed_of_generators_mem₄ ⟨⟨⟨{q | ∀ y, IteratedDifference₂ l f (y * q) = IteratedDifference₂ l f y}, fun {a b} s t y => by rw [← mul_assoc, t, s]⟩, fun y => by rw [mul_one]⟩,
    fun {a} s y => by rw [← s, inv_mul_cancel_right]⟩ (by
      convert isClosed_iInter fun y => isClosed_eq ((sk_con a l).comp (continuous_const_mul y)) (continuous_const (y := IteratedDifference₂ l f y))
      exact Set.ext fun q => ⟨fun e => Set.mem_iInter.2 e, fun e => (Set.mem_iInter.1 e :)⟩)
    fun i y => sub_eq_zero.1 ((iteratedDifference_rightTranslation_sub_one₂ l f _ y).symm.trans (congrFun ((h i).2 l (by simpa using u) (by simp)) y))
  funext y
  have e := this (y⁻¹ * x * y) y
  rw [← mul_assoc, mul_inv_cancel_left] at e
  exact sub_eq_zero.2 e
theorem sk_one {f : X.F} (h : IsKilledByAugmentationPower ⊤ 1 f) (y) : f y = f 1 := by simpa [sub_eq_zero] using congrFun (sk_zero.1 (degreeBelow_rightTranslation_sub_one h y)) 1
theorem sk_const (a : ℂ_[p]) : IsKilledByAugmentationPower (X := X) ⊤ 1 fun _ => a := degreeBelow_succ_of_leftTranslation continuous_const fun _ => sk_zero.2 (funext fun _ => sub_self a)
variable (X) in
def levelLoweringOperators₂ (n : ℕ) : Submodule ℚ_[p] (Module.End ℂ_[p] X.F) where
  carrier := {U | ∀ c f, IsKilledByAugmentationPower ⊤ c f → IsKilledByAugmentationPower ⊤ (c - n) (U f)}
  zero_mem' _ _ _ := (evP ⊤ _).zero_mem
  add_mem' a b c f h := (evP ⊤ _).add_mem (a c f h) (b c f h)
  smul_mem' r _ a c f h := (evP ⊤ _).smul_of_tower_mem r (a c f h)
theorem mul_mem_levelLoweringOperators {U V : Module.End ℂ_[p] X.F} {n k l} (a : U ∈ levelLoweringOperators₂ X n) (b : V ∈ levelLoweringOperators₂ X k) (e : l ≤ n + k) : U * V ∈ levelLoweringOperators₂ X l := fun c f h =>
  polynomialOnSubgroup_mono (a _ _ (b c f h)) le_rfl (by omega)
theorem one_mem_levelLoweringOperators : 1 ∈ levelLoweringOperators₂ X 0 := fun _ _ h => h
theorem mem_levelLoweringOperators_of_le {U : Module.End ℂ_[p] X.F} {n k} (a : U ∈ levelLoweringOperators₂ X n) (e : k ≤ n) : U ∈ levelLoweringOperators₂ X k := mul_one U ▸ mul_mem_levelLoweringOperators a one_mem_levelLoweringOperators e
theorem apply_eq_zero_of_mem_levelLoweringOperators {U : Module.End ℂ_[p] X.F} {n} (a : U ∈ levelLoweringOperators₂ X n) {f} (h : IsKilledByAugmentationPower ⊤ n f) : U f = 0 := sk_zero.1 (Nat.sub_self n ▸ a n f h)
theorem mem_levelLoweringOperators_one_of_succ {U : Module.End ℂ_[p] X.F} (h : ∀ c f, IsKilledByAugmentationPower ⊤ (c + 1) f → IsKilledByAugmentationPower ⊤ c (U f)) : U ∈ levelLoweringOperators₂ X 1 := by
  rintro (_ | c) f a
  · rw [sk_zero.1 a, map_zero]; exact sk_zero.2 rfl
  · exact h c f a
theorem rightTranslation_sub_one_mem_levelLoweringOperators (x : X.Q) : skR x - 1 ∈ levelLoweringOperators₂ X 1 := mem_levelLoweringOperators_one_of_succ fun _ _ h => degreeBelow_rightTranslation_sub_one h x
theorem leftTranslation_sub_one_mem_levelLoweringOperators (x : X.Q) : leftTranslation x - 1 ∈ levelLoweringOperators₂ X 1 := mem_levelLoweringOperators_one_of_succ fun _ _ h => degreeBelow_leftTranslation_sub_one h x
theorem rightTranslation_mem_levelLoweringOperators (x : X.Q) : skR x ∈ levelLoweringOperators₂ X 0 := sub_add_cancel (skR x) 1 ▸ add_mem (mem_levelLoweringOperators_of_le (rightTranslation_sub_one_mem_levelLoweringOperators x) zero_le_one) one_mem_levelLoweringOperators
theorem leftTranslation_mem_levelLoweringOperators (x : X.Q) : leftTranslation x ∈ levelLoweringOperators₂ X 0 := sub_add_cancel (leftTranslation x) 1 ▸ add_mem (mem_levelLoweringOperators_of_le (leftTranslation_sub_one_mem_levelLoweringOperators x) zero_le_one) one_mem_levelLoweringOperators
theorem actionPullback_mem_levelLoweringOperators (e : X.E) : actionPullback e ∈ levelLoweringOperators₂ X 0 := fun c f h => by
  induction c generalizing f with
  | zero => rw [sk_zero.1 h, map_zero]; exact sk_zero.2 rfl
  | succ c i =>
    refine degreeBelow_succ_of_leftTranslation (h.1.comp (X.con.2.2.comp (.prodMk continuous_const continuous_id))) fun x => ?_
    rw [show (leftTranslation x - 1 : Module.End ℂ_[p] X.F) (actionPullback e f) = actionPullback e ((leftTranslation (X.κ e x) - 1 : Module.End ℂ_[p] X.F) f) from funext fun y => by simp]
    exact i _ (degreeBelow_leftTranslation_sub_one h (X.κ e x))
theorem mem_levelLoweringOperators_of_invariant {U : Module.End ℂ_[p] X.F} {n} (a : U ∈ levelLoweringOperators₂ X 0) (b : ∀ c f, IsKilledByAugmentationPower ⊤ c f → ∀ x, U f x = U (leftTranslation x f) 1) (d : ∀ f, IsKilledByAugmentationPower ⊤ n f → U f 1 = 0) : U ∈ levelLoweringOperators₂ X n := by
  have k : ∀ c f, IsKilledByAugmentationPower ⊤ (n + c) f → IsKilledByAugmentationPower ⊤ c (U f) := fun c => by
    induction c with
    | zero => exact fun f h => sk_zero.2 (funext fun x => (b _ f h x).trans (d _ (leftTranslation_mem_levelLoweringOperators x _ _ h)))
    | succ c i =>
      refine fun f h => degreeBelow_succ_of_leftTranslation (a _ f h).1 fun x => ?_
      convert i _ (degreeBelow_leftTranslation_sub_one h x) using 1
      funext y
      simp only [LinearMap.sub_apply, map_sub, Module.End.one_apply, Pi.sub_apply, leftTranslation_apply]
      rw [b _ f h (x * y), b _ _ (leftTranslation_mem_levelLoweringOperators x _ _ h) y, show leftTranslation (x * y) f = leftTranslation y (leftTranslation x f) from funext fun q => congrArg f (mul_assoc x y q)]
  exact fun c f h => k _ f (polynomialOnSubgroup_mono h le_rfl (by omega))
theorem sk_i (i : X.I) : FreeAlgebra.ι ℚ_[p] i ∈ HomogeneousFreeAlgebraPart X 1 := by rw [HomogeneousFreeAlgebraPart, pow_one]; exact Submodule.subset_span ⟨i, rfl⟩
theorem sk_hmul {s t : GeneratorFreeAlgebra X} {k l n} (a : s ∈ HomogeneousFreeAlgebraPart X k) (b : t ∈ HomogeneousFreeAlgebraPart X l) (e : n = k + l) : s * t ∈ HomogeneousFreeAlgebraPart X n := by
  rw [e, HomogeneousFreeAlgebraPart, pow_add]; exact Submodule.mul_mem_mul a b
theorem sk_ind {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (Φ : GeneratorFreeAlgebra X →ₗ[ℚ_[p]] M) (N : ℕ → Submodule ℚ_[p] M) (a : Φ 1 ∈ N 0)
    (b : ∀ k t i, t ∈ HomogeneousFreeAlgebraPart X k → Φ t ∈ N k → Φ (t * FreeAlgebra.ι ℚ_[p] i) ∈ N (k + 1)) {k t} (h : t ∈ HomogeneousFreeAlgebraPart X k) : Φ t ∈ N k := by
  induction h using Submodule.pow_induction_on_right' with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul]; exact Submodule.smul_mem _ _ a
  | add x y i _ _ u v => rw [map_add]; exact add_mem u v
  | mul_mem i x u v m w =>
    exact (Submodule.span_le (p := (N (i + 1)).comap (Φ ∘ₗ LinearMap.mulLeft ℚ_[p] x))).2 (by rintro _ ⟨j, rfl⟩; exact b i x j u v) w
theorem rightDifferenceHom_mem_levelLoweringOperators {k} {t : GeneratorFreeAlgebra X} (h : t ∈ HomogeneousFreeAlgebraPart X k) : skA X t ∈ levelLoweringOperators₂ X k :=
  sk_ind (skA X).toLinearMap (levelLoweringOperators₂ X) (by simpa using one_mem_levelLoweringOperators) (fun k t i _ a => by
    rw [AlgHom.toLinearMap_apply, map_mul, rightDifferenceHom_generator]; exact mul_mem_levelLoweringOperators a (rightTranslation_sub_one_mem_levelLoweringOperators _) le_rfl) h
theorem sk_co (an : LogarithmConvergenceBounds) {T : X.F → X.F} (o : EvOp T) {c f} (h : IsKilledByAugmentationPower ⊤ c f) (x y) : T f (x * y) = T (skR y f) x + T (leftTranslation x f) y := by
  obtain ⟨d, ρ, φ, -, -, s, -⟩ := ((an p X).2 ⊤ c isOpen_univ).2.2
  have : FiniteDimensional ℂ_[p] (evP (X := X) ⊤ c) := by
    let Φ : (Fin d → ℂ_[p]) →ₗ[ℂ_[p]] X.F := ⟨⟨cb φ, fun a b => funext fun q => by simp [cb, Finset.sum_add_distrib]⟩, fun r a => funext fun q => by simp [cb, Finset.mul_sum]⟩
    exact Submodule.finiteDimensional_of_le (S₂ := LinearMap.range Φ) fun f h => let ⟨x, e⟩ := s f h; ⟨x, e.symm⟩
  let b := Module.finBasis ℂ_[p] (evP (X := X) ⊤ c)
  let r (y) : evP (X := X) ⊤ c := ⟨skR y f, rightTranslation_mem_levelLoweringOperators y c f h⟩
  have m : ∀ K : evP (X := X) ⊤ c →ₗ[ℂ_[p]] ℂ_[p], IsKilledByAugmentationPower ⊤ c fun y => K (r y) := fun K => by
    have := FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := fun x : X.Q => LinearMap.proj x ∘ₗ (evP (X := X) ⊤ c).subtype) (K := K) fun g u => by
      obtain rfl : g = 0 := Subtype.ext (funext fun x => (Submodule.mem_iInf _).1 u x)
      exact zero_mem _
    induction this using Submodule.span_induction with
    | mem K u => obtain ⟨x, rfl⟩ := u; exact leftTranslation_mem_levelLoweringOperators x c f h
    | zero => exact (evP ⊤ c).zero_mem
    | add _ _ _ _ u v => exact (evP ⊤ c).add_mem u v
    | smul a _ _ u => exact (evP ⊤ c).smul_mem a u
  have e1 : ∀ y, skR y f = ∑ k, b.coord k (r y) • (b k).1 := fun y =>
    (congrArg Subtype.val (b.sum_repr (r y)).symm).trans (Submodule.coe_sum _ _ _)
  have e2 : ∀ x y, f (x * y) = ∑ k, (b k).1 x * b.coord k (r y) := fun x y => by
    simpa [mul_comm] using congrFun (e1 y) x
  have e3 : leftTranslation x f = ∑ k, (b k).1 x • fun y => b.coord k (r y) := funext fun y => by simpa using e2 x y
  have g := fun {f : X.F} => mem_evS_of_polynomialOnSubgroup (O := ⊤) (c := c) (f := f) an isOpen_univ
  obtain ⟨L, l⟩ := o.lin
  rw [o.co (fun k => ⟨g (b k).2, g (m (b.coord k))⟩) (g h) e2, l _ (g (rightTranslation_mem_levelLoweringOperators y c f h)), l _ (g (leftTranslation_mem_levelLoweringOperators x c f h)), e1, e3, map_sum, map_sum,
    Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [l _ (g (b k).2), l _ (g (m _)), map_smul, map_smul, mul_comm]; rfl
theorem apply_one_eq_zero_of_degreeBelow (an : LogarithmConvergenceBounds) {T : X.F → X.F} (o : EvOp T) {c f} (h : IsKilledByAugmentationPower ⊤ c f) : T f 1 = 0 := by
  have := sk_co an o h 1 1
  rw [mul_one, map_one, show leftTranslation 1 f = f from funext fun y => congrArg f (one_mul y)] at this
  simpa using this
end ProPGrothendieck.SurfaceGroupOuterActions.A
