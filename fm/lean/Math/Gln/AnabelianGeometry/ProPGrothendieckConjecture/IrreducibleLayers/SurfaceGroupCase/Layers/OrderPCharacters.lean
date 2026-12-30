import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FrattiniSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.ContinuousExtension

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries Filter
open ProPGrothendieck.SurfaceGroupOuterActions (Fr ActionLogarithm mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom IsOpenActionStableSubgroup isZeroExtendedHom_dite isZeroExtendedHom_pow)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q}
theorem go_ind (o : IsOpen (O : Set X.Q)) {f : X.F} (c : Continuous f) (m : ∀ x ∈ O, ∀ y ∈ O, f (x * y) = f x + f y) : IsZeroExtendedHom O (Set.indicator O f) := by
  have := isZeroExtendedHom_dite o (h := fun v : O => f v) (c.comp continuous_subtype_val) fun u v => m u u.2 v v.2
  refine Eq.mpr (congrArg (IsZeroExtendedHom O) (funext fun q => ?_)) this
  by_cases t : q ∈ O <;> simp [t]
theorem go_res {U : Subgroup X.Q} (o : IsOpen (O : Set X.Q)) (l : O ≤ U) {f : X.F} (h : IsZeroExtendedHom U f) : IsZeroExtendedHom O (Set.indicator O f) := go_ind o h.1 fun x a y b => h.2.2 x (l a) y (l b)
theorem go_out (s : IsOpenActionStableSubgroup O) (e : X.E) {y} (h : X.κ e y ∈ O) : y ∈ O := by simpa using s.2 e⁻¹ _ h
theorem go_cmp (s : IsOpenActionStableSubgroup O) {f : X.F} (h : IsZeroExtendedHom O f) (e : X.E) : IsZeroExtendedHom O (f ∘ X.κ e) :=
  ⟨h.1.comp (continuous_frame_action e), fun x n => h.2.1 _ fun k => n (go_out s e k), fun x a y b => by simp only [Function.comp, map_mul]; exact h.2.2 _ (s.2 e x a) _ (s.2 e y b)⟩
theorem go_cg (s : IsOpenActionStableSubgroup O) (e : X.E) (f : X.F) {y} (h : y ∈ O) : ActionLogarithm e (Set.indicator O f) y = ActionLogarithm e f y := by
  simp only [ActionLogarithm, Set.indicator_of_mem (show y ∈ (O : Set X.Q) from h), fun k => Set.indicator_of_mem (show X.κ k y ∈ (O : Set X.Q) from s.2 k y h) f]
theorem go_zero (e : X.E) (f : X.F) (y) (h : ∀ k : ℕ, f (X.κ (e ^ k) y) = f y) : ActionLogarithm e f y = 0 := by
  simp only [ActionLogarithm, h, sub_self, mul_zero]
  exact tendsto_const_nhds.limUnder_eq
theorem go_pow (s : IsOpenActionStableSubgroup O) (e : X.E) {f : X.F} (h : IsZeroExtendedHom O f) {y} (m : y ∈ O) (n : ℕ) : ActionLogarithm e f (y ^ n) = n * ActionLogarithm e f y := by
  have t := SurfaceGroupOuterActions.ev_lim SurfaceGroupOuterActions.openImage_an_holds e (SurfaceGroupOuterActions.mem_evS_of_polynomialOnSubgroup SurfaceGroupOuterActions.openImage_an_holds s.1 (SurfaceGroupOuterActions.C.polynomial_two_of_isZeroExtendedHom O f h))
  refine tendsto_nhds_unique (t _) (((t y).const_mul (n : ℂ_[p])).congr fun k => ?_)
  rw [map_pow (X.κ _), isZeroExtendedHom_pow h (s.2 _ y m), isZeroExtendedHom_pow h m]
  ring
theorem isTrivialOnHomology_conj {e e' : X.E} (s : IsOpenActionStableSubgroup O) (h : IsTrivialOnHomology O e) : IsTrivialOnHomology O (e'⁻¹ * e * e') := fun f a => funext fun q => by
  simpa using congrFun (h _ (go_cmp s a e'⁻¹)) (X.κ e' q)
theorem go_fz {e e' : X.E} {y} (h : LogKillsPowerClasses y (e'⁻¹ * e * e')) : LogKillsPowerClasses (X.κ e' y) e := fun U k f s a => by
  have := h U k _ s (go_cmp s a e')
  rwa [SurfaceGroupOuterActions.A.logOperator_conj_comp, Function.comp, map_pow] at this
theorem exists_pow_prime_pow_add_mem (o : IsOpen (O : Set X.Q)) (n : O.Normal) (d : X.Q) (k : ℕ) : ∃ m, d ^ p ^ (k + m) ∈ O := by
  obtain ⟨m, h⟩ := exists_index_openSubgroup_eq_pow_of_proP Fact.out X.pro ⟨O, o⟩
  exact ⟨m, by rw [pow_add, pow_mul, ← show O.index = _ from h]; exact O.pow_index_mem _⟩
theorem normal_of_stable_layer (s : IsOpenActionStableSubgroup O) : O.Normal := ⟨fun q h g => by simpa [(X.inn 1 g).2.1] using s.2 (X.j g) q h⟩
variable {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ)
include u
theorem go_ext {M : Type} [Monoid M] [TopologicalSpace M] [T2Space M] (f g : O →* M) (a : Continuous f) (b : Continuous g) (e : ∀ i, f (x i) = g (x i)) (y) : f y = g y := by
  have := OpenImageReduction.compactSpace_open_subgroup u.1
  exact congrFun (a.ext_on (PadicSimpsonCocycles.dense_closure_of_isProPSurfaceGroup x (exists_index_openSubgroup_eq_pow_of_proP Fact.out (SurfaceGroupOuterActions.M.isProPSurfaceGroup_of_isOpen_subgroup X O u.1).1) u.2.1) b (MonoidHom.eqOn_closure (Set.forall_mem_range.2 e))) y
theorem go_exp : ∃ c : Fin h ⊕ Fin h → X.F, (∀ i, IsZeroExtendedHom O (c i) ∧ (∀ k, c i (x k) = if i = k then 1 else 0) ∧ ∀ y : O, χ y = 1 → c i y = 0) ∧ ∀ m, IsZeroExtendedHom O m → ∀ y ∈ O, m y = ∑ i, c i y * m (x i) := by
  classical
  have c0 : ∀ y, constantCoeff (χ y) = 1 := go_ext u ((constantCoeff : SurfacePowerSeriesRing p h →+* ℤ_[p]).toMonoidHom.comp χ) 1
    ((WithPiTopology.continuous_constantCoeff _).comp u.2.2.1) continuous_const fun i => by simp [u.2.2.2]
  have H := fun i => isZeroExtendedHom_dite u.1 (h := fun v : O => zC p (coeff (.single i 1) (χ v))) (SurfaceActionWeightCriterion.continuous_zC.comp ((WithPiTopology.continuous_coeff _ _).comp u.2.2.1)) fun v w => by
    rw [← map_add, map_mul, coeff_mul, Finsupp.antidiagonal_single]
    simp [Finset.Nat.antidiagonal_succ, c0, add_comm]
  have K : ∀ i k, zC p (coeff (.single i 1) (χ (x k))) = if i = k then 1 else 0 := fun i k => by
    simp [u.2.2.2, coeff_one, coeff_X, Finsupp.single_left_inj, apply_ite (zC p)]
  refine ⟨_, fun i => ⟨H i, fun k => by simpa using K i k, fun y e => by simp [e, coeff_one]⟩, fun m a y n => ?_⟩
  refine congrArg Multiplicative.toAdd (go_ext u (.mk' (fun v => Multiplicative.ofAdd (m v)) fun v w => congrArg _ (a.2.2 v v.2 w w.2))
    (.mk' (fun v => Multiplicative.ofAdd (∑ i, _ * m (x i))) fun v w => congrArg Multiplicative.ofAdd ?_) (continuous_ofAdd.comp (a.1.comp continuous_subtype_val))
    (continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => ((H i).1.comp continuous_subtype_val).mul continuous_const)) (fun k => congrArg Multiplicative.ofAdd (by simp [K, -Fintype.sum_sum_type])) ⟨y, n⟩)
  refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_add_distrib
  rw [← add_mul]
  exact congrArg (· * _) ((H i).2.2 v v.2 w w.2)
theorem exists_isIntersectionNumberWith (y) (n : y ∈ O) : ∃ l, IsIntersectionNumberWith p x y l := by
  obtain ⟨c, a, b⟩ := go_exp u
  refine ⟨fun q => ∑ i, (c (.inr i) y * c (.inl i) q - c (.inl i) y * c (.inr i) q), ⟨continuous_finsetSum _ fun i _ => (continuous_const.mul (a _).1.1).sub (continuous_const.mul (a _).1.1),
    fun q t => by simp [(a _).1.2.1 q t], fun v s w t => ?_⟩, fun m k => ?_⟩
  · simp only [(a _).1.2.2 v s w t, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [b m k y n]
    simp [mu, (a _).2.1, Finset.sum_add_distrib, add_comm]
theorem go_phi : ∃ V : Subgroup X.Q, IsOpen (V : Set X.Q) ∧ V ≤ O ∧ ∀ f : X.Q → ZMod p, IsZeroExtendedHom O f → ∀ y ∈ V, f y = 0 := by
  obtain ⟨t, a, -, -, -, b⟩ := SurfaceActionLimitTower.J.lev_quo x u.2.1
  refine ⟨t.ker.map O.subtype, u.1.isOpenMap_subtype_val _ (a.isOpen_fiber 1), Subgroup.map_subtype_le _, ?_⟩
  rintro f k _ ⟨y, m, rfl⟩
  exact (b y).1 m (.mk' (fun v => Multiplicative.ofAdd (f v)) fun v w => congrArg _ (k.2.2 v v.2 w w.2))
    ((IsLocallyConstant.iff_continuous _).2 (continuous_ofAdd.comp (k.1.comp continuous_subtype_val)))
omit u in
theorem exists_open_character_ne_zero (d : X.Q) (n : d ≠ 1) : ∃ (U : Subgroup X.Q) (m : X.F), IsOpen (U : Set X.Q) ∧ d ∈ U ∧ IsZeroExtendedHom U m ∧ m d ≠ 0 := by
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := X.Q, g := X.g, a := X.a, b := X.b, odd := X.odd, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out X.pro, sf := X.sf }
  obtain ⟨N, a, l, c, e⟩ := CurveFamilyReduction.exists_openSubgroup_hom_ne_one (Y := Y) SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds d n
  refine ⟨N, _, N.isOpen, a, isZeroExtendedHom_dite (O := N.toSubgroup) N.isOpen (h := fun v => zC p (l v).toAdd) (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_toAdd.comp c)) fun v w => by simp, fun k => e ?_⟩
  rw [dif_pos (show d ∈ N.toSubgroup from a)] at k
  exact ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective) (k.trans (map_zero (zC p)).symm)
end ProPGrothendieck.IR
