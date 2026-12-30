import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {f : X.F} {c k : ℕ}
theorem iteratedDifference_append_singleton₆ (l : List X.Q) (x : X.Q) (f : X.F) : IteratedDifference₂ (l ++ [x]) f = IteratedDifference₂ l ((fun y => f (x * y)) - f) := by
  induction l with
  | nil => rfl
  | cons z l i => simp only [List.cons_append, IteratedDifference₂, i]
theorem polynomial_succ_iff_left_difference : IsKilledByAugmentationPower ⊤ (k + 1) f ↔ Continuous f ∧ ∀ x, IsKilledByAugmentationPower ⊤ k ((fun y => f (x * y)) - f) :=
  ⟨fun h => ⟨h.1, fun x => ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l u _ => iteratedDifference_append_singleton₆ l x f ▸ h.2 _ (by simp [u]) fun _ _ => trivial⟩⟩, fun h => ⟨h.1, fun l u _ => by
    obtain ⟨l, x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at u)
    exact iteratedDifference_append_singleton₆ l x f ▸ (h.2 x).2 l (by simpa using u) fun _ _ => trivial⟩⟩
theorem polynomial_translate_left (h : IsKilledByAugmentationPower ⊤ k f) (x : X.Q) : IsKilledByAugmentationPower ⊤ k fun y => f (x * y) := by
  simpa using show IsKilledByAugmentationPower ⊤ k _ from (evP ⊤ k).add_mem ((polynomial_succ_iff_left_difference.1 (polynomialOnSubgroup_mono h le_rfl k.le_succ)).2 x) h
theorem iteratedDifference_translate_right (l : List X.Q) (y : X.Q) (f : X.F) : IteratedDifference₂ l (fun v => f (v * y)) = fun v => IteratedDifference₂ l f (v * y) := by
  induction l with
  | nil => rfl
  | cons z l i => simp only [IteratedDifference₂, i, mul_assoc]
theorem polynomial_translate_right (h : IsKilledByAugmentationPower ⊤ k f) (y : X.Q) : IsKilledByAugmentationPower ⊤ k fun v => f (v * y) := ⟨h.1.comp (continuous_mul_const y), fun l u v => by rw [iteratedDifference_translate_right, h.2 l u v]; rfl⟩
theorem polynomial_right_difference (h : IsKilledByAugmentationPower ⊤ (k + 1) f) (y : X.Q) : IsKilledByAugmentationPower ⊤ k ((fun v => f (v * y)) - f) := ⟨(h.1.comp (continuous_mul_const y)).sub h.1, fun l u _ => funext fun v => by
  rw [show IteratedDifference₂ l _ = IteratedDifference₂ l _ - IteratedDifference₂ l f from (iteratedDifferenceLinearMap l).map_sub _ f, iteratedDifference_translate_right]
  simpa [IteratedDifference₂] using congrFun (h.2 (v * y * v⁻¹ :: l) (by simp [u]) fun _ _ => trivial) v⟩
theorem eq_const_of_polynomial_one (h : IsKilledByAugmentationPower ⊤ 1 f) : f = fun _ => f 1 := funext fun x => by simpa [IteratedDifference₂, sub_eq_zero] using congrFun (h.2 [x] rfl fun _ _ => trivial) 1
theorem polynomial_const (a : ℂ_[p]) : IsKilledByAugmentationPower (X := X) ⊤ 1 fun _ => a := polynomial_succ_iff_left_difference.2 ⟨continuous_const, fun _ => by rw [sub_self]; exact (evP ⊤ 0).zero_mem⟩
theorem polynomial_iteratedDifference_left_translate (l : List X.Q) (y : X.Q) : ∀ k, IsKilledByAugmentationPower ⊤ (k + l.length) f → IsKilledByAugmentationPower ⊤ k fun x => IteratedDifference₂ l (fun v => f (x * v)) y := by
  induction l using List.reverseRecOn with
  | nil => exact fun k h => polynomial_translate_right h y
  | append_singleton l a i =>
    intro k h
    convert polynomial_right_difference (i (k + 1) (by simpa [add_assoc, add_comm 1] using h)) a using 2 with x
    rw [iteratedDifference_append_singleton₆]
    simp only [mul_assoc, Pi.sub_apply]
    exact congrFun ((iteratedDifferenceLinearMap l).map_sub (fun v => f (x * (a * v))) fun v => f (x * v)) y
theorem iteratedDifference_linear_comm (L : X.F →ₗ[ℂ_[p]] X.F) (l : List X.Q) (x y : X.Q) : IteratedDifference₂ l (fun y => L (fun v => f (v * y)) x) y = L (fun x => IteratedDifference₂ l (fun v => f (x * v)) y) x := by
  induction l generalizing y with
  | nil => rfl
  | cons a l i => simp only [IteratedDifference₂, i]; exact (congrFun (L.map_sub _ _) x).symm
theorem polynomial_of_generator_differences_eq_zero (h : IsKilledByAugmentationPower ⊤ (k + 1) f) (z : ∀ l : List X.I, l.length = k → IteratedDifference₂ (l.map X.z) f 1 = 0) : IsKilledByAugmentationPower ⊤ k f := by
  induction k generalizing f with
  | zero => rw [eq_const_of_polynomial_one h, show f 1 = 0 from z [] rfl]; exact (evP ⊤ 0).zero_mem
  | succ k i =>
    refine polynomial_succ_iff_left_difference.2 ⟨h.1, M.mk_ind X.pro X.sf ⟨⟨{x | IsKilledByAugmentationPower ⊤ k ((fun y => f (x * y)) - f)}, fun {x y} a b => ?_⟩, ?_⟩ ?_ fun j => i ((polynomial_succ_iff_left_difference.1 h).2 _) fun l u => ?_⟩
    · convert show IsKilledByAugmentationPower ⊤ k _ from (evP ⊤ k).add_mem (polynomial_translate_left a y) b
      refine iff_of_eq (congrArg (IsKilledByAugmentationPower ⊤ k) (funext fun v => ?_))
      simp [mul_assoc]
    · simpa using show IsKilledByAugmentationPower ⊤ k _ from (evP (X := X) ⊤ k).zero_mem
    · convert isClosed_iInter fun l : {l : List X.Q // l.length = k} => isClosed_iInter fun y => isClosed_eq (polynomial_iteratedDifference_left_translate l.1 y 2 (by rwa [l.2, add_comm])).1 (continuous_const (y := IteratedDifference₂ l.1 f y))
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, ← sub_eq_zero (b := IteratedDifference₂ _ f _)]
      exact ⟨fun a l y => (congrFun ((iteratedDifferenceLinearMap l.1).map_sub _ f) y).symm.trans (congrFun (a.2 l.1 l.2 fun _ _ => trivial) y),
        fun a => ⟨((polynomial_succ_iff_left_difference.1 h).2 x).1, fun l u _ => funext fun y => (congrFun ((iteratedDifferenceLinearMap l).map_sub _ f) y).trans (a ⟨l, u⟩ y)⟩⟩
    · have := z (l ++ [j]) (by simp [u])
      rwa [List.map_append, List.map_singleton, iteratedDifference_append_singleton₆] at this
theorem cb_eq_sum_smul_algebraMap {n : Type} [Fintype n] (φ : n → X.Q → ℚ_[p]) (x : n → ℂ_[p]) : cb φ x = ∑ i, x i • fun q => algebraMap ℚ_[p] ℂ_[p] (φ i q) := by
  funext q; simp [cb, Algebra.smul_def, mul_comm]
theorem exists_rational_family_evP (an : LogarithmConvergenceBounds) (c : ℕ) : ∃ (d : ℕ) (φ : Fin d → X.Q → ℚ_[p]), evP (X := X) ⊤ c = .span _ (Set.range fun i q => algebraMap ℚ_[p] ℂ_[p] (φ i q)) := by
  obtain ⟨d, _, φ, -, -, a, b⟩ := ((an p X).2 ⊤ c isOpen_univ).2.2
  refine ⟨d, φ, Submodule.ext fun f => ?_⟩
  simp only [Submodule.mem_span_range_iff_exists_fun, ← cb_eq_sum_smul_algebraMap]
  exact ⟨fun h => (a f h).imp fun _ => Eq.symm, fun ⟨x, e⟩ => e ▸ b (fun _ _ _ => trivial) x⟩
theorem evOp_apply_mul_eq_add (an : LogarithmConvergenceBounds) {T : X.F → X.F} (t : EvOp T) (h : IsKilledByAugmentationPower ⊤ c f) (x y : X.Q) : T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y := by
  have : FiniteDimensional ℂ_[p] (evP (X := X) ⊤ c) := by
    obtain ⟨d, φ, e⟩ := exists_rational_family_evP (X := X) an c
    rw [e]; exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  let b := Module.finBasis ℂ_[p] (evP (X := X) ⊤ c)
  have s : ∀ μ : Module.Dual ℂ_[p] (evP (X := X) ⊤ c), (fun x => μ ⟨_, polynomial_translate_left h x⟩) ∈ evP ⊤ c := fun μ => by
    have : μ ∈ Submodule.span ℂ_[p] (Set.range fun y : X.Q => (LinearMap.proj y).comp (evP ⊤ c).subtype) :=
      FiniteDimensional.mem_span_of_iInf_ker_le_ker fun z n => (show z = 0 from Subtype.ext (funext fun y => (Submodule.mem_iInf _).1 n y)) ▸ zero_mem _
    induction this using Submodule.span_induction with
    | mem _ m => obtain ⟨y, rfl⟩ := m; exact polynomial_translate_right h y
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul r _ _ a => exact Submodule.smul_mem _ r a
  have m : ∀ {g : X.F}, IsKilledByAugmentationPower ⊤ c g → g ∈ evS X := mem_evS_of_polynomialOnSubgroup an isOpen_univ
  obtain ⟨u, u1, u2⟩ : ∃ u : _ → X.F, (∀ k, u k ∈ evS X) ∧ ∀ x y, f (x * y) = ∑ k, u k x * (b k).1 y := ⟨_, fun k => m (s (b.coord k)), fun x y => by
    simpa [-Module.Basis.sum_repr] using (congrArg (·.1 y) (b.sum_repr ⟨_, polynomial_translate_left h x⟩)).symm⟩
  obtain ⟨L, e⟩ := t.lin
  rw [t.co (fun k => ⟨u1 k, m (b k).2⟩) (m h) u2, e _ (m (polynomial_translate_left h x)), e _ (m (polynomial_translate_right h y)), show (fun v => f (v * y)) = ∑ k, (b k).1 y • u k from funext fun v => by simp [u2, mul_comm],
    show (fun v => f (x * v)) = ∑ k, u k x • (b k).1 from funext fun v => by simp [u2]]
  simp [Finset.sum_add_distrib, e _ (u1 _), e _ (m (b _).2), mul_comm]
theorem polynomial_apply_sub_degree_smul (an : LogarithmConvergenceBounds) {T : X.F → X.F} (t : EvOp T) (o : ∀ a, T (fun _ => a) = 0) (e : ∀ f, IsKilledByAugmentationPower ⊤ 2 f → f 1 = 0 → T f = f) (h : IsKilledByAugmentationPower ⊤ (k + 1) f) : IsKilledByAugmentationPower ⊤ k (T f - (k : ℂ_[p]) • f) := by
  obtain ⟨L, hL⟩ := t.lin
  have m : ∀ {c} {g : X.F}, IsKilledByAugmentationPower ⊤ c g → T g = L g := fun h => hL _ (mem_evS_of_polynomialOnSubgroup an isOpen_univ h)
  induction k generalizing f with
  | zero => rw [eq_const_of_polynomial_one h, o]; simpa using show IsKilledByAugmentationPower ⊤ 0 _ from (evP (X := X) ⊤ 0).zero_mem
  | succ k i =>
    have c1 := (t.pl ⊤ _ f isOpen_univ h).1.sub (h.1.const_smul ((k + 1 : ℕ) : ℂ_[p]))
    refine polynomial_succ_iff_left_difference.2 ⟨c1, fun x => ⟨(c1.comp (continuous_const_mul x)).sub c1, fun l u _ => funext fun y => ?_⟩⟩
    have d := (polynomial_succ_iff_left_difference.1 h).2 x
    have g := polynomial_iteratedDifference_left_translate l y 2 (show IsKilledByAugmentationPower ⊤ _ f by rwa [u, add_comm])
    have g' := (evP ⊤ 2).sub_mem g (polynomialOnSubgroup_mono (polynomial_const (IteratedDifference₂ l f y)) le_rfl one_le_two)
    have e1 := congrFun (e _ g' (by simp)) x
    rw [m g', map_sub, ← m (polynomial_const _), o, sub_zero, ← iteratedDifference_linear_comm] at e1
    have e2 : (fun y => (T f - ((k + 1 : ℕ) : ℂ_[p]) • f) (x * y)) - (T f - ((k + 1 : ℕ) : ℂ_[p]) • f) =
        T ((fun y => f (x * y)) - f) - (k : ℂ_[p]) • ((fun y => f (x * y)) - f) + ((fun y => L (fun v => f (v * y)) x) - ((fun y => f (x * y)) - f)) := funext fun y => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, evOp_apply_mul_eq_add an t h, m d, map_sub, m (polynomial_translate_left h x), m (polynomial_translate_right h y), ← m h]
      push_cast; ring
    rw [e2]
    change iteratedDifferenceLinearMap l _ y = _
    rw [map_add, show iteratedDifferenceLinearMap l _ = 0 from (i d).2 l u fun _ _ => trivial, zero_add, map_sub, map_sub]
    exact sub_eq_zero.2 e1
end ProPGrothendieck.SurfaceGroupOuterActions.A
end

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
def gbP (f : X.F) (y : X.Q) : GeneratorFreeAlgebra X →ₗ[ℚ_[p]] ℂ_[p] := Finsupp.linearCombination ℚ_[p] f ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ_[p]).toLinearMap ∘ₗ
  LinearMap.mulRight ℚ_[p] (MonoidAlgebra.of ℚ_[p] X.Q y) ∘ₗ (FreeAlgebra.lift ℚ_[p] fun k => MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1).toLinearMap
theorem exists_homogeneous_pairing_eq_iteratedDifference (l : List X.I) : ∃ t ∈ HomogeneousFreeAlgebraPart X l.length, ∀ f y, gbP f y t = IteratedDifference₂ (l.map X.z) f y := by
  induction l with
  | nil => exact ⟨1, by simp [HomogeneousFreeAlgebraPart], fun f y => by simp [gbP, IteratedDifference₂]⟩
  | cons a l i =>
    obtain ⟨t, m, e⟩ := i
    refine ⟨t * FreeAlgebra.ι _ a, Submodule.mul_mem_mul m (Submodule.subset_span ⟨a, rfl⟩), fun f y => ?_⟩
    simp only [List.map_cons, IteratedDifference₂, ← e, gbP, LinearMap.comp_apply, ← map_sub, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_mul, FreeAlgebra.lift_ι_apply]
    rw [mul_assoc, sub_mul, one_mul, mul_sub]
theorem iteratedDifference_algebraMap (φ : X.Q → ℚ_[p]) (l : List X.Q) (y : X.Q) : IteratedDifference₂ l (fun q => algebraMap ℚ_[p] ℂ_[p] (φ q)) y = algebraMap ℚ_[p] ℂ_[p] (IteratedDifference₂ l φ y) := by
  induction l generalizing y with
  | nil => rfl
  | cons a l i => simp only [IteratedDifference₂, i, map_sub]
theorem exists_symbol_of_degree_lowering (an : LogarithmConvergenceBounds) (k0 : K0) (w : GeometricWordSpace X) (m : ℕ) (h : ∀ f, IsKilledByAugmentationPower ⊤ (m + 1) f → IsKilledByAugmentationPower ⊤ 1 (ev w f)) : ∃ δ, HasLeadingTerm₃ w m δ ∧ IsHomogeneousLeadingTerm m δ := by
  have go := (k0 p X).2.2.1 w
  have ms : ∀ {c} {g : X.F}, IsKilledByAugmentationPower ⊤ c g → g ∈ evS X := mem_evS_of_polynomialOnSubgroup an isOpen_univ
  obtain ⟨L, hL⟩ := (ev_ev an w).lin
  obtain ⟨d, φ, hφ⟩ := exists_rational_family_evP (X := X) an (m + 2)
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
  choose t t1 t2 using exists_homogeneous_pairing_eq_iteratedDifference (X := X)
  have k : ∀ i, ∃ δ ∈ HomogeneousFreeAlgebraPart X (m + 1), ∀ f, IsKilledByAugmentationPower ⊤ (m + 2) f → ev w f (X.z i) = gbP f 1 δ := fun i => by
    let μ : List.Vector X.I (m + 1) → X.F →ₗ[ℂ_[p]] ℂ_[p] := fun l => (LinearMap.proj 1).comp (iteratedDifferenceLinearMap (l.1.map X.z))
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (mem_span_of_iInf_ker_le_ker (L := fun l => (μ l).comp (evP ⊤ (m + 2)).subtype)
      (K := (LinearMap.proj (X.z i)).comp (L.comp (evP ⊤ (m + 2)).subtype)) fun f z => by
        have := polynomial_of_generator_differences_eq_zero f.2 fun l u => (Submodule.mem_iInf _).1 z ⟨l, u⟩
        show L f (X.z i) = 0
        rw [← hL _ (ms this), eq_const_of_polynomial_one (h _ this)]
        exact (go.2.2.1 _ (ms this)).2.1)
    refine ⟨∑ l, π (a l) • t l.1, Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (by have := t1 l.1; rwa [l.2] at this), fun f hf => ?_⟩
    have : (LinearMap.proj (X.z i)).comp L f = (∑ l, algebraMap ℚ_[p] ℂ_[p] (π (a l)) • μ l) f := by
      refine LinearMap.eqOn_span ?_ (hφ.le hf)
      rintro _ ⟨j, rfl⟩
      have mj : IsKilledByAugmentationPower ⊤ (m + 2) fun q => algebraMap ℚ_[p] ℂ_[p] (φ j q) := hφ.ge (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨r, hr⟩ := (go.2.2.1 _ (ms mj)).2.2.2 (fun q => ⟨_, rfl⟩) (X.z i)
      have e1 : ∑ l, IteratedDifference₂ (l.1.map X.z) (φ j) 1 • a l = algebraMap ℚ_[p] ℂ_[p] r := by
        simpa [hr, hL _ (ms mj), μ, iteratedDifferenceLinearMap, iteratedDifference_algebraMap, Algebra.smul_def, mul_comm] using LinearMap.congr_fun ha ⟨_, mj⟩
      have e2 := (congrArg π e1).trans (LinearMap.congr_fun hπ r)
      simp only [map_sum, map_smul, smul_eq_mul, LinearMap.id_apply] at e2
      simp [← hL _ (ms mj), ← hr, ← e2, μ, iteratedDifferenceLinearMap, iteratedDifference_algebraMap, Algebra.smul_def, mul_comm]
    rw [hL _ (ms hf)]
    simpa [t2, μ, iteratedDifferenceLinearMap] using this
  choose δ d1 d2 using k
  have : HasLeadingTerm₃ w m δ := fun f hf i => by simpa [gbP, Finsupp.linearCombination_apply, ← MonoidAlgebra.one_def] using d2 i f hf
  exact ⟨δ, this, ⟨w, this⟩, d1⟩
theorem exists_linearMap_ev : ∃ E : X.F → GeometricWordSpace X →ₗ[ℚ_[p]] X.F, ∀ w f, ev w f = E f w := ⟨fun f => Finsupp.linearCombination _ fun u => wd u.1 f, fun _ _ => rfl⟩
theorem exists_word_eigendecomposition (an : LogarithmConvergenceBounds) {U : X.F → X.F} (t : EvOp U) (eu1 : ∀ {k f}, IsKilledByAugmentationPower ⊤ (k + 1) f → IsKilledByAugmentationPower ⊤ k (U f - (k : ℂ_[p]) • f)) {L : X.F →ₗ[ℂ_[p]] X.F} (hL : ∀ f ∈ evS X, U f = L f)
    (ad : ∀ w : GeometricWordSpace X, ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = ev w (U f) - U (ev w f)) (c d : ℕ) : ∀ m, m + d = c → ∀ w : GeometricWordSpace X, (∀ j f, IsKilledByAugmentationPower ⊤ (m + j) f → IsKilledByAugmentationPower ⊤ j (ev w f)) → ∃ v : ℕ → GeometricWordSpace X, (∀ k ≥ m, ∀ j f, IsKilledByAugmentationPower ⊤ (k + j) f → IsKilledByAugmentationPower ⊤ j (ev (v k) f)) ∧
      ∀ f, IsKilledByAugmentationPower ⊤ c f → ev w f = ∑ k ∈ .Ico m c, ev (v k) f ∧ ∀ k ≥ m, ev (v k) (U f) - L (ev (v k) f) = (k : ℂ_[p]) • ev (v k) f := by
    have ms : ∀ {c} {g : X.F}, IsKilledByAugmentationPower ⊤ c g → g ∈ evS X := mem_evS_of_polynomialOnSubgroup an isOpen_univ
    obtain ⟨E, hE⟩ := exists_linearMap_ev (X := X)
    induction d with
    | zero =>
      rintro m rfl w h
      exact ⟨0, fun k _ j f _ => by rw [hE]; simpa using show IsKilledByAugmentationPower ⊤ j _ from (evP (X := X) ⊤ j).zero_mem, fun f a => ⟨by simpa [IteratedDifference₂] using (h 0 f a).2 [] rfl (by simp), by simp [hE]⟩⟩
    | succ d i =>
      intro m hm w h
      obtain ⟨a, ha⟩ := ad w
      obtain ⟨T, hT⟩ := (ev_ev an w).lin
      have e1 : ∀ {k f}, IsKilledByAugmentationPower ⊤ k f → ev (a - (m : ℚ_[p]) • w) f = ev w (U f) - U (ev w f) - (m : ℂ_[p]) • ev w f := fun {k f} b => by
        rw [← ha f (ms b)]; simp [hE, Nat.cast_smul_eq_nsmul]
      obtain ⟨u, u1, u2⟩ := i (m + 1) (by omega) (a - (m : ℚ_[p]) • w) fun j f b => by
        have b' : IsKilledByAugmentationPower ⊤ (m + j + 1) f := by rwa [add_right_comm]
        convert show IsKilledByAugmentationPower ⊤ j _ from (evP ⊤ j).sub_mem (h j _ (eu1 b')) (eu1 (h (j + 1) f b')) using 1
        rw [e1 b, hT _ (ms (eu1 b')), map_sub, map_smul, ← hT _ (ms b), ← hT _ (t.mem (ms b))]
        push_cast; module
      obtain ⟨v, hv⟩ : ∃ v : ℕ → GeometricWordSpace X, ∀ k f, ev (v k) f = ((k : ℂ_[p]) - m)⁻¹ • ev (u k) f := ⟨fun k => ((k : ℚ_[p]) - m)⁻¹ • u k, fun k f => by
        rw [hE, map_smul, ← hE, ← algebraMap_smul ℂ_[p]]; simp⟩
      obtain ⟨v0, h0⟩ : ∃ v0 : GeometricWordSpace X, ∀ f, ev v0 f = ev w f - ∑ k ∈ .Ico (m + 1) c, ev (v k) f := ⟨w - ∑ k ∈ .Ico (m + 1) c, v k, fun f => by simp [hE]⟩
      have v1 : ∀ k ≥ m + 1, ∀ j f, IsKilledByAugmentationPower ⊤ (k + j) f → IsKilledByAugmentationPower ⊤ j (ev (v k) f) := fun k b j f g => by rw [hv]; exact (evP ⊤ j).smul_mem _ (u1 k b j f g)
      have v2 : ∀ f, IsKilledByAugmentationPower ⊤ c f → ∀ k ≥ m + 1, ev (v k) (U f) - L (ev (v k) f) = (k : ℂ_[p]) • ev (v k) f := fun f g k b => by
        rw [hv, hv, map_smul, ← smul_sub, (u2 f g).2 k b, smul_comm]
      refine ⟨Function.update v m v0, fun k b j f g => ?_, fun f g => ⟨?_, fun k b => ?_⟩⟩
      · rcases b.eq_or_lt with rfl | b
        · rw [Function.update_self, h0]
          exact (evP ⊤ j).sub_mem (h j f g) (Submodule.sum_mem _ fun k b => v1 k (Finset.mem_Ico.1 b).1 j f (polynomialOnSubgroup_mono g le_rfl (by have := (Finset.mem_Ico.1 b).1; omega)))
        · rw [Function.update_of_ne b.ne']; exact v1 k b j f g
      · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Function.update_self, h0, Finset.sum_congr rfl (f := fun k => ev (Function.update v m v0 k) f) fun k b => by
          rw [Function.update_of_ne (Nat.ne_of_gt (Finset.mem_Ico.1 b).1)], sub_add_cancel]
      · rcases b.eq_or_lt with rfl | b
        · have e2 := (e1 g).symm.trans (u2 f g).1
          rw [hL _ ((ev_ev an w).mem (ms g)), Finset.sum_congr rfl (g := fun k => ev (v k) (U f) - L (ev (v k) f) - (m : ℂ_[p]) • ev (v k) f) fun k b => by
            rw [v2 f g k (Finset.mem_Ico.1 b).1, ← sub_smul, hv, smul_inv_smul₀ (sub_ne_zero.2 (Nat.cast_injective.ne (Nat.ne_of_gt (Finset.mem_Ico.1 b).1)))],
            Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum] at e2
          rw [Function.update_self, h0, h0, map_sub]
          linear_combination (norm := module) e2
        · rw [Function.update_of_ne b.ne']; exact v2 f g k b
theorem projectorActionOnWords_of (an : LogarithmConvergenceBounds) (k0 : K0) : ProjectorActionOnWords := by
  intro p _ X e he w c
  have ms : ∀ {c} {g : X.F}, IsKilledByAugmentationPower ⊤ c g → g ∈ evS X := mem_evS_of_polynomialOnSubgroup an isOpen_univ
  have t : EvOp (eu e) := ev_sum (evOp_logarithm an) e
  obtain ⟨L, hL⟩ := t.lin
  obtain ⟨v, v1, v2⟩ := exists_word_eigendecomposition an t (polynomial_apply_sub_degree_smul an t (fun a => ((((k0 p X).2.2.2.1 e).2.2.1 _ (ms (polynomial_const a))).2.2.1 (.const a))) he) hL (fun w => (k0 p X).2.2.2.2.2.1 w e) c c 0 (zero_add c) w
    fun j f h => (ev_ev an w).pl ⊤ _ _ isOpen_univ (by rwa [zero_add] at h)
  refine ⟨fun m => v m, fun f h => ⟨?_, fun m => ?_⟩, fun m _ => exists_symbol_of_degree_lowering an k0 _ m (v1 m m.1.zero_le 1)⟩
  · rw [(v2 f h).1, Nat.Ico_zero_eq_range, Finset.sum_range fun k => ev (v k) f]
  · rw [hL _ ((ev_ev an _).mem (ms h))]; exact (v2 f h).2 m m.1.zero_le
end ProPGrothendieck.SurfaceGroupOuterActions.A
