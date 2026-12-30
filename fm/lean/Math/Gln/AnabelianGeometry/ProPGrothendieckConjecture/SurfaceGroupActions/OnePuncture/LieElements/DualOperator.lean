import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LeadingTermStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.TensorAlgebraPairing

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw freeAlgebraDerivation_one freeAlgebraDerivation_mul dw_generator)
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
def rightTranslationHom₂ : X.Q →* Module.End ℂ_[p] X.F where
  toFun x := LinearMap.funLeft ℂ_[p] ℂ_[p] (· * x)
  map_one' := LinearMap.ext fun f => funext fun y => congrArg f (mul_one y)
  map_mul' x x' := LinearMap.ext fun f => funext fun y => congrArg f (mul_assoc y x x').symm
def leftTranslationEnd₂ (x : X.Q) : Module.End ℂ_[p] X.F := LinearMap.funLeft ℂ_[p] ℂ_[p] (x * ·)
@[simp] theorem rightTranslationHom₂_apply (x y : X.Q) (f : X.F) : rightTranslationHom₂ x f y = f (y * x) := rfl
@[simp] theorem leftTranslationEnd₂_apply (x y : X.Q) (f : X.F) : leftTranslationEnd₂ x f y = f (x * y) := rfl
variable (X) in
def rightDifferenceAction : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] Module.End ℂ_[p] X.F := FreeAlgebra.lift ℚ_[p] fun k => rightTranslationHom₂ (X.z k) - 1
theorem rightDifferenceAction_i (k : X.I) : rightDifferenceAction X (FreeAlgebra.ι ℚ_[p] k) = rightTranslationHom₂ (X.z k) - 1 := FreeAlgebra.lift_ι_apply _ _
theorem pairing_rightDifferenceAction_eq_sum_coeff (t : GeneratorFreeAlgebra₂ X) (f : X.F) (y) : rightDifferenceAction X t f y =
    (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) t).coeff.sum fun q c => c • f (y * q) := by
  have : rightDifferenceAction X = (MonoidAlgebra.lift ℚ_[p] _ _ rightTranslationHom₂).comp (FreeAlgebra.lift ℚ_[p] fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) :=
    FreeAlgebra.hom_ext (funext fun k => by simp [rightDifferenceAction])
  rw [this, AlgHom.comp_apply, MonoidAlgebra.lift_apply]
  simp [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
theorem Sy_iff_ev_eq_rightDifferenceAction {w : WordCombination X} {m δ} : HasOrderWithLeadingTerm w m δ ↔ ∀ f, IsKilledByIteratedDifferences ⊤ (m + 2) f → ∀ i, ev w f (X.z i) = rightDifferenceAction X (δ i) f 1 := by
  simp only [HasOrderWithLeadingTerm, pairing_rightDifferenceAction_eq_sum_coeff, one_mul]
theorem rightDifferenceAction_leftTranslation (t : GeneratorFreeAlgebra₂ X) (f : X.F) (x y) : rightDifferenceAction X t (leftTranslationEnd₂ x f) y = rightDifferenceAction X t f (x * y) := by simp only [pairing_rightDifferenceAction_eq_sum_coeff, leftTranslationEnd₂_apply, mul_assoc]
theorem Pl_top_zero_iff_eq_zero {f : X.F} : IsKilledByIteratedDifferences ⊤ 0 f ↔ f = 0 := ⟨fun h => h.2 [] rfl (by simp), fun h => h ▸ (evP ⊤ 0).zero_mem⟩
theorem continuous_iteratedDifference₂ {f : X.F} (h : Continuous f) (l) : Continuous (IteratedDifference₂ l f) := by
  induction l with
  | nil => exact h
  | cons x l i => exact (i.comp (continuous_const_mul x)).sub i
theorem iteratedDifference_rightTranslation_sub_one (l) (f : X.F) (x y) : IteratedDifference₂ l ((rightTranslationHom₂ x - 1 : Module.End ℂ_[p] X.F) f) y = IteratedDifference₂ l f (y * x) - IteratedDifference₂ l f y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l i => simp only [IteratedDifference₂, i, mul_assoc]; ring
theorem Pl_rightTranslation_sub_one {c} {f : X.F} (h : IsKilledByIteratedDifferences ⊤ (c + 1) f) (x) : IsKilledByIteratedDifferences ⊤ c ((rightTranslationHom₂ x - 1 : Module.End ℂ_[p] X.F) f) := unipotent_top_mul_right_sub h x
theorem Pl_leftTranslation_sub_one {c} {f : X.F} (h : IsKilledByIteratedDifferences ⊤ (c + 1) f) (x) : IsKilledByIteratedDifferences ⊤ c ((leftTranslationEnd₂ x - 1 : Module.End ℂ_[p] X.F) f) := (unipotent_top_succ_iff.1 h).2 x
theorem Pl_succ_of_leftTranslation_sub_one {c} {f : X.F} (a : Continuous f) (h : ∀ x, IsKilledByIteratedDifferences ⊤ c ((leftTranslationEnd₂ x - 1 : Module.End ℂ_[p] X.F) f)) : IsKilledByIteratedDifferences ⊤ (c + 1) f := unipotent_top_succ_iff.2 ⟨a, h⟩
theorem Pl_succ_of_rightTranslation_generators {c} {f : X.F} (a : Continuous f) (h : ∀ i, IsKilledByIteratedDifferences ⊤ c ((rightTranslationHom₂ (X.z i) - 1 : Module.End ℂ_[p] X.F) f)) : IsKilledByIteratedDifferences ⊤ (c + 1) f := by
  refine ⟨a, ?_⟩
  rintro (_ | ⟨x, l⟩) u -
  · simp at u
  have := mem_closed_subgroup_of_frame_generators ⟨⟨⟨{q | ∀ y, IteratedDifference₂ l f (y * q) = IteratedDifference₂ l f y}, fun {a b} s t y => by rw [← mul_assoc, t, s]⟩, fun y => by rw [mul_one]⟩,
    fun {a} s y => by rw [← s, inv_mul_cancel_right]⟩ (by
      convert isClosed_iInter fun y => isClosed_eq ((continuous_iteratedDifference₂ a l).comp (continuous_const_mul y)) (continuous_const (y := IteratedDifference₂ l f y))
      exact Set.ext fun q => ⟨fun e => Set.mem_iInter.2 e, fun e => (Set.mem_iInter.1 e :)⟩)
    fun i y => sub_eq_zero.1 ((iteratedDifference_rightTranslation_sub_one l f _ y).symm.trans (congrFun ((h i).2 l (by simpa using u) (by simp)) y))
  funext y
  have e := this (y⁻¹ * x * y) y
  rw [← mul_assoc, mul_inv_cancel_left] at e
  exact sub_eq_zero.2 e
theorem eq_apply_one_of_level_one {f : X.F} (h : IsKilledByIteratedDifferences ⊤ 1 f) (y) : f y = f 1 := congrFun (const_of_unipotent_top_one h) y
variable (X) in
def levelLoweringOperators (n : ℕ) : Submodule ℚ_[p] (Module.End ℂ_[p] X.F) where
  carrier := {U | ∀ c f, IsKilledByIteratedDifferences ⊤ c f → IsKilledByIteratedDifferences ⊤ (c - n) (U f)}
  zero_mem' _ _ _ := (evP ⊤ _).zero_mem
  add_mem' a b c f h := (evP ⊤ _).add_mem (a c f h) (b c f h)
  smul_mem' r _ a c f h := (evP ⊤ _).smul_of_tower_mem r (a c f h)
theorem levelLoweringOperators_mul {U V : Module.End ℂ_[p] X.F} {n k l} (a : U ∈ levelLoweringOperators X n) (b : V ∈ levelLoweringOperators X k) (e : l ≤ n + k) : U * V ∈ levelLoweringOperators X l := fun c f h =>
  unipotent_mono (a _ _ (b c f h)) le_rfl (by omega)
theorem levelLoweringOperators_one : 1 ∈ levelLoweringOperators X 0 := fun _ _ h => h
theorem levelLoweringOperators_mono {U : Module.End ℂ_[p] X.F} {n k} (a : U ∈ levelLoweringOperators X n) (e : k ≤ n) : U ∈ levelLoweringOperators X k := mul_one U ▸ levelLoweringOperators_mul a levelLoweringOperators_one e
theorem levelLoweringOperators_kill {U : Module.End ℂ_[p] X.F} {n} (a : U ∈ levelLoweringOperators X n) {f} (h : IsKilledByIteratedDifferences ⊤ n f) : U f = 0 := Pl_top_zero_iff_eq_zero.1 (Nat.sub_self n ▸ a n f h)
theorem levelLoweringOperators_step {U : Module.End ℂ_[p] X.F} (h : ∀ c f, IsKilledByIteratedDifferences ⊤ (c + 1) f → IsKilledByIteratedDifferences ⊤ c (U f)) : U ∈ levelLoweringOperators X 1 := by
  rintro (_ | c) f a
  · rw [Pl_top_zero_iff_eq_zero.1 a, map_zero]; exact Pl_top_zero_iff_eq_zero.2 rfl
  · exact h c f a
theorem levelLoweringOperators_R (x : X.Q) : rightTranslationHom₂ x - 1 ∈ levelLoweringOperators X 1 := levelLoweringOperators_step fun _ _ h => Pl_rightTranslation_sub_one h x
theorem levelLoweringOperators_L (x : X.Q) : leftTranslationEnd₂ x - 1 ∈ levelLoweringOperators X 1 := levelLoweringOperators_step fun _ _ h => Pl_leftTranslation_sub_one h x
theorem levelLoweringOperators_R0 (x : X.Q) : rightTranslationHom₂ x ∈ levelLoweringOperators X 0 := sub_add_cancel (rightTranslationHom₂ x) 1 ▸ add_mem (levelLoweringOperators_mono (levelLoweringOperators_R x) zero_le_one) levelLoweringOperators_one
theorem levelLoweringOperators_L0 (x : X.Q) : leftTranslationEnd₂ x ∈ levelLoweringOperators X 0 := sub_add_cancel (leftTranslationEnd₂ x) 1 ▸ add_mem (levelLoweringOperators_mono (levelLoweringOperators_L x) zero_le_one) levelLoweringOperators_one
theorem levelLoweringOperators_inv {U : Module.End ℂ_[p] X.F} {n} (a : U ∈ levelLoweringOperators X 0) (b : ∀ c f, IsKilledByIteratedDifferences ⊤ c f → ∀ x, U f x = U (leftTranslationEnd₂ x f) 1) (d : ∀ f, IsKilledByIteratedDifferences ⊤ n f → U f 1 = 0) : U ∈ levelLoweringOperators X n := by
  have k : ∀ c f, IsKilledByIteratedDifferences ⊤ (n + c) f → IsKilledByIteratedDifferences ⊤ c (U f) := fun c => by
    induction c with
    | zero => exact fun f h => Pl_top_zero_iff_eq_zero.2 (funext fun x => (b _ f h x).trans (d _ (levelLoweringOperators_L0 x _ _ h)))
    | succ c i =>
      refine fun f h => Pl_succ_of_leftTranslation_sub_one (a _ f h).1 fun x => ?_
      convert i _ (Pl_leftTranslation_sub_one h x) using 1
      funext y
      simp only [LinearMap.sub_apply, map_sub, Module.End.one_apply, Pi.sub_apply, leftTranslationEnd₂_apply]
      rw [b _ f h (x * y), b _ _ (levelLoweringOperators_L0 x _ _ h) y, show leftTranslationEnd₂ (x * y) f = leftTranslationEnd₂ y (leftTranslationEnd₂ x f) from funext fun q => congrArg f (mul_assoc x y q)]
  exact fun c f h => k _ f (unipotent_mono h le_rfl (by omega))
theorem generator_mem_homogeneousPart_one (i : X.I) : FreeAlgebra.ι ℚ_[p] i ∈ freeAlgebraHomogeneousPart X 1 := by rw [freeAlgebraHomogeneousPart, pow_one]; exact Submodule.subset_span ⟨i, rfl⟩
theorem freeAlgebraHomogeneousPart_mul_mem {s t : GeneratorFreeAlgebra₂ X} {k l n} (a : s ∈ freeAlgebraHomogeneousPart X k) (b : t ∈ freeAlgebraHomogeneousPart X l) (e : n = k + l) : s * t ∈ freeAlgebraHomogeneousPart X n := by
  rw [e, freeAlgebraHomogeneousPart, pow_add]; exact Submodule.mul_mem_mul a b
theorem freeAlgebraHomogeneousPart_induction {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (Φ : GeneratorFreeAlgebra₂ X →ₗ[ℚ_[p]] M) (N : ℕ → Submodule ℚ_[p] M) (a : Φ 1 ∈ N 0)
    (b : ∀ k t i, t ∈ freeAlgebraHomogeneousPart X k → Φ t ∈ N k → Φ (t * FreeAlgebra.ι ℚ_[p] i) ∈ N (k + 1)) {k t} (h : t ∈ freeAlgebraHomogeneousPart X k) : Φ t ∈ N k := by
  induction h using Submodule.pow_induction_on_right' with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul]; exact Submodule.smul_mem _ _ a
  | add x y i _ _ u v => rw [map_add]; exact add_mem u v
  | mul_mem i x u v m w =>
    exact (Submodule.span_le (p := (N (i + 1)).comap (Φ ∘ₗ LinearMap.mulLeft ℚ_[p] x))).2 (by rintro _ ⟨j, rfl⟩; exact b i x j u v) w
theorem levelLoweringOperators_A {k} {t : GeneratorFreeAlgebra₂ X} (h : t ∈ freeAlgebraHomogeneousPart X k) : rightDifferenceAction X t ∈ levelLoweringOperators X k :=
  freeAlgebraHomogeneousPart_induction (rightDifferenceAction X).toLinearMap (levelLoweringOperators X) (by simpa using levelLoweringOperators_one) (fun k t i _ a => by
    rw [AlgHom.toLinearMap_apply, map_mul, rightDifferenceAction_i]; exact levelLoweringOperators_mul a (levelLoweringOperators_R _) le_rfl) h
theorem evOp_apply_mul_eq_translations (an : LogarithmConvergenceBounds₂) {T : X.F → X.F} (o : EvOp T) {c f} (h : IsKilledByIteratedDifferences ⊤ c f) (x y) : T f (x * y) = T (rightTranslationHom₂ y f) x + T (leftTranslationEnd₂ x f) y := evOp_apply_mul an o h x y
theorem evOp_apply_one_eq_zero (an : LogarithmConvergenceBounds₂) {T : X.F → X.F} (o : EvOp T) {c f} (h : IsKilledByIteratedDifferences ⊤ c f) : T f 1 = 0 := by
  have := evOp_apply_mul_eq_translations an o h 1 1
  rw [mul_one, map_one, show leftTranslationEnd₂ 1 f = f from funext fun y => congrArg f (one_mul y)] at this
  simpa using this
theorem dw_mem_freeAlgebraHomogeneousPart {m k} {δ : X.I → GeneratorFreeAlgebra₂ X} (d : ∀ i, δ i ∈ freeAlgebraHomogeneousPart X (m + 1)) {t} (h : t ∈ freeAlgebraHomogeneousPart X k) : dw δ t ∈ freeAlgebraHomogeneousPart X (m + k) :=
  freeAlgebraHomogeneousPart_induction (dw δ) (fun k => freeAlgebraHomogeneousPart X (m + k)) (freeAlgebraDerivation_one δ ▸ zero_mem _) (fun k t i u v => by
    rw [freeAlgebraDerivation_mul, dw_generator]; exact add_mem (freeAlgebraHomogeneousPart_mul_mem v (generator_mem_homogeneousPart_one i) rfl) (freeAlgebraHomogeneousPart_mul_mem u (d i) (by omega))) h
theorem word_lowers_level_and_dual_derivation (an : LogarithmConvergenceBounds₂) {w : WordCombination X} {m δ} (s : HasOrderWithLeadingTerm w m δ) (d : ∀ i, δ i ∈ freeAlgebraHomogeneousPart X (m + 1)) {k f} (h : IsKilledByIteratedDifferences ⊤ (m + k + 1) f) :
    IsKilledByIteratedDifferences ⊤ (k + 1) (ev w f) ∧ ∀ t ∈ freeAlgebraHomogeneousPart X k, rightDifferenceAction X t (ev w f) 1 = rightDifferenceAction X (dw δ t) f 1 := by
  have o := ev_ev an w
  obtain ⟨L, l⟩ := o.lin
  replace l : ∀ {c f}, IsKilledByIteratedDifferences ⊤ c f → ev w f = L f := fun h => l _ (mem_evS_of_unipotent an isOpen_univ h)
  have L0 : L ∈ levelLoweringOperators X 0 := fun c f h => l h ▸ o.pl ⊤ c f isOpen_univ h
  have L1 : ∀ {c f}, IsKilledByIteratedDifferences ⊤ c f → L f 1 = 0 := fun h => l h ▸ evOp_apply_one_eq_zero an o h
  have e : ∀ i c f, IsKilledByIteratedDifferences ⊤ c f → ∀ x, ((rightTranslationHom₂ (X.z i) - 1) * L - L * (rightTranslationHom₂ (X.z i) - 1) - rightDifferenceAction X (δ i)) f x = L (leftTranslationEnd₂ x f) (X.z i) - rightDifferenceAction X (δ i) f x := fun i c f h x => by
    have := evOp_apply_mul_eq_translations an o h x (X.z i)
    rw [l h, l (levelLoweringOperators_R0 _ c f h), l (levelLoweringOperators_L0 _ c f h)] at this
    simp [this]
  have e1 : ∀ f : X.F, leftTranslationEnd₂ 1 f = f := fun f => funext fun y => congrArg f (one_mul y)
  have U : ∀ i, (rightTranslationHom₂ (X.z i) - 1) * L - L * (rightTranslationHom₂ (X.z i) - 1) - rightDifferenceAction X (δ i) ∈ levelLoweringOperators X (m + 2) := fun i =>
    levelLoweringOperators_inv (sub_mem (sub_mem (levelLoweringOperators_mul (levelLoweringOperators_R _) L0 zero_le_one) (levelLoweringOperators_mul L0 (levelLoweringOperators_R _) zero_le_one)) (levelLoweringOperators_mono (levelLoweringOperators_A (d i)) (Nat.zero_le _)))
      (fun c f h x => by rw [e i c f h, e i _ _ (levelLoweringOperators_L0 x c f h), e1, rightDifferenceAction_leftTranslation, mul_one]) fun f h => by rw [e i _ f h, e1, ← l h, Sy_iff_ev_eq_rightDifferenceAction.1 s f h, sub_self]
  have Lm : L ∈ levelLoweringOperators X m := fun c f h => by
    induction c generalizing f with
    | zero => rw [Pl_top_zero_iff_eq_zero.1 h, map_zero]; exact (evP ⊤ _).zero_mem
    | succ c j =>
      have : IsKilledByIteratedDifferences ⊤ (c - m + 1) (L f) := Pl_succ_of_rightTranslation_generators (L0 _ f h).1 fun i => by
        convert (evP ⊤ (c - m)).add_mem ((evP ⊤ _).add_mem (unipotent_mono (U i _ f h) le_rfl (by omega)) (unipotent_mono (levelLoweringOperators_A (d i) _ f h) le_rfl (by omega))) (j _ (Pl_rightTranslation_sub_one h (X.z i))) using 1
        simp only [LinearMap.sub_apply _ (rightDifferenceAction X _), LinearMap.sub_apply _ (L * _), sub_add_cancel, Module.End.mul_apply]
        rfl
      rcases le_or_gt m c with n | n
      · rwa [Nat.sub_add_comm n]
      · rw [show c - m = 0 by omega] at this
        rw [show L f = 0 from funext fun y => (eq_apply_one_of_level_one this y).trans (L1 h)]
        exact (evP ⊤ _).zero_mem
  refine ⟨l h ▸ unipotent_mono (Lm _ f h) le_rfl (by omega), fun t u => ?_⟩
  have := freeAlgebraHomogeneousPart_induction (LinearMap.mulRight ℚ_[p] L ∘ₗ (rightDifferenceAction X).toLinearMap - LinearMap.mulLeft ℚ_[p] L ∘ₗ (rightDifferenceAction X).toLinearMap - (rightDifferenceAction X).toLinearMap ∘ₗ dw δ)
    (fun k => levelLoweringOperators X (m + k + 1)) (by simp [freeAlgebraDerivation_one]) (fun k t i u v => by
      convert add_mem (levelLoweringOperators_mul (l := m + (k + 1) + 1) (levelLoweringOperators_A u) (U i) (by omega)) (levelLoweringOperators_mul v (levelLoweringOperators_R (X.z i)) le_rfl) using 1
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, freeAlgebraDerivation_mul, dw_generator, map_mul, map_add, rightDifferenceAction_i]
      generalize rightTranslationHom₂ (X.z i) - 1 = r
      noncomm_ring) u
  have := congrFun (levelLoweringOperators_kill this h) 1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Module.End.mul_apply, Pi.sub_apply,
    L1 (levelLoweringOperators_A u _ f h), sub_zero, Pi.zero_apply, sub_eq_zero] at this
  rw [l h]; exact this
end ProPGrothendieck.SurfaceGroupOuterActions.K
