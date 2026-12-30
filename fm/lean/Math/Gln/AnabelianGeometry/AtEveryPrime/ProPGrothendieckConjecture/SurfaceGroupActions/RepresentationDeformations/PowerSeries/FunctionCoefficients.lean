import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p}

theorem ev_nn_atEveryPrime {M δ : ℝ} {f : X.F} (h : HasGeometricDifferenceBoundAtEveryPrime M δ f) : 0 ≤ M := by simpa using (norm_nonneg _).trans (h.2 [] 1)

theorem ev_mono_atEveryPrime {M δ M' δ' : ℝ} {f : X.F} (h : HasGeometricDifferenceBoundAtEveryPrime M δ f) (a : M ≤ M') (b : δ ≤ δ') (c : 0 ≤ δ') : HasGeometricDifferenceBoundAtEveryPrime M' δ' f := by
  refine ⟨h.1, fun l y => (h.2 l y).trans ?_⟩
  have m := ev_nn_atEveryPrime h
  rcases le_or_gt 0 δ with d | d
  · gcongr; exact m.trans a
  · have := (norm_nonneg _).trans (h.2 [1] 1)
    obtain rfl : M = 0 := by simp only [List.length_singleton, pow_one] at this; nlinarith
    rw [zero_mul]; positivity

theorem hasGeometricDifferenceBound_add_atEveryPrime {M M' δ : ℝ} {f h : X.F} (a : HasGeometricDifferenceBoundAtEveryPrime M δ f) (b : HasGeometricDifferenceBoundAtEveryPrime M' δ h) : HasGeometricDifferenceBoundAtEveryPrime (M + M') δ (f + h) := ⟨a.1.add b.1, fun l y => by
  rw [show IteratedDifference₂ l (f + h) = IteratedDifference₂ l f + IteratedDifference₂ l h from (iteratedDifferenceLinearMap l).map_add f h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (a.2 l y) (b.2 l y))⟩

theorem hasGeometricDifferenceBound_smul_atEveryPrime {M δ : ℝ} {f : X.F} (c : ℂ_[p]) (a : HasGeometricDifferenceBoundAtEveryPrime M δ f) : HasGeometricDifferenceBoundAtEveryPrime (‖c‖ * M) δ (c • f) := ⟨a.1.const_smul c, fun l y => by
  rw [show IteratedDifference₂ l (c • f) = c • IteratedDifference₂ l f from (iteratedDifferenceLinearMap l).map_smul c f, mul_assoc, Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (a.2 l y) (norm_nonneg _)⟩

theorem hasGeometricDifferenceBound_zero_atEveryPrime (δ : ℝ) : HasGeometricDifferenceBoundAtEveryPrime 0 δ (0 : X.F) := ⟨continuous_const, fun l y => by rw [show IteratedDifference₂ l (0 : X.F) = 0 from (iteratedDifferenceLinearMap l).map_zero]; simp⟩

variable (X) in
def evSAtEveryPrime : Submodule ℂ_[p] X.F where
  carrier := {f | ∃ M, ∃ δ < 1, HasGeometricDifferenceBoundAtEveryPrime M δ f}
  zero_mem' := ⟨0, 0, zero_lt_one, hasGeometricDifferenceBound_zero_atEveryPrime 0⟩
  add_mem' := fun ⟨_, δ, a, b⟩ ⟨_, ε, c, d⟩ => ⟨_, max 0 (max δ ε), by simp [a, c], hasGeometricDifferenceBound_add_atEveryPrime (ev_mono_atEveryPrime b le_rfl (by simp) (by simp)) (ev_mono_atEveryPrime d le_rfl (by simp) (by simp))⟩
  smul_mem' c _ := fun ⟨_, δ, a, b⟩ => ⟨_, δ, a, hasGeometricDifferenceBound_smul_atEveryPrime c b⟩

def evPAtEveryPrime (O : Subgroup X.Q) (c : ℕ) : Submodule ℂ_[p] X.F where
  carrier := {f | IsKilledByAugmentationPowerAtEveryPrime O c f}
  zero_mem' := ⟨continuous_const, fun l _ _ => (iteratedDifferenceLinearMap l).map_zero⟩
  add_mem' a b := ⟨a.1.add b.1, fun l u v => ((iteratedDifferenceLinearMap l).map_add _ _).trans (by rw [show iteratedDifferenceLinearMap l _ = 0 from a.2 l u v, show iteratedDifferenceLinearMap l _ = 0 from b.2 l u v, add_zero])⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, fun l u v => ((iteratedDifferenceLinearMap l).map_smul _ _).trans (by rw [show iteratedDifferenceLinearMap l _ = 0 from a.2 l u v, smul_zero])⟩

theorem polynomialOnSubgroup_mono_atEveryPrime {O N : Subgroup X.Q} {c d : ℕ} {f : X.F} (h : IsKilledByAugmentationPowerAtEveryPrime O c f) (a : N ≤ O) (b : c ≤ d) : IsKilledByAugmentationPowerAtEveryPrime N d f := by
  refine ⟨h.1, ?_⟩
  induction b with
  | refl => exact fun l u v => h.2 l u fun x m => a (v x m)
  | step _ i =>
    rintro (_ | ⟨x, l⟩) u v
    · simp at u
    · funext y; simp [IteratedDifference₂, i l (by simpa using u) fun z m => v z (by simp [m])]

structure EvOpAtEveryPrime (T : X.F → X.F) : Prop where
  add : ∀ f ∈ evSAtEveryPrime X, ∀ h ∈ evSAtEveryPrime X, T (f + h) = T f + T h
  smul : ∀ (c : ℂ_[p]), ∀ f ∈ evSAtEveryPrime X, T (c • f) = c • T f
  bd : ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasGeometricDifferenceBoundAtEveryPrime M δ f → HasGeometricDifferenceBoundAtEveryPrime (C * M) δ' (T f)
  pl : ∀ (O : Subgroup X.Q) c f, IsOpen (O : Set X.Q) → IsKilledByAugmentationPowerAtEveryPrime O c f → IsKilledByAugmentationPowerAtEveryPrime O c (T f)
  cop : ∀ (κ : Type) [Fintype κ] (m : X.Q → X.Q → X.Q) (R : X.Q → X.Q → Prop), (∀ e x y, R x y → X.κ e (m x y) = m (X.κ e x) (X.κ e y) ∧ R (X.κ e x) (X.κ e y)) →
    ∀ (u v : κ → X.F) f, (∀ k, u k ∈ evSAtEveryPrime X ∧ v k ∈ evSAtEveryPrime X) → f ∈ evSAtEveryPrime X → (∀ x y, R x y → f (m x y) = ∑ k, u k x * v k y) →
    ∀ x y, R x y → T f (m x y) = ∑ k, (T (u k) x * v k y + u k x * T (v k) y)

theorem EvOpAtEveryPrime.mem {T : X.F → X.F} (h : EvOpAtEveryPrime T) {f} : f ∈ evSAtEveryPrime X → T f ∈ evSAtEveryPrime X := fun ⟨_, δ, a, b⟩ => let ⟨ε, c, _, d⟩ := h.bd δ a; ⟨_, ε, c, d _ _ b⟩

theorem ev_lim_atEveryPrime (an : LogarithmConvergenceBoundsAtEveryPrime) (e : X.E) {f} (h : f ∈ evSAtEveryPrime X) (q) : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) atTop (nhds (ActionLogarithmAtEveryPrime e f q)) :=
  let ⟨_, δ, a, b⟩ := h; let ⟨_, _, _, d⟩ := (an p X).1 δ a; (d e _ f b).2.tendsto_at q

theorem tendsto_action_pow_prime_pow_atEveryPrime (an : LogarithmConvergenceBoundsAtEveryPrime) (e : X.E) {f} (h : f ∈ evSAtEveryPrime X) (q) : Tendsto (fun k : ℕ => f (X.κ (e ^ p ^ k) q)) atTop (nhds (f q)) := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  simpa [p0] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).mul (ev_lim_atEveryPrime an e h q)).add_const (f q)

theorem evOp_logarithm_atEveryPrime (an : LogarithmConvergenceBoundsAtEveryPrime) (e : X.E) : EvOpAtEveryPrime (ActionLogarithmAtEveryPrime e) where
  add f a h b := funext fun q => Tendsto.limUnder_eq (((ev_lim_atEveryPrime an e a q).add (ev_lim_atEveryPrime an e b q)).congr fun k => by simp only [Pi.add_apply]; ring)
  smul c f a := funext fun q => Tendsto.limUnder_eq (((ev_lim_atEveryPrime an e a q).const_mul c).congr fun k => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  bd δ a := let ⟨ε, b, C, d⟩ := (an p X).1 δ a; ⟨ε, b, C, fun M f h => (d e M f h).1⟩
  pl O c f o h := ((an p X).2 O c o).2.1 f e h
  cop κ _ m R r u v f a _ d x y s := Tendsto.limUnder_eq ((tendsto_finsetSum _ fun k _ => ((ev_lim_atEveryPrime an e (a k).1 x).mul (tendsto_action_pow_prime_pow_atEveryPrime an e (a k).2 y)).add
    ((ev_lim_atEveryPrime an e (a k).2 y).const_mul (u k x))).congr fun k => by
      rw [(r _ x y s).1, d _ _ (r _ x y s).2, d _ _ s, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

theorem ev_op_zero_atEveryPrime : EvOpAtEveryPrime fun _ : X.F => 0 :=
  ⟨by simp, by simp, fun δ a => ⟨δ, a, 0, fun _ _ _ => by simpa using hasGeometricDifferenceBound_zero_atEveryPrime δ⟩, fun O c _ _ _ => (evPAtEveryPrime O c).zero_mem, by simp⟩

theorem ev_bd_add_atEveryPrime {T U : X.F → X.F} (c : ℂ_[p]) (a : ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasGeometricDifferenceBoundAtEveryPrime M δ f → HasGeometricDifferenceBoundAtEveryPrime (C * M) δ' (T f)) (b : ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasGeometricDifferenceBoundAtEveryPrime M δ f → HasGeometricDifferenceBoundAtEveryPrime (C * M) δ' (U f)) :
    ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasGeometricDifferenceBoundAtEveryPrime M δ f → HasGeometricDifferenceBoundAtEveryPrime (C * M) δ' (T f + c • U f) := fun δ h => by
  obtain ⟨ε, a1, C, a2⟩ := a δ h
  obtain ⟨ε', b1, C', b2⟩ := b δ h
  exact ⟨max 0 (max ε ε'), by simp [a1, b1], C + ‖c‖ * C', fun M f t => by
    rw [add_mul, mul_assoc]; exact hasGeometricDifferenceBound_add_atEveryPrime (ev_mono_atEveryPrime (a2 M f t) le_rfl (by simp) (by simp)) (hasGeometricDifferenceBound_smul_atEveryPrime c (ev_mono_atEveryPrime (b2 M f t) le_rfl (by simp) (by simp)))⟩

theorem EvOpAtEveryPrime.comb {T U : X.F → X.F} (a : EvOpAtEveryPrime T) (b : EvOpAtEveryPrime U) (c : ℂ_[p]) : EvOpAtEveryPrime fun f => T f + c • U f where
  add f s h t := by rw [a.add f s h t, b.add f s h t]; module
  smul d f s := by rw [a.smul d f s, b.smul d f s]; module
  bd := ev_bd_add_atEveryPrime c a.bd b.bd
  pl O d f o h := (evPAtEveryPrime O d).add_mem (a.pl O d f o h) ((evPAtEveryPrime O d).smul_mem c (b.pl O d f o h))
  cop κ _ m R r u v f s t d x y w := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a.cop κ m R r u v f s t d x y w, b.cop κ m R r u v f s t d x y w, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem EvOpAtEveryPrime.br {T U : X.F → X.F} (a : EvOpAtEveryPrime T) (b : EvOpAtEveryPrime U) : EvOpAtEveryPrime fun f => U (T f) - T (U f) := by
  have bd : ∀ {T U : X.F → X.F}, EvOpAtEveryPrime T → EvOpAtEveryPrime U → ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasGeometricDifferenceBoundAtEveryPrime M δ f → HasGeometricDifferenceBoundAtEveryPrime (C * M) δ' (U (T f)) := fun a b δ h => by
    obtain ⟨ε, a1, C, a2⟩ := a.bd δ h
    obtain ⟨ε', b1, C', b2⟩ := b.bd ε a1
    exact ⟨ε', b1, C' * C, fun M f t => mul_assoc C' C M ▸ b2 _ _ (a2 M f t)⟩
  refine ⟨fun f s h t => ?_, fun d f s => ?_, ?_, fun O d f o h => (evPAtEveryPrime O d).sub_mem (b.pl O d _ o (a.pl O d f o h)) (a.pl O d _ o (b.pl O d f o h)), fun κ _ m R r u v f s t d x y w => ?_⟩
  · rw [a.add f s h t, b.add f s h t, a.add _ (b.mem s) _ (b.mem t), b.add _ (a.mem s) _ (a.mem t)]; abel
  · rw [a.smul d f s, b.smul d f s, a.smul d _ (b.mem s), b.smul d _ (a.mem s), smul_sub]
  · simpa [sub_eq_add_neg] using ev_bd_add_atEveryPrime (-1) (bd a b) (bd b a)
  have k : ∀ {T U : X.F → X.F}, EvOpAtEveryPrime T → EvOpAtEveryPrime U → U (T f) (m x y) = ∑ k, (U (T (u k)) x * v k y + T (u k) x * U (v k) y + (U (u k) x * T (v k) y + u k x * U (T (v k)) y)) := fun {T U} a b => by
    rw [b.cop (κ ⊕ κ) m R r (Sum.elim (T ∘ u) u) (Sum.elim v (T ∘ v)) (T f) (by rintro (k | k); exacts [⟨a.mem (s k).1, (s k).2⟩, ⟨(s k).1, a.mem (s k).2⟩]) (a.mem t)
      (fun x y w => by rw [a.cop κ m R r u v f s t d x y w, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl) x y w, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  simp only [Pi.sub_apply, k a b, k b a, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ev_wd_atEveryPrime (an : LogarithmConvergenceBoundsAtEveryPrime) (w : FreeMagma X.E) : EvOpAtEveryPrime (wdAtEveryPrime w) := by
  induction w with
  | ih1 e => exact evOp_logarithm_atEveryPrime an e
  | ih2 u v a b => exact a.br b

theorem ev_sum_atEveryPrime {ι : Type} {T : ι → X.F → X.F} (h : ∀ i, EvOpAtEveryPrime (T i)) (x : ι →₀ ℚ_[p]) : EvOpAtEveryPrime fun f => x.sum fun u c => c • T u f := by
  classical
  unfold Finsupp.sum
  induction x.support using Finset.induction_on with
  | empty => simpa using ev_op_zero_atEveryPrime
  | insert i s n a => simpa [Finset.sum_insert n, add_comm] using a.comb (h i) (algebraMap _ _ (x i))

theorem ev_ev_atEveryPrime (an : LogarithmConvergenceBoundsAtEveryPrime) (w : GeometricWordSpaceAtEveryPrime X) : EvOpAtEveryPrime (evAtEveryPrime w) := ev_sum_atEveryPrime (fun u => ev_wd_atEveryPrime an u.1) w

theorem EvOpAtEveryPrime.co {T : X.F → X.F} (h : EvOpAtEveryPrime T) {κ : Type} [Fintype κ] {u v : κ → X.F} {f} (a : ∀ k, u k ∈ evSAtEveryPrime X ∧ v k ∈ evSAtEveryPrime X) (b : f ∈ evSAtEveryPrime X)
    (c : ∀ x y, f (x * y) = ∑ k, u k x * v k y) (x y) : T f (x * y) = ∑ k, (T (u k) x * v k y + u k x * T (v k) y) :=
  h.cop κ (· * ·) (fun _ _ => True) (fun _ _ _ _ => ⟨map_mul _ _ _, trivial⟩) u v f a b (fun x y _ => c x y) x y trivial

end ProPGrothendieck.SurfaceGroupOuterActions
