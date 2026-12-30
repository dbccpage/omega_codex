import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Main

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers
open MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
section
variable {A : Type} [CommRing A] {h k : ℕ} (a b c : Fin h ⊕ Fin h → A) (t : A)
theorem mu_add_right₂ : mu a (b + c) = mu a b + mu a c := by simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_add_left₂ : mu (a + b) c = mu a c + mu b c := by simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_sr : mu a (t • b) = t * mu a b := by simp only [mu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_sl : mu (t • a) b = t * mu a b := by simp only [mu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_sub_right : mu a (b - c) = mu a b - mu a c := by simp only [mu, Pi.sub_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_sub_left : mu (a - b) c = mu a c - mu b c := by simp only [mu, Pi.sub_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_antisymm : mu a b = -mu b a := by simp only [mu, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_self₃ : mu a a = 0 := Finset.sum_eq_zero fun _ _ => by ring
theorem mu_zero_left : mu 0 a = 0 := by simp [mu]
def du (i : Fin h ⊕ Fin h) : Fin h ⊕ Fin h → A := Sum.elim (fun j => Pi.single (.inr j) 1) (fun j => Pi.single (.inl j) (-1)) i
theorem mu_dual₂ (i) : mu a (du i) = a i := by
  rcases i with j | j <;> simp [mu, du, Pi.single_apply]
theorem middleHomologyForm_add_smul {P : MultilinearMap A (fun _ : Fin k => Fin h ⊕ Fin h → A) A} {ξ : Fin h ⊕ Fin h → A} (K : MiddleHomologyForm ξ P) {v : Fin k → _} (o : VectorFamilyCondition ξ v) (t : Fin k → A) : P (fun i => v i + t i • ξ) = P v := by
  classical
  rw [show (fun i => v i + t i • ξ) = (fun i => t i • ξ) + v from funext fun i => add_comm _ _, P.map_add_univ, Finset.sum_eq_single ∅ (fun s _ n => ?_) (by simp), Finset.piecewise_empty]
  obtain ⟨i, m⟩ := Finset.nonempty_iff_ne_empty.2 n
  rw [← Function.update_eq_self i (s.piecewise _ v), Finset.piecewise_eq_of_mem _ _ _ m, P.map_update_smul, K _ (fun j => ?_) i (by simp), smul_zero]
  by_cases e : j = i
  · simp [e, mu_self₃]
  · by_cases f : j ∈ s <;> simp [e, f, mu_sr, mu_self₃, o j]
end
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
theorem pt_ex {n : ℕ} (c : I → ℂ_[p]) (h : ∀ i, c i ^ p ^ n = 1) : ∃ ev, IsPointOfLevel₂ n ev ∧ ∀ i, 1 + ev (X i) = c i := by
  obtain ⟨e, k, m⟩ := IR.exists_translation_to_variable_or_point (J := Unit) c (fun i => IR.norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ (h i)) fun _ => none
  have : ∀ i, 1 + constantCoeff.comp e (X i) = c i := fun i => by simpa using congrArg constantCoeff (m i)
  exact ⟨constantCoeff.comp e, ⟨(WithPiTopology.continuous_constantCoeff _).comp k, fun i => by rw [this, h]⟩, this⟩
theorem pt_z : IsPointOfLevel₂ 0 ((zC p).comp (constantCoeff (σ := I))) := ⟨IR.continuous_padicInt_to_padicComplex₂.comp (WithPiTopology.continuous_constantCoeff _), by simp⟩
theorem pt_zero {ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (h : IsPointOfLevel₂ 0 ev) (f) : ev f = zC p (constantCoeff f) :=
  DFunLike.congr_fun (IR.continuous_eval_mvPowerSeries_ext h.1 pt_z.1 fun i => by simpa using h.2 i) f
theorem pt_mono {ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} {m n : ℕ} (l : m ≤ n) (h : IsPointOfLevel₂ m ev) : IsPointOfLevel₂ n ev :=
  ⟨h.1, fun i => by rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, h.2, one_pow]⟩
end ProPGrothendieck.PowerSeriesLayers
