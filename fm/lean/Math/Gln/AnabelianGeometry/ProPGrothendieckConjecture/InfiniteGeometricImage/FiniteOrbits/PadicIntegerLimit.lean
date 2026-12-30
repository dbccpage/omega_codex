import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CommutingElements

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology Multiplicative PadicInt ProPGrothendieck.SO.V AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {a b : G}
theorem additive_eq_zero_of_generators_eq_zero (d : Dense (Subgroup.closure {a, b} : Set G)) {A : Type} [AddCommGroup A] [TopologicalSpace A] [T1Space A] {δ : G → A} (c : Continuous δ) (m : ∀ g h, δ (g * h) = δ g + δ h) (ha : δ a = 0) (hb : δ b = 0) (g : G) : δ g = 0 :=
  d.induction (P := fun g => δ g = 0) (fun _ o => (Subgroup.closure_le (MonoidHom.mk' (fun g => ofAdd (δ g)) m).ker).2 (by rintro _ (rfl | rfl); exacts [ha, hb]) o) (isClosed_singleton.preimage c) g
theorem eq_zero_of_vecMul_dual_forms_eq_zero (d : Dense (Subgroup.closure {a, b} : Set G)) {R : Type} [CommRing R] [TopologicalSpace R] [T1Space R] [ContinuousAdd R] [ContinuousMul R] {J : Type} [Fintype J] [DecidableEq J] {t : J → G → R} (c : ∀ i, Continuous (t i))
    (m : ∀ i g h, t i (g * h) = t i g + t i h) {x : J → G} (e : ∀ i j, t i (x j) = if i = j then 1 else 0) {v : J → R} (h : v ᵥ* (Matrix.of fun i (k : Fin 2) => t i (![a, b] k)) = 0) : v = 0 := funext fun j => by
  have := additive_eq_zero_of_generators_eq_zero d (δ := fun g => ∑ i, v i * t i g) (continuous_finsetSum _ fun i _ => continuous_const.mul (c i)) (fun g h => by simp only [m, mul_add, Finset.sum_add_distrib])
    (by simpa [Matrix.vecMul, dotProduct] using congrFun h 0) (by simpa [Matrix.vecMul, dotProduct] using congrFun h 1) (x j)
  simpa [e] using this
theorem card_le_two_of_dual_forms (d : Dense (Subgroup.closure {a, b} : Set G)) {J : Type} [Fintype J] [DecidableEq J] {t : J → G → ℤ_[p]} (c : ∀ i, Continuous (t i)) (m : ∀ i g h, t i (g * h) = t i g + t i h) {x : J → G}
    (e : ∀ i j, t i (x j) = if i = j then 1 else 0) : Fintype.card J ≤ 2 := by
  simpa using card_le_of_injective ℤ_[p] (Matrix.vecMulLinear (Matrix.of fun i (k : Fin 2) => t i (![a, b] k))) ((injective_iff_map_eq_zero _).2 fun v h => eq_zero_of_vecMul_dual_forms_eq_zero d c m e h)
theorem exists_dual_forms_of_generators (d : Dense (Subgroup.closure {a, b} : Set G)) {t : Fin 2 → G → ℤ_[p]} (c : ∀ i, Continuous (t i)) (m : ∀ i g h, t i (g * h) = t i g + t i h) {x : Fin 2 → G} (e : ∀ i j, t i (x j) = if i = j then 1 else 0) :
    ∃ α β : G → ℤ_[p], Continuous α ∧ Continuous β ∧ (∀ g h, α (g * h) = α g + α h) ∧ (∀ g h, β (g * h) = β g + β h) ∧ α a = 1 ∧ α b = 0 ∧ β a = 0 ∧ β b = 1 := by
  have u : IsUnit (t 0 a * t 1 b - t 0 b * t 1 a) := by
    by_contra n
    have z : toZMod (t 0 a * t 1 b - t 0 b * t 1 a) = 0 := by rw [← RingHom.mem_ker, ker_toZMod]; exact (IsLocalRing.mem_maximalIdeal _).2 n
    obtain ⟨v, v0, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (show (Matrix.of fun i (k : Fin 2) => toZMod (t i (![a, b] k))).det = 0 by rw [Matrix.det_fin_two]; simpa using z)
    exact v0 (eq_zero_of_vecMul_dual_forms_eq_zero d (t := fun i g => toZMod (t i g)) (fun i => isLocallyConstant_toZMod₄.continuous.comp (c i)) (fun i g h => by rw [m, map_add]) (x := x) (fun i j => by rw [e]; split_ifs <;> simp) h)
  obtain ⟨w, hw⟩ := u
  have k : (↑w⁻¹ : ℤ_[p]) * (t 0 a * t 1 b - t 0 b * t 1 a) = 1 := hw ▸ w.inv_mul
  refine ⟨fun g => ↑w⁻¹ * (t 1 b * t 0 g - t 0 b * t 1 g), fun g => ↑w⁻¹ * (t 0 a * t 1 g - t 1 a * t 0 g), by fun_prop, by fun_prop, fun g h => by simp only [m]; ring, fun g h => by simp only [m]; ring, ?_, by ring, by ring, ?_⟩
  · linear_combination k
  · linear_combination k
theorem mul_comm_of_dense_closure_le_one [T2Space G] [ContinuousMul G] {n : ℕ} (l : n ≤ 1) {x : Fin n → G} (d : Dense (Subgroup.closure (Set.range x) : Set G)) (g h : G) : g * h = h * g := by
  have A : ∀ i g, g * x i = x i * g := fun i => d.induction (fun g o => Subgroup.mem_centralizer_singleton_iff.1 ((Subgroup.closure_le (Subgroup.centralizer {x i})).2 (by
    rintro _ ⟨j, rfl⟩; rw [(Fin.subsingleton_iff_le_one.2 l).elim j i]; exact Subgroup.mem_centralizer_singleton_iff.2 rfl) o)) (isClosed_eq (by fun_prop) (by fun_prop))
  exact d.induction (P := fun g => g * h = h * g) (fun g o => Subgroup.mem_centralizer_singleton_iff.1 ((Subgroup.closure_le (Subgroup.centralizer {h})).2 (by
    rintro _ ⟨j, rfl⟩; exact Subgroup.mem_centralizer_singleton_iff.2 (A j h).symm) o)) (isClosed_eq (by fun_prop) (by fun_prop)) g
theorem exists_padicInt_toZModPow_eq₂ (z : ∀ k, ZMod (p ^ k)) (h : ∀ j k (l : j ≤ k), ZMod.castHom (pow_dvd_pow p l) (ZMod (p ^ j)) (z k) = z j) : ∃ y : ℤ_[p], ∀ j, toZModPow j y = z j := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of atTop).map fun k => ((z k).val : ℤ_[p])) (by simp)
  refine ⟨y, fun j => ?_⟩
  obtain ⟨k, r, s⟩ := ((Tendsto.eventually (f := fun k => ((z k).val : ℤ_[p])) hy ((isLocallyConstant_toZModPow₇ j).eventually_eq y)).and ((eventually_ge_atTop j).filter_mono (Ultrafilter.of_le atTop))).exists
  exact r.symm.trans ((toZModPow_val_eq_castHom s _).trans (h j k s))
end ProPGrothendieck.SO.FiniteOrbits₃
