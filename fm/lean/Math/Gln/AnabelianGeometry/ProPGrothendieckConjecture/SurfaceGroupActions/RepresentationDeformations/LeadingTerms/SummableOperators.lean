import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix PowerSeries ProPGrothendieck.SurfaceGroupOuterActions.M
variable {p : ℕ} [Fact p.Prime] {Y : Fr p}
theorem exists_linear_isBoundedBiderivation₂ (an : LogarithmConvergenceBounds) {T : Y.F → Y.F} (h : IsBoundedBiderivation₂ T) : ∃ L : Y.F →ₗ[ℂ_[p]] Y.F, (∀ f ∈ evS Y, T f = L f ∧ L f ∈ evS Y) ∧ ((∀ f h : Y.F, IsAnalyticFunction₂ f → IsAnalyticFunction₂ h → IsAnalyticFunction₂ (f * h)) → IsBoundedBiderivation₂ L) := by
  obtain ⟨L, e⟩ := LinearMap.exists_extend (p := evS Y) ⟨⟨fun f => T f, fun f g => (h.2.1 _ _ f.2 g.2).1⟩, fun c f => (h.2.2.1 _ f.2).1 c⟩
  replace e : ∀ f, IsAnalyticFunction₂ f → L f = T f := fun f m => LinearMap.congr_fun e ⟨f, m⟩
  refine ⟨L, fun f m => ⟨(e f m).symm, let ⟨_, δ, a, b⟩ := m; let ⟨ε, c, _, d⟩ := h.1 δ a; ⟨_, ε, c, e f m ▸ d _ _ b⟩⟩, fun u => ⟨fun δ a => let ⟨ε, c, C, d⟩ := h.1 δ a
    ⟨ε, c, C, fun M f b => e f ⟨M, δ, a, b⟩ ▸ d M f b⟩, fun f g a b => ⟨map_add _ _ _, by rw [e _ (u _ _ a b), e _ a, e _ b, (h.2.1 f g a b).2]⟩,
    fun f a => ⟨fun _ => map_smul _ _ _, e f a ▸ (h.2.2.1 f a).2⟩, fun O c f o a => e f (mem_evS_of_polynomialOnSubgroup an o a) ▸ h.2.2.2.1 O c f o a, fun κ s u v f a b c x y => ?_⟩⟩
  rw [e f a, h.2.2.2.2 κ s u v f a b c]
  exact Finset.sum_congr rfl fun k m => by rw [e _ (b k m).1, e _ (b k m).2]
theorem isAnalyticFunction_one : IsAnalyticFunction₂ (1 : Y.F) := ⟨1, 0, zero_lt_one, continuous_const, fun l y => by
  have : ∀ l : List Y.Q, ∃ c, ∀ y, IteratedDifference₂ l (1 : Y.F) y = c := fun l => l.rec ⟨1, fun _ => rfl⟩ fun _ _ ⟨_, h⟩ => ⟨0, fun _ => by simp [IteratedDifference₂, h]⟩
  rcases l with _ | ⟨a, l⟩
  · simp [IteratedDifference₂]
  · obtain ⟨c, h⟩ := this l
    simp [IteratedDifference₂, h]⟩
section
variable {R : Type} [CommRing R] [NoZeroDivisors R] {o : Fin Y.g} {ch : Y.Q →* R} {t : R} (t0 : t ≠ 0) (h : ∀ k, ch (Y.z k) = if k = .inl o then 1 + t else 1)
  (S : Submodule R (Y.Q → R)) (cl : ∀ c ∈ S, IsClosed {v | c v = 0})
variable (ch) in
def isCocycleIn (c : Y.Q → R) : Prop := c ∈ S ∧ ∀ x y, c (x * y) = c x + ch x * c y
include t0 h cl in
theorem cocycle_eq_zero_of_generators_eq_zero₄ {c} (z : isCocycleIn ch S c) (e : ∀ k ≠ .inr o, c (Y.z k) = 0) : c = 0 := by
  have c1 : c 1 = 0 := by simpa using z.2 1 1
  have s : ∀ l : List Y.Q, (∀ x ∈ l, ch x = 1) → c l.prod = (l.map c).sum := fun l => by
    induction l with
    | nil => simpa using c1
    | cons a l i => exact fun u => by rw [List.prod_cons, z.2, u a (by simp), i fun x m => u x (by simp [m]), one_mul]; rfl
  have k : ∀ x y, ch (x * y * x⁻¹ * y⁻¹) = 1 := fun x y => by
    rw [map_mul, map_mul, map_mul, mul_right_comm (ch x), ← map_mul ch x, mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]
  have r := s (List.ofFn fun i => Y.a i * Y.b i * (Y.a i)⁻¹ * (Y.b i)⁻¹) fun x m => let ⟨_, e⟩ := List.mem_ofFn.1 m; e ▸ k _ _
  have f : ∀ i, c (Y.a i * Y.b i * (Y.a i)⁻¹ * (Y.b i)⁻¹) = (ch (Y.z (.inl i)) - 1) * c (Y.z (.inr i)) := fun i => by
    have := z.2 (Y.a i * Y.b i * (Y.a i)⁻¹ * (Y.b i)⁻¹) (Y.b i * Y.a i)
    rw [k, show _ * (_ * _) = Y.a i * Y.b i by group, z.2, z.2 (Y.b i), show c (Y.a i) = 0 from e (.inl i) (by simp)] at this
    show _ = (ch (Y.a i) - 1) * c (Y.b i)
    linear_combination -this
  rw [← rel, Y.sf.2.1, c1, List.map_ofFn, Function.comp_def, List.sum_ofFn, Finset.sum_eq_single o (fun i _ n => (f i).trans (by simp [h, n])) (by simp), f, h] at r
  exact funext (mk_ind Y.pro Y.sf ⟨⟨{v | c v = 0}, fun {x y} u v => (z.2 x y).trans (by rw [u, v]; simp)⟩, c1⟩ (cl c z.1) fun k =>
    (eq_or_ne k (.inr o)).elim (fun y => show c (Y.z k) = 0 by simpa [t0, y] using r) (e k))
abbrev indexAwayFrom (o : Fin Y.g) := {i : Y.I // i.elim id id ≠ o}
include t0 h cl in
theorem operator_cocycle_eq_sum_indexAwayFrom {c : Y.I → Y.Q → R} (z : ∀ v ≠ .inr o, isCocycleIn ch S (c v) ∧ ∀ k, c v (Y.z k) = if k = v then 1 else 0) (c1 : ⇑ch ∈ S ∧ 1 ∈ S) (T : (Y.Q → R) →ₗ[R] Y.Q → R) {q}
    (e : T ch q = 0 ∧ T 1 q = 0) {d} (m : isCocycleIn ch S d) : T d q = ∑ v : indexAwayFrom o, T (c v) q * d (Y.z v) := by
  classical
  have n : ∀ v : indexAwayFrom o, v.1 ≠ .inr o ∧ .inl o ≠ v.1 := fun v => ⟨fun e => v.2 (e ▸ rfl), fun e => v.2 (e ▸ rfl)⟩
  obtain ⟨a1, a2⟩ := z (.inl o) (by simp)
  have b1 := cocycle_eq_zero_of_generators_eq_zero₄ t0 h S cl (c := t • c (.inl o) - (ch - 1)) ⟨sub_mem (S.smul_mem _ a1.1) (sub_mem c1.1 c1.2), fun x y => by simp [a1.2]; ring⟩ fun k _ => by
    simp only [Pi.sub_apply, Pi.smul_apply, a2, h]; split_ifs <;> simp
  have b2 := cocycle_eq_zero_of_generators_eq_zero₄ t0 h S cl (c := d - (d (Y.z (.inl o)) • c (.inl o) + ∑ v : indexAwayFrom o, d (Y.z v) • c v)) ⟨sub_mem m.1 (add_mem (S.smul_mem _ a1.1)
    (sum_mem fun v _ => S.smul_mem _ (z _ (n v).1).1.1)), fun x y => by
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m.2, a1.2, fun v => (z _ (n v).1).1.2, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.mul_sum, mul_left_comm (ch x)]; ring⟩ fun k u => by
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a2, fun v => (z _ (n v).1).2]
      obtain rfl | w := eq_or_ne k (.inl o)
      · simp [fun v => (n v).2]
      · rw [Finset.sum_eq_single ⟨k, by rcases k with k | k <;> simp_all⟩ (fun v _ y => by rw [if_neg fun e => y (Subtype.ext e.symm), mul_zero]) (by simp)]; simp [w]
  replace b1 : T (c (.inl o)) q = 0 := by simpa [e, t0] using congrArg (T · q) b1
  simpa [b1, mul_comm] using congrArg (T · q) (sub_eq_zero.1 b2)
end
theorem coeff_mul_of_lower_coeff_eq_zero {C : Type} [Field C] {f : C⟦X⟧} {k : ℕ} (h : ∀ j < k, coeff j f = 0) (g : C⟦X⟧) : coeff k (g * f) = coeff 0 g * coeff k f := by
  obtain ⟨f, rfl⟩ := X_pow_dvd_iff.2 h
  simp [mul_left_comm g, coeff_X_pow_mul']
theorem coeff_of_matrix_differential_equation {C n : Type} [Field C] [CharZero C] [Fintype n] [DecidableEq n] {A B : Matrix n n C⟦X⟧} {L : C⟦X⟧} (l0 : coeff 0 L = 0) (l1 : coeff 1 L = 1)
    (b : B.map constantCoeff = 1) (o : n) (m K : ℕ) (h : ∀ k ≤ K, ∀ u v, coeff k (L * derivative (R := C) (A u v) + (A * B) u v - (B * A) u v) = m * coeff k (A u v))
    (s : m ≤ K → ∀ u v, coeff m ((A - scalar n (A o o)) u v) = 0) : ∀ k ≤ K, ∀ u v, coeff k ((A - scalar n (A o o)) u v) = 0 := by
  obtain ⟨L, rfl⟩ := X_dvd_iff.2 (coeff_zero_eq_constantCoeff_apply L ▸ l0)
  rw [coeff_succ_X_mul] at l1
  obtain ⟨D, a, e, d0, rfl⟩ : ∃ D a, A - scalar n (A o o) = D ∧ D o o = 0 ∧ A = D + scalar n a := ⟨_, A o o, rfl, by simp, by simp⟩
  rw [e] at s ⊢
  intro k
  induction k using Nat.strong_induction_on with | h k i => ?_
  intro x
  obtain rfl | y := eq_or_ne k m
  · exact s x
  have c : ∀ (f : C⟦X⟧) j, coeff j (X * derivative (R := C) f) = j * coeff j f := fun f j => by cases j <;> simp [coeff_succ_X_mul, coeff_derivative, mul_comm]
  have t : ∀ u v, ((k : C) - m) * coeff k (D u v) = if u = v then m * coeff k a - coeff k (X * L * derivative (R := C) a) else 0 := fun u v => by
    have := h k x u v
    rw [add_mul, mul_add B, (scalar_commute a (fun _ => .all _ _) B).eq] at this
    simp only [Matrix.add_apply, map_add, map_sub, mul_add, mul_apply (M := D), mul_apply (N := D), map_sum, mul_comm (D _ _), fun u v => coeff_mul_of_lower_coeff_eq_zero fun j w => i j w (by omega) u v,
      coeff_zero_eq_constantCoeff, show ∀ u v, constantCoeff (B u v) = if u = v then 1 else 0 from congrFun₂ b] at this
    rw [mul_comm X L, mul_assoc, coeff_mul_of_lower_coeff_eq_zero (fun j w => by rw [c, i j w (by omega), mul_zero]), c, l1, mul_comm L X] at this
    by_cases z : u = v <;> simp [z] at this ⊢ <;> grind
  have z := t o o
  rw [d0, map_zero, mul_zero, if_pos rfl] at z
  exact fun u v => (mul_eq_zero.1 ((t u v).trans (by simp [← z]))).resolve_left (sub_ne_zero.2 (by exact_mod_cast y))
theorem an_tsum_of_summable {δ : ℝ} {u : ℕ → ℝ} {f : ℕ → Y.F} (h : ∀ k, HasGeometricDifferenceBound (u k) δ (f k)) (s : Summable u) : HasGeometricDifferenceBound (∑' k, u k) δ fun q => ∑' k, f k q := by
  have b : ∀ k q, ‖f k q‖ ≤ u k := fun k q => by simpa [IteratedDifference₂] using (h k).2 [] q
  have d : ∀ (l : List Y.Q) y, HasSum (fun k => IteratedDifference₂ l (f k) y) (IteratedDifference₂ l (fun q => ∑' k, f k q) y) := fun l => l.rec (fun y => (s.of_norm_bounded (b · y)).hasSum) fun _ _ i y => (i _).sub (i y)
  exact ⟨continuous_tsum (fun k => (h k).1) s b, fun l y => (d l y).norm_le_of_bounded (s.hasSum.mul_right _) fun k => (h k).2 l y⟩
theorem hasSum_operator_tsum {L : Y.F →ₗ[ℂ_[p]] Y.F} (g : ∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasGeometricDifferenceBound M δ f → HasGeometricDifferenceBound (C * M) δ' (L f)) {δ : ℝ} (d : δ < 1) {u : ℕ → ℝ} {f : ℕ → Y.F}
    (h : ∀ k, HasGeometricDifferenceBound (u k) δ (f k)) (s : Summable u) (q) : (Summable fun k => ‖L (f k) q‖) ∧ HasSum (fun k => L (f k) q) (L (fun q => ∑' k, f k q) q) := by
  obtain ⟨ε, -, C, g⟩ := g δ d
  have b : ∀ {M ε} {f : Y.F}, HasGeometricDifferenceBound M ε f → ∀ q, ‖f q‖ ≤ M := fun a q => by simpa [IteratedDifference₂] using a.2 [] q
  have a := (s.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => b (g _ _ (h k)) q
  refine ⟨a, (hasSum_iff_tendsto_nat_of_summable_norm a).2 (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (by simpa using (tendsto_sum_nat_add u).const_mul C)))⟩
  rw [show (fun q => ∑' k, f k q) = ∑ k ∈ Finset.range N, f k + fun q => ∑' k, f (k + N) q from funext fun q => by
    rw [Pi.add_apply, Finset.sum_apply, (s.of_norm_bounded fun k => b (h k) q).sum_add_tsum_nat_add], map_add, map_sum, Pi.add_apply, Finset.sum_apply, sub_add_cancel_left, norm_neg]
  exact b (g _ _ (an_tsum_of_summable (fun k => h (k + N)) ((summable_nat_add_iff N).2 s))) q
end ProPGrothendieck.SurfaceGroupOuterActions.A
