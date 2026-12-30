import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology NNReal
theorem valuation_root_le_of_coeff_le {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) {f : R} {n : ℕ} {a : ℕ → R} {M : Γ}
    (e : f ^ n + ∑ i ∈ Finset.range n, a i * f ^ i = 0) (h : ∀ i < n, v (a i) ≤ M ^ (n - i)) : v f ≤ M := by
  by_contra l
  rw [not_le] at l
  have f0 : 0 < v f := zero_le.trans_lt l
  have : v (∑ i ∈ Finset.range n, a i * f ^ i) < v f ^ n := v.map_sum_lt (pow_pos f0 n).ne' fun i m => by
    have m := Finset.mem_range.1 m
    rw [map_mul, map_pow, show v f ^ n = v f ^ (n - i) * v f ^ i by rw [← pow_add, Nat.sub_add_cancel m.le]]
    exact mul_lt_mul_of_pos_right ((h i m).trans_lt (pow_lt_pow_left₀ l zero_le (by omega))) (pow_pos f0 i)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_pow] at this
  exact this.false
structure IsSizePredicate {R : Type*} [CommRing R] (B : R → ℝ≥0 → Prop) : Prop where
  zero : ∀ M, B 0 M
  one : B 1 1
  neg : B (-1) 1
  add : ∀ {f g M}, B f M → B g M → B (f + g) M
  mul : ∀ {f g M N}, B f M → B g N → B (f * g) (M * N)
theorem IsSizePredicate.prod {R : Type*} [CommRing R] {B : R → ℝ≥0 → Prop} (b : IsSizePredicate B) {M : ℝ≥0} (s : Multiset R) (h : ∀ r ∈ s, B r M) : B s.prod (M ^ s.card) := by
  induction s using Multiset.induction_on with
  | empty => simpa using b.one
  | cons r s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact b.mul (h r (by simp)) (ih fun x m => h x (by simp [m]))
theorem IsSizePredicate.coeff {R : Type*} [CommRing R] {B : R → ℝ≥0 → Prop} (b : IsSizePredicate B) {M : ℝ≥0} (s : Multiset R) (h : ∀ r ∈ s, B r M) {i : ℕ} (l : i ≤ s.card) :
    B ((s.map fun r => X - C r).prod.coeff i) (M ^ (s.card - i)) := by
  rw [Multiset.prod_X_sub_C_coeff s l, ← one_mul (M ^ _)]
  have := b.prod (Multiset.replicate (s.card - i) (-1)) fun r m => by rw [Multiset.eq_of_mem_replicate m]; exact b.neg
  rw [one_pow, Multiset.prod_replicate] at this
  refine b.mul this ?_
  refine Multiset.sum_induction (B · _) _ (fun _ _ => b.add) (b.zero _) fun x m => ?_
  obtain ⟨t, m', rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨u, e⟩ := Multiset.mem_powersetCard.1 m'
  exact e ▸ b.prod t fun r k => h r (Multiset.mem_of_le u k)
theorem isSizePredicate_valuation {R : Type*} [CommRing R] (v : Valuation R ℝ≥0) : IsSizePredicate fun f M => v f ≤ M :=
  ⟨by simp, by simp, by simp, v.map_add_le, fun h k => by rw [map_mul]; exact mul_le_mul' h k⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
def circleGaussNorm (ρ : ℝ≥0) (P : (Qb p)[X]) : ℝ≥0 := ‖P.leadingCoeff‖₊ * (P.roots.map fun a => max ρ ‖a‖₊).prod
theorem circleGaussNorm_ne {ρ : ℝ≥0} (h : ρ ≠ 0) {P : (Qb p)[X]} (k : P ≠ 0) : circleGaussNorm ρ P ≠ 0 :=
  mul_ne_zero (by simpa) (Multiset.prod_ne_zero (by simp [h]))
theorem circleGaussNorm_eq {R : Type*} [CommRing R] [Algebra (Qb p) R] (v : R →* ℝ≥0) (h : ∀ a : Qb p, v (algebraMap _ _ a) = ‖a‖₊) (t : R) (ρ : ℝ≥0) (P : (Qb p)[X])
    (k : ∀ a ∈ P.roots, v (t - algebraMap _ _ a) = max ρ ‖a‖₊) : v (aeval t P) = circleGaussNorm ρ P := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, map_mul, aeval_C, h, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map, circleGaussNorm]
  congr 2
  exact Multiset.map_congr rfl fun a m => by simpa using k a m
theorem circleGaussNorm_eval (z : Qb p) (ρ : ℝ≥0) (P : (Qb p)[X]) (k : ∀ a ∈ P.roots, ‖z - a‖₊ = max ρ ‖a‖₊) : ‖P.eval z‖₊ = circleGaussNorm ρ P := by
  simpa using circleGaussNorm_eq (nnnormHom (α := Qb p)).toMonoidHom (fun _ => rfl) z ρ P k
variable (c : AnnulusChart X)
theorem norm_aeval_intPolynomial_le_one (g : ℤ[X]) {z : Qb p} (h : ‖z‖ ≤ 1) : ‖aeval z g‖ ≤ 1 := by
  rw [← eval_map_algebraMap]
  refine norm_eval_le_of_coeff_mul_pow_le _ _ fun i => mul_le_one₀ ?_ (by positivity) (pow_le_one₀ (norm_nonneg _) h)
  simpa using IsUltrametricDist.norm_intCast_le_one (Qb p) _
theorem norm_aeval_intPolynomial_sub_le (g : ℤ[X]) {z a : Qb p} (h : ‖z‖ ≤ 1) (k : ‖a‖ ≤ 1) : ‖aeval z g - aeval a g‖ ≤ ‖z - a‖ := by
  induction g using Polynomial.induction_on' with
  | add f g u v =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
  | monomial n b =>
    rw [aeval_monomial, aeval_monomial, ← mul_sub, norm_mul, ← (Commute.all z a).geom_sum₂_mul, norm_mul, ← mul_assoc]
    refine mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (by simpa using IsUltrametricDist.norm_intCast_le_one (Qb p) _) (norm_nonneg _) ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h) (by positivity) (pow_le_one₀ (norm_nonneg _) k)
theorem chart_isOpen : IsOpen c.Z := by
  have h : Continuous fun z : Qb p => aeval z c.g := by simpa only [← eval_map_algebraMap] using Polynomial.continuous _
  convert (IsUltrametricDist.isClosed_ball (0 : Qb p) ‖c.ϖ‖).isOpen_compl.inter ((IsUltrametricDist.isOpen_closedBall (0 : Qb p) one_ne_zero).inter
    ((IsUltrametricDist.isOpen_sphere (0 : Qb p) one_ne_zero).preimage h)) using 1
  ext z; simp [AnnulusChart.Z]
theorem chart_norm_eval_eq_mul_pow_of_no_roots (Q : (Qb p)[X]) (Q0 : Q ≠ 0) (h : ∀ z ∈ c.Z, Q.eval z ≠ 0) : ∃ (C : ℝ) (k : ℕ), 0 < C ∧ (c.ϖ = 0 → k = 0) ∧ ∀ z ∈ c.Z, ‖Q.eval z‖ = C * ‖z‖ ^ k := by
  have m : ∀ f g : (Qb p)[X], (∃ (C : ℝ) (k : ℕ), 0 < C ∧ (c.ϖ = 0 → k = 0) ∧ ∀ z ∈ c.Z, ‖f.eval z‖ = C * ‖z‖ ^ k) → (∃ (C : ℝ) (k : ℕ), 0 < C ∧ (c.ϖ = 0 → k = 0) ∧ ∀ z ∈ c.Z, ‖g.eval z‖ = C * ‖z‖ ^ k) →
      ∃ (C : ℝ) (k : ℕ), 0 < C ∧ (c.ϖ = 0 → k = 0) ∧ ∀ z ∈ c.Z, ‖(f * g).eval z‖ = C * ‖z‖ ^ k := fun f g ⟨C, k, a, b, d⟩ ⟨C', k', a', b', d'⟩ =>
    ⟨C * C', k + k', mul_pos a a', fun e => by rw [b e, b' e], fun z u => by rw [eval_mul, norm_mul, d z u, d' z u]; ring⟩
  rw [(IsAlgClosed.splits Q).eq_prod_roots]
  refine m _ _ ⟨‖Q.leadingCoeff‖, 0, by simpa, fun _ => rfl, by simp⟩ (Multiset.prod_induction _ _ m ⟨1, 0, one_pos, fun _ => rfl, by simp⟩ fun f u => ?_)
  obtain ⟨a, u', rfl⟩ := Multiset.mem_map.1 u
  simp only [eval_sub, eval_X, eval_C]
  rcases lt_or_ge ‖a‖ ‖c.ϖ‖ with l | l
  · refine ⟨1, 1, one_pos, fun e => absurd l (by simp [e]), fun z u => ?_⟩
    rw [norm_sub_eq_max_of_norm_ne_norm (l.trans_le u.1).ne', max_eq_left (l.trans_le u.1).le, one_mul, pow_one]
  rcases lt_or_ge 1 ‖a‖ with l' | l'
  · refine ⟨‖a‖, 0, one_pos.trans l', fun _ => rfl, fun z u => ?_⟩
    rw [norm_sub_eq_max_of_norm_ne_norm (u.2.1.trans_lt l').ne, max_eq_right (u.2.1.trans l'.le), pow_zero, mul_one]
  have g : ‖aeval a c.g‖ < 1 := (norm_aeval_intPolynomial_le_one _ l').lt_of_ne fun e => h a ⟨l, l', e⟩ ((mem_roots Q0).1 u')
  refine ⟨1, 0, one_pos, fun _ => rfl, fun z u => ?_⟩
  have := norm_aeval_intPolynomial_sub_le c.g u.2.1 l'
  rw [norm_sub_eq_max_of_norm_ne_norm (by rw [u.2.2]; exact g.ne'), u.2.2, max_eq_left g.le] at this
  rw [pow_zero, mul_one]
  refine le_antisymm ?_ this
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u.2.1 (by simpa))
def AnnulusChart.chartEndRadii : Set (Qb p) := {b | b ≠ 0 ∧ (b = 1 ∨ b = c.ϖ)}
theorem chart_maximumPrinciple_polynomial_div (P Q : (Qb p)[X]) (Q0 : Q ≠ 0) (h : ∀ z ∈ c.Z, Q.eval z ≠ 0) {M : ℝ}
    (k : ∀ b ∈ c.chartEndRadii, ∃ y ∈ c.Z, ‖y‖ = ‖b‖ ∧ (∀ a ∈ P.roots, ‖y‖ ≤ ‖y - a‖) ∧ ‖P.eval y / Q.eval y‖ ≤ M) : ∀ z ∈ c.Z, ‖P.eval z / Q.eval z‖ ≤ M := by
  intro z u
  obtain ⟨C, n, C0, n0, e⟩ := chart_norm_eval_eq_mul_pow_of_no_roots c Q Q0 h
  have k' : ∀ b ∈ c.chartEndRadii, ∀ i, ‖P.coeff i‖ * ‖b‖ ^ i ≤ M * C * ‖b‖ ^ n := fun b m i => by
    obtain ⟨y, a, r, g, l⟩ := k b m
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (h y a)), e y a, ← mul_assoc] at l
    exact r ▸ (gauss_norm_coeff_mul_pow_le_norm_eval_of_generic P y g i).trans l
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (h z u)), e z u, ← mul_assoc]
  have k1 : ∀ i, ‖P.coeff i‖ ≤ M * C := fun i => by simpa using k' 1 ⟨one_ne_zero, .inl rfl⟩ i
  have M0 : 0 ≤ M * C := (norm_nonneg _).trans (k1 0)
  refine norm_eval_le_of_coeff_mul_pow_le _ _ fun i => ?_
  rcases le_or_gt n i with l | l
  · exact mul_le_mul (k1 i) (pow_le_pow_of_le_one (norm_nonneg _) u.2.1 l) (by positivity) M0
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l.le
  have w : c.ϖ ≠ 0 := fun e => by have := n0 e; omega
  have := k' _ ⟨w, .inr rfl⟩ i
  rw [pow_add, ← mul_assoc] at this ⊢
  exact mul_le_mul_of_nonneg_right ((le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 w) i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u.1 j) M0)) (by positivity)
theorem chart_norm_innerRadius_le_one : ‖c.ϖ‖ ≤ 1 := by
  rcases c.rad with h | h <;> rw [h]
  · simp
  have : ‖X.ζ c.a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero c.a (Fact.out : p.Prime).ne_zero)).1 (by rw [← norm_pow, (X.ep _).1.pow_eq_one, norm_one])
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [this])
theorem one_le_norm_intCast_of_not_dvd {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : 1 ≤ ‖(n : Qb p)‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
  exact not_lt.1 fun l => h (Padic.norm_intCast_lt_one_iff.1 l)
theorem generic_end_point_mem_chart {b y : Qb p} (m : b ∈ c.chartEndRadii) (r : ‖y‖ = ‖b‖) (g : ∀ a ∈ (c.g.map (algebraMap ℤ (Qb p))).roots, ‖y‖ ≤ ‖y - a‖) : y ∈ c.Z := by
  have l : ‖c.ϖ‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 := by rcases m.2 with h | h <;> simp [r, h, chart_norm_innerRadius_le_one c]
  refine ⟨l.1, l.2, (norm_aeval_intPolynomial_le_one _ l.2).antisymm ?_⟩
  have k := gauss_norm_coeff_mul_pow_le_norm_eval_of_generic _ y g
  rw [eval_map_algebraMap] at k
  rcases m.2 with h | h
  · obtain ⟨i, n⟩ := c.un.1
    exact (one_le_norm_intCast_of_not_dvd n).trans (by simpa [r, h] using k i)
  · exact (one_le_norm_intCast_of_not_dvd (c.un.2 (h ▸ m.1))).trans (by simpa using k 0)
end ProPGrothendieck.SenTheoryCharts
