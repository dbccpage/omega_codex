import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Filter Polynomial
variable (p : ℕ) [hp : Fact p.Prime] {K I J : Type} [NontriviallyNormedField K] [CharP K p]
theorem t1_up {R : Subring K} {a : K} {s t : ℕ} (h : a ^ p ^ s ∈ R) (hst : s ≤ t) : a ^ p ^ t ∈ R := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [pow_add, pow_mul]; exact R.pow_mem h _
def subringExtension (R : Subring K) : Subring K where
  carrier := {c | ∃ s, c ^ p ^ s ∈ R}
  mul_mem' := fun ⟨s, h⟩ ⟨t, h'⟩ => ⟨s + t, by rw [mul_pow]; exact R.mul_mem (t1_up p h (by omega)) (t1_up p h' (by omega))⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨s, h⟩ ⟨t, h'⟩ => ⟨s + t, by rw [add_pow_char_pow]; exact R.add_mem (t1_up p h (by omega)) (t1_up p h' (by omega))⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨s, h⟩ => ⟨s, by rw [neg_pow]; exact R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) h⟩
variable {p} {π : K} {g : I → J → K}
theorem t1_ev {μ : K} (h : μ ∈ WeightZeroConstants p π g) {ε : ℝ} (h0 : 0 < ε) : ∀ᶠ n in atTop, ∃ a : J → K, IsPolynomialOfDegreeLE₂ (subringExtension p (.closure {π})) g (ε * p ^ n) a ∧ ∀ j, ‖μ ^ p ^ n - a j‖ ≤ ε ^ p ^ n := by
  obtain ⟨n, a, h1, h2⟩ := h ε h0
  refine eventually_atTop.2 ⟨n, fun m hm => ?_⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨a ^ p ^ u, (IsPolynomialOfDegreeLE₂.pow (A := subringExtension p (.closure {π})) h1 _).le (le_of_eq (by push_cast; ring)), fun j => ?_⟩
  rw [pow_add, pow_mul, pow_mul, Pi.pow_apply, ← sub_pow_char_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h2 j) _
theorem t1_root {a : K} (h : a ^ p ∈ WeightZeroConstants p π g) : a ∈ WeightZeroConstants p π g := fun ε h0 => by
  obtain ⟨n, b, h1, h2⟩ := h (min (ε ^ p) ε) (lt_min (by positivity) h0)
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.one_le
  refine ⟨n + 1, b, h1.le (mul_le_mul (min_le_right _ _) (pow_le_pow_right₀ p1 (by omega)) (by positivity) h0.le), fun j => ?_⟩
  rw [pow_succ' p, pow_mul, pow_mul]
  exact (h2 j).trans (pow_le_pow_left₀ (by positivity) (min_le_left _ _) _)
theorem t1_roots {a : K} (n : ℕ) (h : a ^ p ^ n ∈ WeightZeroConstants p π g) : a ∈ WeightZeroConstants p π g := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (t1_root (by rwa [← pow_mul, ← pow_succ]))
theorem t1_base {a : K} (h : a ∈ Subring.closure {π}) : a ∈ WeightZeroConstants p π g := fun ε h0 =>
  ⟨0, fun _ => a, isPolynomialOfDegreeLE_const (A := subringExtension p (.closure {π})) ⟨0, by simpa⟩ (by positivity), by simp [h0.le]⟩
variable [IsUltrametricDist K]
theorem t1_add {a b : K} {c : ℝ} (h : ‖a‖ ≤ c) (h' : ‖b‖ ≤ c) : ‖a + b‖ ≤ c := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h h')
theorem t1_closed : IsClosed (WeightZeroConstants p π g) := by
  refine isClosed_of_closure_subset fun μ hμ ε h0 => ?_
  obtain ⟨ν, h, hd⟩ := Metric.mem_closure_iff.1 hμ ε h0
  obtain ⟨n, a, h1, h2⟩ := h ε h0
  refine ⟨n, a, h1, fun j => ?_⟩
  rw [show μ ^ p ^ n - a j = (μ - ν) ^ p ^ n + (ν ^ p ^ n - a j) by rw [sub_pow_char_pow]; ring]
  exact t1_add (by rw [norm_pow, ← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg hd.le _) (h2 j)
theorem t1_mul {μ ν : K} (h : μ ∈ WeightZeroConstants p π g) (h' : ν ∈ WeightZeroConstants p π g) : μ * ν ∈ WeightZeroConstants p π g := fun ε h0 => by
  set M := ‖μ‖ + ‖ν‖ + 2 + ε with hM
  have := norm_nonneg μ; have := norm_nonneg ν
  have M0 : 0 < M := by positivity
  have e0 : 0 < ε / M := by positivity
  have e2 : ε / M ≤ ε / 2 := div_le_div_of_nonneg_left h0.le two_pos (by linarith)
  obtain ⟨n, ⟨a, h1, h2⟩, b, k1, k2⟩ := ((t1_ev h e0).and (t1_ev h' e0)).exists
  refine ⟨n, a * b, (h1.mul k1).le (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)), fun j => ?_⟩
  have key : ∀ (x y : K) (c : ℝ), 0 ≤ c → c ≤ M → ‖x‖ ≤ c ^ p ^ n → ‖y‖ ≤ (ε / M) ^ p ^ n → ‖x * y‖ ≤ ε ^ p ^ n := fun x y c c0 c1 hx hy => by
    rw [norm_mul]; refine (mul_le_mul hx hy (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← mul_div_assoc, div_le_iff₀ M0]; nlinarith
  rw [show (μ * ν) ^ p ^ n - (a * b) j = μ ^ p ^ n * (ν ^ p ^ n - b j) + ν ^ p ^ n * (μ ^ p ^ n - a j) + -(μ ^ p ^ n - a j) * (ν ^ p ^ n - b j) by simp only [mul_pow, Pi.mul_apply]; ring]
  exact t1_add (t1_add (key _ _ ‖μ‖ ‹_› (by linarith) (norm_pow _ _).le (k2 j)) (key _ _ ‖ν‖ ‹_› (by linarith) (norm_pow _ _).le (h2 j))) (key _ _ (ε / M) e0.le (by linarith) (by rw [norm_neg]; exact h2 j) (k2 j))
variable (p π g) in
def approximationSubring : Subring K where
  carrier := WeightZeroConstants p π g
  mul_mem' := t1_mul
  one_mem' := t1_base (one_mem _)
  zero_mem' := t1_base (zero_mem _)
  neg_mem' := fun h => by simpa using t1_mul (t1_base (neg_mem (one_mem _))) h
  add_mem' := fun {μ ν} h h' ε h0 => by
    obtain ⟨n, ⟨a, h1, h2⟩, b, k1, k2⟩ := ((t1_ev h h0).and (t1_ev h' h0)).exists
    refine ⟨n, a + b, h1.add k1, fun j => ?_⟩
    rw [add_pow_char_pow, Pi.add_apply, add_sub_add_comm]; exact t1_add (h2 j) (k2 j)
omit hp [CharP K p] [IsUltrametricDist K] in
theorem subfieldClosureCondition_and_subset_hull (A : Set K) : SubfieldClosureCondition p (AuxiliarySubfieldHull p A) ∧ A ⊆ AuxiliarySubfieldHull p A := by
  refine ⟨⟨?_, fun a h => Subfield.mem_sInf.2 fun E hE => hE.2.2 a (Subfield.mem_sInf.1 h E hE)⟩, fun a h => Subfield.mem_sInf.2 fun E hE => hE.1 h⟩
  rw [AuxiliarySubfieldHull, Subfield.coe_sInf]; exact isClosed_biInter fun E hE => hE.2.1
theorem t1_lt {a b : K} {c : ℝ} (h : ‖a‖ < c) (h' : ‖b‖ < c) : ‖a + b‖ < c := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt h h')
theorem t1_eq {a b : K} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h' : ‖-(a - b)‖ < ‖a‖ := by rwa [norm_neg]
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h'.ne'
  rw [max_eq_left h'.le] at e; simpa using e
variable [CompleteSpace K] [IsAlgClosed K]
theorem subset_closure_of_approx_inverse (R : Subring K) {A : Set K} (hA : A ⊆ R) (hi : ∀ y ∈ R, y ≠ 0 → ∃ h ∈ R, ‖1 - y * h‖ < 1) : (AuxiliarySubfieldHull p A : Set K) ⊆ closure (subringExtension p R) := by
  let S := (subringExtension p R).topologicalClosure
  have inv : ∀ z ∈ S, z⁻¹ ∈ S := fun z hz => by
    by_cases z0 : z = 0
    · simp [z0]
    obtain ⟨y, ⟨s, hy⟩, hd⟩ := Metric.mem_closure_iff.1 hz ‖z‖ (norm_pos_iff.2 z0)
    rw [dist_eq_norm] at hd
    have e := t1_eq hd
    have y0 : y ≠ 0 := by rw [← norm_pos_iff, e]; exact norm_pos_iff.2 z0
    obtain ⟨h, hh, h1⟩ := hi _ hy (pow_ne_zero _ y0)
    have q0 : p ^ s ≠ 0 := pow_ne_zero _ hp.1.ne_zero
    have n1 : ‖y ^ p ^ s * h‖ = 1 := (t1_eq (a := (1 : K)) (by rwa [norm_one])).trans norm_one
    have h2 : ‖1 - z ^ p ^ s * h‖ < 1 := by
      rw [show 1 - z ^ p ^ s * h = 1 - y ^ p ^ s * h + -(((z - y) / y) ^ p ^ s * (y ^ p ^ s * h)) by rw [div_pow, sub_pow_char_pow]; field_simp; ring]
      refine t1_lt h1 ?_
      rw [norm_neg, norm_mul, n1, mul_one, norm_pow, norm_div]
      exact pow_lt_one₀ (by positivity) ((div_lt_one (norm_pos_iff.2 y0)).2 (e ▸ hd)) q0
    have hS : h ∈ S := subset_closure ⟨0, by simpa⟩
    have h3 := (hasSum_geometric_of_norm_lt_one h2).tendsto_sum_nat
    have h4 : (1 - (1 - z ^ p ^ s * h))⁻¹ ∈ S := isClosed_closure.mem_of_tendsto h3 (.of_forall fun n => S.sum_mem fun i _ => S.pow_mem (S.sub_mem S.one_mem (S.mul_mem (S.pow_mem hz _) hS)) i)
    have h0 : h ≠ 0 := by rintro rfl; simp at n1
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero q0
    convert S.mul_mem h4 (S.mul_mem (S.pow_mem hz k) hS) using 1
    rw [hk, sub_sub_cancel, Nat.succ_eq_add_one]; field_simp; ring
  refine fun a ha => Subfield.mem_sInf.1 ha { S with inv_mem' := inv } ⟨fun y hy => subset_closure ⟨0, by simpa using hA hy⟩, isClosed_closure, fun b hb => Metric.mem_closure_iff.2 fun ε h0 => ?_⟩
  obtain ⟨y, ⟨s, hy⟩, hd⟩ := Metric.mem_closure_iff.1 hb (ε ^ p) (by positivity)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y hp.1.pos
  refine ⟨r, ⟨s + 1, by rwa [pow_succ' p, pow_mul]⟩, ?_⟩
  rw [dist_eq_norm, ← sub_pow_char, norm_pow] at hd
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ _ h0.le hd
theorem t1_am (R : Subring K) {A : Set K} (hA : A ⊆ R) (hπ : π ∈ A) (hi : ∀ y ∈ R, y ≠ 0 → ∃ h ∈ R, ‖1 - y * h‖ < 1) (hs : ∀ y ∈ R, ‖y‖ < 1 → y ∈ WeightZeroConstants p π g) : WeightZeroSubfieldCondition p π g (AuxiliarySubfieldHull p A) := by
  refine ⟨(subfieldClosureCondition_and_subset_hull A).1, (subfieldClosureCondition_and_subset_hull A).2 hπ, fun μ hμ h1 => t1_closed.closure_subset (Metric.mem_closure_iff.2 fun ε h0 => ?_)⟩
  obtain ⟨y, ⟨s, hy⟩, hd⟩ := Metric.mem_closure_iff.1 (subset_closure_of_approx_inverse R hA hi hμ) _ (lt_min h0 one_pos)
  refine ⟨y, t1_roots s (hs _ hy ?_), hd.trans_le (min_le_left _ _)⟩
  have : ‖y‖ < 1 := by
    have := t1_lt h1 (b := y - μ) (by rw [← dist_eq_norm, dist_comm]; exact hd.trans_le (min_le_right _ _))
    simpa using this
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) this (pow_ne_zero _ hp.1.ne_zero)
omit [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K] in
variable (p) in
theorem t1_int (j : ℤ) (h : (j : K) ≠ 0) : (j : K) ^ (p - 1) = 1 ∧ ‖(j : K)‖ = 1 := by
  have e : (j : K) ^ (p - 1) = 1 := by
    have := map_intCast (frobenius K p) j
    rw [frobenius_def, ← Nat.sub_add_cancel hp.1.one_le, pow_succ] at this
    exact mul_right_cancel₀ h (by rw [one_mul]; exact this)
  refine ⟨e, (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_ne_zero_of_lt hp.1.one_lt)).1 (by rw [← norm_pow, e, norm_one])⟩
omit [CompleteSpace K] [IsAlgClosed K] [CharP K p] in
theorem t1_cl (h1 : ‖π‖ < 1) {c : K} (h : c ∈ Subring.closure {π}) : ∃ j : ℤ, ∃ c' ∈ Subring.closure {π}, c = j + π * c' ∧ ‖π * c'‖ < 1 := by
  have πm : π ∈ Subring.closure {π} := Subring.subset_closure rfl
  have : ∃ j : ℤ, ∃ c' ∈ Subring.closure {π}, c = j + π * c' := by
    induction h using Subring.closure_induction with
    | mem x hx => exact ⟨0, 1, one_mem _, by simpa using hx⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | one => exact ⟨1, 0, zero_mem _, by simp⟩
    | add x y _ _ hx hy => obtain ⟨j, a, ha, rfl⟩ := hx; obtain ⟨k, b, hb, rfl⟩ := hy; exact ⟨j + k, a + b, add_mem ha hb, by push_cast; ring⟩
    | neg x _ hx => obtain ⟨j, a, ha, rfl⟩ := hx; exact ⟨-j, -a, neg_mem ha, by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨j, a, ha, rfl⟩ := hx; obtain ⟨k, b, hb, rfl⟩ := hy
      exact ⟨j * k, j * b + k * a + π * (a * b), add_mem (add_mem (mul_mem (intCast_mem _ _) hb) (mul_mem (intCast_mem _ _) ha)) (mul_mem πm (mul_mem ha hb)), by push_cast; ring⟩
  obtain ⟨j, c', hc, e⟩ := this
  have : c' ∈ integralCoefficientSubring K := (Subring.closure_le (t := integralCoefficientSubring K)).2 (by rintro _ rfl; exact h1.le) hc
  exact ⟨j, c', hc, e, by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h1 this⟩
omit [CompleteSpace K] [IsAlgClosed K] in
include hp in
variable (p) in
theorem t1_unit (h1 : ‖π‖ < 1) {c : K} (h : c ∈ Subring.closure {π}) (c0 : c ≠ 0) : ∃ (k : ℕ) (j : ℤ), ∃ u ∈ Subring.closure {π}, c = π ^ k * u ∧ ‖u‖ = 1 ∧ ‖1 - u * j‖ < 1 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 c0) h1
  induction N generalizing c with
  | zero => exact absurd ((Subring.closure_le (t := integralCoefficientSubring K)).2 (by rintro _ rfl; exact h1.le) h) (not_le.2 (by simpa using hN))
  | succ N ih =>
    obtain ⟨j, c', hc, rfl, hs⟩ := t1_cl h1 h
    by_cases j0 : (j : K) = 0
    · rw [j0, zero_add] at c0 hN ⊢
      obtain ⟨k, i, u, hu, rfl, o⟩ := ih hc (right_ne_zero_of_mul c0) (by rw [norm_mul, pow_succ'] at hN; exact lt_of_mul_lt_mul_left hN (norm_nonneg _))
      exact ⟨k + 1, i, u, hu, by ring, o⟩
    obtain ⟨e, n1⟩ := t1_int p j j0
    refine ⟨0, j ^ (p - 2), _, h, by simp, by rw [← n1]; exact t1_eq (by simpa [n1] using hs), ?_⟩
    have : (j : K) * j ^ (p - 2) = 1 := by rw [← pow_succ', ← e]; congr 1; have := hp.1.two_le; omega
    rw [Int.cast_pow, add_mul, this]; simpa [n1] using hs
omit hp [CharP K p] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
theorem t1_loc (R : Subring K) (hπ : π ∈ R) : ∃ S : Subring K, ∀ y, y ∈ S ↔ ∃ m : ℕ, π ^ m * y ∈ R :=
  ⟨{ carrier := {y | ∃ m : ℕ, π ^ m * y ∈ R}
     mul_mem' := fun ⟨m, h⟩ ⟨n, h'⟩ => ⟨m + n, by convert R.mul_mem h h' using 1; ring⟩
     add_mem' := fun ⟨m, h⟩ ⟨n, h'⟩ => ⟨m + n, by convert R.add_mem (R.mul_mem (R.pow_mem hπ n) h) (R.mul_mem (R.pow_mem hπ m) h') using 1; ring⟩
     one_mem' := ⟨0, by simp⟩
     zero_mem' := ⟨0, by simp⟩
     neg_mem' := fun ⟨m, h⟩ => ⟨m, by simpa using h⟩ }, fun _ => Iff.rfl⟩
omit [CompleteSpace K] [IsAlgClosed K] in
include hp in
variable (p) in
theorem t1_inv (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {y : K} {m : ℕ} (hm : π ^ m * y ∈ Subring.closure {π}) (y0 : y ≠ 0) : ∃ (k : ℕ) (j : ℤ), ‖1 - y * (π ^ m / π ^ k * j)‖ < 1 ∧ π ^ k * (π ^ m / π ^ k * j) ∈ Subring.closure {π} := by
  obtain ⟨k, j, u, hu, e, -, o⟩ := t1_unit p h1 hm (mul_ne_zero (pow_ne_zero _ h0) y0)
  refine ⟨k, j, ?_, ?_⟩
  · convert o using 3; field_simp; linear_combination j * e
  · convert mul_mem (pow_mem (Subring.subset_closure (Set.mem_singleton π)) m) (intCast_mem _ j) using 1; field_simp
omit hp [CharP K p] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
theorem t1_holds : T1 := by
  intro p K _ _ _ _ _ π hp _ h0 h1 I J g _
  have := Fact.mk hp
  have πm : π ∈ Subring.closure {π} := Subring.subset_closure rfl
  obtain ⟨S, hS⟩ := t1_loc _ πm
  refine ⟨⟨approximationSubring p π g, rfl⟩, t1_closed, fun a => t1_root, t1_am S (by rintro _ rfl; exact (hS _).2 ⟨0, by simpa⟩) rfl (fun y hy y0 => ?_) fun y hy hs => ?_⟩
  · obtain ⟨m, hm⟩ := (hS y).1 hy
    obtain ⟨k, j, o, o'⟩ := t1_inv p h0 h1 hm y0
    exact ⟨_, (hS _).2 ⟨k, o'⟩, o⟩
  · by_cases y0 : y = 0
    · exact t1_base (y0 ▸ zero_mem _)
    obtain ⟨m, hm⟩ := (hS y).1 hy
    obtain ⟨k, j, u, hu, e, n1, -⟩ := t1_unit p h1 hm (mul_ne_zero (pow_ne_zero _ h0) y0)
    have pp := norm_pos_iff.2 h0
    have : m ≤ k := by
      have := congrArg norm e
      rw [norm_mul, norm_mul, n1, mul_one, norm_pow, norm_pow] at this
      exact (pow_le_pow_iff_right_of_lt_one₀ pp h1).1 (this ▸ mul_le_of_le_one_right (by positivity) hs.le)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le this
    rw [pow_add, mul_assoc] at e
    exact t1_base (mul_left_cancel₀ (pow_ne_zero _ h0) e ▸ mul_mem (pow_mem πm i) hu)
end ProPGrothendieck.CurveTowers.U.V
