import Mathlib
noncomputable section
open Filter Topology Polynomial
open IsUltrametricDist (norm_add_le_max)
namespace ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth

section
variable {V : Type} [SeminormedAddCommGroup V] [IsUltrametricDist V] {x y z : V} {r : ℝ}
theorem ult (h : ‖x‖ < r) (k : ‖y‖ < r) : ‖x + y‖ < r := (norm_add_le_max _ _).trans_lt (max_lt h k)
theorem usub (h : ‖x‖ < r) (k : ‖y‖ < r) : ‖x - y‖ < r := by rw [sub_eq_add_neg]; exact ult h (by simpa)
theorem ultrametric_norm_sum_lt₅ {ι : Type} {s : Finset ι} {f : ι → V} (r0 : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r :=
  Finset.sum_induction f (‖·‖ < r) (fun _ _ => ult) (by simpa) h
theorem near_iff (h : ‖x - y‖ < r) : ‖x‖ < r ↔ ‖y‖ < r := ⟨fun k => by simpa using usub k h, fun k => by simpa using ult h k⟩
end

theorem generic {ι : Type} (s : Finset ι) {e : ι → ℝ} (he : Function.Injective e) (μ : ι → ℝ) :
    ∀ᶠ ρ : ℝ in cofinite, 0 < ρ → ∀ (V : Type) [SeminormedAddCommGroup V] [IsUltrametricDist V] (x : ι → V),
      (∀ i ∈ s, ‖x i‖ = μ i * ρ ^ e i) → ∀ i ∈ s, ‖x i‖ ≤ ‖∑ i ∈ s, x i‖ := by
  classical
  filter_upwards [s.eventually_all.2 fun i _ => s.eventually_all.2 fun j _ =>
    eventually_cofinite_ne (Real.exp ((Real.log (μ j) - Real.log (μ i)) / (e i - e j)))] with ρ H ρ0 V _ _ x hx i hi
  obtain ⟨j, hj, m⟩ := s.exists_max_image (‖x ·‖) ⟨i, hi⟩
  refine (m i hi).trans (not_lt.1 fun c => ?_)
  have j0 := (norm_nonneg _).trans_lt c
  suffices k : ∀ i ∈ s.erase j, ‖x i‖ < ‖x j‖ by simpa [hj] using usub c (ultrametric_norm_sum_lt₅ j0 k)
  intro i k
  obtain ⟨n, hi⟩ := Finset.mem_erase.1 k
  refine (m i hi).lt_of_ne fun k => H i hi j hj ?_
  have lg (i) (hi : i ∈ s) (h : 0 < ‖x i‖) : Real.log ‖x i‖ = Real.log (μ i) + e i * Real.log ρ := by
    rw [hx i hi] at h ⊢
    rw [Real.log_mul (left_ne_zero_of_mul h.ne') (right_ne_zero_of_mul h.ne'), Real.log_rpow ρ0]
  refine (Real.exp_log ρ0).symm.trans (congrArg _ (eq_div_of_mul_eq (sub_ne_zero.2 (he.ne n)) ?_))
  linarith [lg j hj j0, lg i hi (j0.trans_eq k.symm), congrArg Real.log k]

theorem exists_gap {P : ℝ → Prop} (h : ∀ᶠ x in cofinite, P x) {a b : ℝ} (l : a < b) : ∃ c d, a < c ∧ c < d ∧ d < b ∧ ∀ x, c ≤ x → x ≤ d → P x := by
  obtain ⟨e, he, H⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset l).1 (h.filter_mono ((nhdsGT_le_nhdsNE a).trans (nhdsNE_le_cofinite a)))
  obtain ⟨c, c1, c2⟩ := exists_between he.1
  obtain ⟨d, d1, d2⟩ := exists_between c2
  exact ⟨c, d, c1, d1, d2.trans_le he.2, fun x u v => H ⟨c1.trans_le u, v.trans_lt d2⟩⟩

variable {Y : Type} [TopologicalSpace Y] {W : Set Y}

theorem ev_all {ι : Type} {l : Filter ι} (c : IsCompact W) {P : ι → Y → Prop} (h : ∀ y ∈ W, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) : ∀ᶠ i in l, ∀ y ∈ W, P i y :=
  (Eventually.curry (c.mem_prod_nhdsSet_of_forall h)).mono fun _ h => h.self_of_nhdsSet

theorem ev_pow (c : IsCompact W) {f g : Y → ℝ} (hf : ∀ y ∈ W, ContinuousAt f y) (hg : ∀ y ∈ W, ContinuousAt g y) (f0 : ∀ y, 0 ≤ f y)
    (f1 : ∀ y ∈ W, f y < 1) {ε : ℝ} (e0 : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ W, f y ^ n * g y < ε := ev_all c fun y m => by
  obtain ⟨a, a1, a2⟩ := exists_between (f1 y m)
  obtain ⟨b, hb⟩ := exists_nat_gt (g y)
  filter_upwards [(((tendsto_pow_atTop_nhds_zero_of_lt_one ((f0 y).trans a1.le) a2).mul_const (b : ℝ)).eventually_lt_const (u := ε) (by simpa)).prod_mk
    (((hf y m).eventually_lt_const a1).and ((hg y m).eventually_lt_const hb))] with z ⟨h, u, v⟩
  have := f0 z.2
  grw [v.le, u.le]; exact h

variable {k : Type} [NontriviallyNormedField k]

theorem split {S T : k[X] → Prop} (u : ∀ Q, IsUnit Q → S Q ∧ T Q) (mS : ∀ P Q, S P → S Q → S (P * Q)) (mT : ∀ P Q, T P → T Q → T (P * Q))
    (A : k[X]) {Q : k[X]} (Q0 : Q ≠ 0) (h : ∀ P, Irreducible P → P ∣ Q → S P ∨ T P) :
    ∃ A₁ Q₁ A₂ Q₂, S Q₁ ∧ T Q₂ ∧ degree A₁ < degree Q₁ ∧ Q = Q₁ * Q₂ ∧ A = A₁ * Q₂ + Q₁ * A₂ := by
  obtain ⟨S1, T1⟩ := u 1 isUnit_one
  obtain ⟨P, Q, s, t, rfl, a, b, e⟩ : ∃ Q₁ Q₂, S Q₁ ∧ T Q₂ ∧ Q = Q₁ * Q₂ ∧ IsCoprime Q₁ Q₂ := by
    induction Q using UniqueFactorizationMonoid.induction_on_coprime with
    | h0 => exact (Q0 rfl).elim
    | h1 i => exact ⟨_, 1, (u _ i).1, T1, by simp, isCoprime_one_right⟩
    | @hpr P i hP =>
      rcases i with _ | i
      · exact ⟨1, 1, S1, T1, by simp, isCoprime_one_right⟩
      rcases h P hP.irreducible (by simp) with s | s
      · exact ⟨_, 1, Submonoid.pow_mem ⟨⟨{P | S P}, mS _ _⟩, S1⟩ s (i + 1), T1, by simp, isCoprime_one_right⟩
      · exact ⟨1, _, S1, Submonoid.pow_mem ⟨⟨{P | T P}, mT _ _⟩, T1⟩ s (i + 1), by simp, isCoprime_one_left⟩
    | hcp c a b =>
      obtain ⟨P, Q, s, t, rfl, e⟩ := a (left_ne_zero_of_mul Q0) fun P i d => h P i (d.mul_right _)
      obtain ⟨P', Q', s', t', rfl, e'⟩ := b (right_ne_zero_of_mul Q0) fun P i d => h P i (d.mul_left _)
      replace c := c.isCoprime
      exact ⟨_, _, mS _ _ s s', mT _ _ t t', by ring, (e.mul_right c.of_mul_left_left.of_mul_right_right).mul_left
        (c.symm.of_mul_left_left.of_mul_right_right.mul_right e')⟩
  exact ⟨A * b % P, P, A * a + A * b / P * Q, Q, s, t, degree_mod_lt _ (left_ne_zero_of_mul Q0), rfl, by
    rw [EuclideanDomain.mod_eq_sub_mul_div]; linear_combination -A * e⟩

theorem exists_eqn {L : Type} [Field L] [Algebra k L] {x : L} (i : IsIntegral k x) {r : ℝ} (h : spectralNorm k L x < r) :
    ∃ (n : ℕ) (c : ℕ → k), x ^ n + ∑ i ∈ .range n, c i • x ^ i = 0 ∧ ∀ i ∈ Finset.range n, ‖c i‖ < r ^ (n - i) := by
  refine ⟨(minpoly k x).natDegree, (minpoly k x).coeff, ?_, fun j hj => ?_⟩
  · rw [← minpoly.aeval k x, aeval_eq_sum_range, Finset.sum_range_succ_comm, (minpoly.monic i).coeff_natDegree, one_smul]
  rw [Finset.mem_range] at hj
  have := (le_ciSup (spectralValueTerms_bddAbove (minpoly k x)) j).trans_lt h
  rwa [spectralValueTerms_of_lt_natDegree _ hj, one_div, Real.rpow_inv_lt_iff_of_pos (norm_nonneg _) ((spectralNorm_nonneg _).trans h.le) (by simpa),
    ← Nat.cast_sub hj.le, Real.rpow_natCast] at this

open IntermediateField in
theorem norm_eq_spectral [IsUltrametricDist k] [CompleteSpace k] {L : Type} [NormedField L] [NormedAlgebra k L] {x : L} (i : IsIntegral k x) :
    ‖x‖ = spectralNorm k L x := by
  have := adjoin.finiteDimensional i
  exact (spectralNorm_unique_field_norm_ext (K := k) (L := k⟮x⟯) (f := (NormedField.toAbsoluteValue L).comp (algebraMap k⟮x⟯ L).injective)
    (norm_algebraMap' L) (AdjoinSimple.gen k x)).trans (congrArg spectralValue (minpoly_gen k x))

theorem integral_aeval {L : Type} [Field L] [Algebra k L] {z : L} {Q : k[X]} (Q0 : Q ≠ 0) (h : aeval z Q = 0) (F : k[X]) : IsIntegral k (aeval z F) :=
  adjoin_le_integralClosure (IsAlgebraic.isIntegral ⟨Q, Q0, h⟩) (aeval_mem_adjoin_singleton _ _)

variable {Ω : Y → Type} [∀ y, NormedField (Ω y)] [∀ y, NormedAlgebra k (Ω y)] [∀ y, IsUltrametricDist (Ω y)] (u : ∀ y, Ω y) (F : k[X])

abbrev fr (A Q : k[X]) (y : Y) : Ω y := aeval (u y) A / aeval (u y) Q

def ZerosInside (r : ℝ) (Q : k[X]) : Prop := ∃ (n : ℕ) (B : k[X]), Q ∣ F ^ n + B ∧ B.degree < (F ^ n).degree ∧
  ∀ y, r ≤ ‖aeval (u y) F‖ → ‖aeval (u y) B‖ < ‖aeval (u y) F‖ ^ n
def Out (r : ℝ) (Q : k[X]) : Prop := ∃ B : k[X], Q ∣ 1 + B ∧ ∀ y, ‖aeval (u y) F‖ ≤ r → ‖aeval (u y) B‖ < 1

variable {F}

theorem degree_mul_lt {a b c d : k[X]} (h : a.degree < c.degree) (l : b.degree ≤ d.degree) (d0 : d ≠ 0) : (a * b).degree < (c * d).degree := by
  rw [degree_mul, degree_mul]; exact (add_le_add le_rfl l).trans_lt (WithBot.add_lt_add_right (degree_ne_bot.2 d0) h)

theorem split_at (F0 : F ≠ 0) (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] {r s : ℝ} (s0 : 0 < s) (A : k[X]) {Q : k[X]} (Q0 : Q ≠ 0)
    (h : ∀ z : L, aeval z Q = 0 → r ≤ spectralNorm k L (aeval z F) → ¬ spectralNorm k L (aeval z F) ≤ s)
    (inv : ∀ z : L, IsIntegral k z → spectralNorm k L z⁻¹ = (spectralNorm k L z)⁻¹) :
    ∃ A₁ Q₁ A₂ Q₂, (0 < F.natDegree → ZerosInside u F r Q₁ ∧ (r ≤ 0 → IsUnit Q₁)) ∧ Out u F s Q₂ ∧ degree A₁ < degree Q₁ ∧ Q = Q₁ * Q₂ ∧ A = A₁ * Q₂ + Q₁ * A₂ := by
  refine split (fun Q i => ⟨fun _ => ⟨⟨0, 0, i.dvd, by simp⟩, fun _ => i⟩, 0, i.dvd, by simp⟩) (fun P Q a b d => ?_) ?_ A Q0 fun P i d => ?_
  · obtain ⟨⟨n, B, a1, a2, a3⟩, a4⟩ := a d
    obtain ⟨⟨m, D, b1, b2, b3⟩, b4⟩ := b d
    refine ⟨⟨n + m, B * (F ^ m + D) + D * F ^ n, (mul_dvd_mul a1 b1).trans (dvd_of_eq (by ring)), (degree_add_le _ _).trans_lt (max_lt ?_ ?_), fun y l => ?_⟩, fun l => (a4 l).mul (b4 l)⟩
    · rw [pow_add]; exact degree_mul_lt a2 (degree_add_eq_left_of_degree_lt b2).le (pow_ne_zero _ F0)
    · rw [add_comm, pow_add]; exact degree_mul_lt b2 le_rfl (pow_ne_zero _ F0)
    simp only [mul_add, map_add, map_mul, map_pow, pow_add]
    refine ult (ult ?_ ?_) ?_ <;> simp only [norm_mul, norm_pow] <;> nlinarith only [a3 y l, b3 y l, norm_nonneg (aeval (u y) B), norm_nonneg (aeval (u y) D)]
  · rintro P Q ⟨B, a1, a2⟩ ⟨D, b1, b2⟩
    refine ⟨B + D + B * D, (mul_dvd_mul a1 b1).trans (dvd_of_eq (by ring)), fun y l => ?_⟩
    simp only [map_add]
    exact ult (ult (a2 y l) (b2 y l)) (by simpa using mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (a2 y l) (b2 y l).le)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero L P (degree_pos_of_irreducible i).ne'
  have I := integral_aeval i.ne_zero hz F
  refine (lt_or_ge (spectralNorm k L (aeval z F)) r).imp (fun l d => ?_) fun l => ?_
  · obtain ⟨n, c, e, hc⟩ := exists_eqn I l
    have r0 := (spectralNorm_nonneg _).trans_lt l
    refine ⟨⟨n, ∑ i ∈ .range n, c i • F ^ i, (i.dvd_iff_aeval_eq_zero hz).1 (by simpa using e), ?_, fun y l => ?_⟩, fun c => (c.not_gt r0).elim⟩
    · exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (degree_ne_bot.2 (pow_ne_zero _ F0)).bot_lt).2 fun i m =>
        (degree_smul_le _ _).trans_lt (degree_lt_degree (by simpa [d] using m)))
    have y0 := r0.trans_le l
    rw [map_sum]; refine ultrametric_norm_sum_lt₅ (by positivity) fun i m => ?_
    rw [map_smul, map_pow, norm_smul, norm_pow, ← pow_sub_mul_pow _ (Finset.mem_range.1 m).le]
    exact mul_lt_mul_of_pos_right ((hc i m).trans_le (by gcongr)) (by positivity)
  · replace l := not_le.1 (h z (aeval_eq_zero_of_dvd_aeval_eq_zero d hz) l)
    have z0 : aeval z F ≠ 0 := fun c => s0.not_gt (by rwa [c, spectralNorm_zero] at l)
    obtain ⟨n, c, e, hc⟩ := exists_eqn I.inv ((inv _ I).trans_lt (inv_strictAnti₀ s0 l))
    refine ⟨∑ i ∈ .range n, c i • F ^ (n - i), (i.dvd_iff_aeval_eq_zero hz).1 ?_, fun y l => ?_⟩
    · rw [← mul_zero (aeval z F ^ n), ← e, mul_add, Finset.mul_sum, map_add, map_sum]
      exact congrArg₂ _ (by simp [z0]) (Finset.sum_congr rfl fun i m => by simp [pow_sub₀ _ z0 (Finset.mem_range.1 m).le])
    rw [map_sum]; refine ultrametric_norm_sum_lt₅ one_pos fun i m => ?_
    grw [map_smul, map_pow, norm_smul, norm_pow, l, ← lt_div_iff₀ (by positivity)]
    simpa using hc i m

variable (F) in
def IsLaurentPolynomialIn (S : Set ℤ) (g : ∀ y, Ω y) : Prop := ∃ L : ℤ →₀ k[X], (∀ i, (L i).degree < F.degree) ∧ (∀ i ∉ S, L i = 0) ∧
  ∀ y, g y = L.sum fun i a => aeval (u y) a * aeval (u y) F ^ i

variable {u} {S : Set ℤ} {g g' : ∀ y, Ω y}

theorem IsLaurentPolynomialIn.sub : IsLaurentPolynomialIn u F S g → IsLaurentPolynomialIn u F S g' → IsLaurentPolynomialIn u F S (g - g') := fun ⟨L, a, b, c⟩ ⟨L', a', b', c'⟩ =>
  ⟨L - L', fun i => (degree_sub_le _ _).trans_lt (max_lt (a i) (a' i)), fun i h => by simp [b i h, b' i h], fun y => by
    rw [Finsupp.sum_sub_index (by simp [sub_mul]), ← c, ← c']; rfl⟩

theorem IsLaurentPolynomialIn.mono {T} (l : S ⊆ T) : IsLaurentPolynomialIn u F S g → IsLaurentPolynomialIn u F T g := Exists.imp fun _ h => ⟨h.1, fun i n => h.2.1 i (mt (@l i) n), h.2.2⟩

variable (u) in
theorem exists_isLaurentPolynomialIn (F0 : F ≠ 0) (n : ℕ) (m : ℤ) {B : k[X]} (d : B.degree < (F ^ n).degree) :
    ∃ g, IsLaurentPolynomialIn u F (.Ico m (n + m)) g ∧ ∀ y, aeval (u y) F ≠ 0 ∨ m = 0 → g y = aeval (u y) B * aeval (u y) F ^ m := by
  have b := (degree_ne_bot.2 F0).bot_lt
  induction n generalizing B with
  | zero => exact ⟨0, ⟨0, fun _ => b, by simp⟩, by simp [show B = 0 by simpa [Nat.WithBot.lt_zero_iff] using d]⟩
  | succ n ih =>
    have n0 := pow_ne_zero n F0
    obtain ⟨g, h, e⟩ := ih (degree_mod_lt B n0)
    refine ⟨_, (h.mono (Set.Ico_subset_Ico_right (by simp))).sub ⟨.single (n + m) (-(B / F ^ n)), fun i => ?_,
      fun i h => Finsupp.single_eq_of_ne (by rintro rfl; simp at h), fun _ => rfl⟩, fun y c => ?_⟩
    · rw [Finsupp.single_apply]; split_ifs; swap; exact b
      rw [degree_neg]
      rcases lt_or_ge B.degree (F ^ n).degree with l | l
      · rwa [(Polynomial.div_eq_zero_iff n0).2 l]
      · rw [← degree_add_div n0 l, pow_succ, degree_mul] at d; exact lt_of_add_lt_add_left d
    have : aeval (u y) F ^ (n + m) = aeval (u y) F ^ n * aeval (u y) F ^ m := by rcases c with c | c <;> simp [zpow_add₀, c]
    rw [Pi.sub_apply, e y c, Finsupp.sum_single_index (by simp), this, EuclideanDomain.mod_eq_sub_mul_div]; simp; ring

variable (cont : ∀ P : k[X], Continuous fun y => ‖aeval (u y) P‖) {A Q : k[X]} {r ε : ℝ} (c : IsCompact W) (e0 : 0 < ε)
include cont c e0

theorem geom (A : k[X]) {M B : k[X]} (d : Q ∣ M + B) (h : ∀ y ∈ W, ‖aeval (u y) B‖ < ‖aeval (u y) M‖) :
    ∃ n P, M ^ (n + 1) - (-B) ^ (n + 1) = Q * P ∧ ∀ y ∈ W, aeval (u y) Q ≠ 0 ∧ ‖fr u A Q y - fr u (A * P) (M ^ (n + 1)) y‖ < ε := by
  have Q0 (y) (m : y ∈ W) : aeval (u y) Q ≠ 0 := fun z => (h y m).ne (by
    rw [eq_neg_of_add_eq_zero_left ((map_add _ _ _).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero d z)), norm_neg])
  have M0 (y m) := (norm_nonneg _).trans_lt (h y m)
  obtain ⟨n, H⟩ := ((tendsto_add_atTop_nat 1).eventually (ev_pow c (fun y m => (cont B).continuousAt.div₀ (cont M).continuousAt (M0 y m).ne')
    (fun y m => (cont A).continuousAt.div₀ (cont Q).continuousAt (norm_ne_zero_iff.2 (Q0 y m))) (fun _ => by positivity)
    (fun y m => (div_lt_one (M0 y m)).2 (h y m)) e0)).exists
  obtain ⟨P, e⟩ := (sub_neg_eq_add M B ▸ d).trans (sub_dvd_pow_sub_pow M (-B) (n + 1))
  refine ⟨n, P, e, fun y m => ⟨Q0 y m, ?_⟩⟩
  have a := Q0 y m
  have b := norm_pos_iff.1 (M0 y m)
  rw [show fr u A Q y - fr u (A * P) (M ^ (n + 1)) y = fr u (M ^ (n + 1) - Q * P) (M ^ (n + 1)) y * fr u A Q y by simp [fr]; field_simp, ← e]
  simpa [div_pow] using H y m

theorem ZerosInside.approx (h : ZerosInside u F r Q) (F0 : F ≠ 0) (r0 : 0 < r) (d : A.degree < Q.degree) (hW : ∀ y ∈ W, r ≤ ‖aeval (u y) F‖) :
    ∃ g, IsLaurentPolynomialIn u F (.Iio 0) g ∧ ∀ y ∈ W, aeval (u y) Q ≠ 0 ∧ ‖fr u A Q y - g y‖ < ε := by
  obtain ⟨n, B, h1, h2, h3⟩ := h
  obtain ⟨m, P, e, H⟩ := geom cont c e0 A h1 fun y m => by simpa using h3 y (hW y m)
  have l : (Q * P).degree = ((F ^ n) ^ (m + 1)).degree := e ▸ degree_sub_eq_left_of_degree_lt (by
    rw [pow_succ', pow_succ']
    exact degree_mul_lt (by rwa [degree_neg]) (by rw [degree_pow, degree_pow _ m, degree_neg]; gcongr) (by simp [F0]))
  rw [← pow_mul] at l H
  generalize n * (m + 1) = N at l H
  obtain ⟨g, a, b⟩ := exists_isLaurentPolynomialIn u F0 N (-N) (l ▸ degree_mul_lt d (le_refl P.degree) (right_ne_zero_of_mul (ne_zero_of_degree_ge_degree l.ge (pow_ne_zero _ F0))))
  refine ⟨g, a.mono fun _ h => by simpa using h.2, fun y m => ?_⟩
  rw [b y (.inl (norm_pos_iff.1 (r0.trans_le (hW y m))))]
  simpa [fr, div_eq_mul_inv] using H y m

theorem Out.approx (h : Out u F r Q) (F0 : 0 < F.natDegree) (A) (hW : ∀ y ∈ W, ‖aeval (u y) F‖ ≤ r) :
    ∃ g, IsLaurentPolynomialIn u F (.Ici 0) g ∧ ∀ y ∈ W, aeval (u y) Q ≠ 0 ∧ ‖fr u A Q y - g y‖ < ε := by
  obtain ⟨B, h1, h2⟩ := h
  obtain ⟨m, P, -, H⟩ := geom cont c e0 A h1 fun y m => by simpa using h2 y (hW y m)
  obtain ⟨g, a, b⟩ := exists_isLaurentPolynomialIn u (ne_zero_of_natDegree_gt F0) ((A * P).natDegree + 1) 0 (B := A * P) (degree_lt_degree (by rw [natDegree_pow]; nlinarith only [F0]))
  exact ⟨g, a.mono fun _ h => h.1, fun y m => by simpa [b, fr] using H y m⟩

end ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth
