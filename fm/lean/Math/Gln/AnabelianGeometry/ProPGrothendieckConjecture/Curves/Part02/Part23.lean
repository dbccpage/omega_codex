import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.CyclotomicNorms

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.R ProPGrothendieck.AbsoluteGenusZero Multiplicative Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]

theorem co_bd {E b d c i k M m : ℕ} (h1 : c < i) (h2 : i ≤ b) (h3 : p ^ c < d) (h4 : ¬ p ∣ M) (h5 : (p ^ c * M + 1) * 4 < 1 * E) (h6 : 4 * ((p ^ c + k) * m) < p ^ b) (h7 : 4 * m + 2 ≤ p ^ b)
    (h8 : p ^ c * M * (p ^ b - 1) * p ^ c < d * m) : Bd p E b d c i k M (m / E) (1 / E) := by
  refine ⟨h1, h2, h3, h4, fun N hN => ?_⟩
  have b4 : (1 : ℝ) ≤ p ^ c * M := by exact_mod_cast Nat.mul_pos (pow_pos hp.out.pos c) (Nat.pos_of_ne_zero fun h : M = 0 => h4 (h ▸ dvd_zero _))
  have b5 : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hp.out.two_le)
  have E0 : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have b8 : (p : ℝ) ^ c * M * (p ^ b - 1) * p ^ c < d * m := by
    rw [← Nat.cast_pow p b, ← Nat.cast_pred (by omega)]; exact_mod_cast h8
  have b1 : (4 * (((p : ℝ) ^ c + k) * m) : ℝ) < p ^ b := by exact_mod_cast h6
  have q4 : (4 * m + 2 : ℝ) ≤ p ^ b := by exact_mod_cast h7
  have b6 : ((p : ℝ) ^ c * M + 1) * 4 < 1 * E := by exact_mod_cast h5
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  clear h1 h2 h3 h4 h5 h6 h7 h8
  generalize (p : ℝ) ^ b = q at *
  have b2 : ((p : ℝ) ^ c + k) * m / q < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) four_pos]; linarith
  have b3 : (m : ℝ) / (q - 1) < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) four_pos]; linarith
  have b7 := mul_le_mul b4 (show 1 / 2 ≤ 1 - 1 / (p : ℝ) by linarith) (by norm_num) (by linarith)
  rw [hN, ← mul_div_assoc, div_right_comm, div_right_comm (m : ℝ), ← add_div, ← add_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc]
  simp only [div_lt_div_iff_of_pos_right E0]
  exact ⟨by rwa [div_lt_div_iff₀ E0 four_pos], by linarith, by linarith, b8⟩

theorem lt_sq_of_sub_one_le_mul {q d m : ℕ} (h : q - 1 ≤ d * m) (h' : m ^ 2 + 2 ≤ q) : q < d ^ 2 := by
  by_contra! c
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have : r ^ 2 ≤ (d * m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : (d * m) ^ 2 ≤ (r + 1) * m ^ 2 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ c
  have : m ^ 2 + 1 ≤ r := by omega
  nlinarith

theorem co_re {m E q n : ℝ} (a : 2 * m < E) (b : 4 * m + 2 ≤ q) (c : n * m ≤ E) (d : 0 < m) : m / E * q / (q - 1) < 1 ∧ n * (m / E / q) ≤ 1 := by
  have E0 : 0 < E := by linarith
  constructor
  · rw [div_lt_one (by linarith), div_mul_eq_mul_div, div_lt_iff₀ E0]; nlinarith
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_one (by linarith), div_le_iff₀ E0]; nlinarith

theorem co_num {e m₀ j : ℕ} (n n₁ : ℕ) (h : m₀ * (p ^ (j - 1) * (p - 1)) = e) (e0 : e ≠ 0) (j0 : j ≠ 0) : ∃ i, (n + 3 : ℝ) ≤ p ^ (i + 1) / (p - 1) ∧ ∀ᶠ b in atTop, j + i < b ∧
    ∀ m E d : ℕ, m = p ^ i * m₀ → E = e * p ^ (b - j) → d * m.gcd (p ^ b - 1) = p ^ b - 1 → (m / E : ℝ) = p ^ (i + 1) / (p - 1) / p ^ b ∧ 2 * m < E ∧ ¬ p ^ b ∣ m ∧ p ^ b < d ^ 2 ∧
      (m / E : ℝ) * p ^ b / (p ^ b - 1) < 1 ∧ n₁ * (m / E / p ^ b : ℝ) ≤ 1 ∧ ∀ c M k, p ^ c * M ≤ e → ¬ p ∣ M → k ≤ n₁ → Bd p E b d c i k M (m / E) (1 / (e * p ^ (b - j))) := by
  have p1 := hp.out.one_lt
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast p1
  obtain ⟨i, hi⟩ : ∃ i, e ^ 2 + n + 3 < p ^ i := ⟨_, Nat.lt_pow_self p1⟩
  refine ⟨i, ?_, ?_⟩
  · have : (n + 3 : ℝ) ≤ p ^ i := by exact_mod_cast (by omega : n + 3 ≤ p ^ i)
    rw [le_div_iff₀ (by linarith), pow_succ]
    exact mul_le_mul this (by linarith) (by linarith) (by positivity)
  have m0 : m₀ ≠ 0 := by rintro rfl; simp at h; omega
  obtain ⟨X, hX⟩ : ∃ X, X = 4 * (e + 1) + 4 * ((e + n₁ + 1) * (p ^ i * m₀)) + (p ^ i * m₀) ^ 2 + 2 := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (j + i + X + 1)] with b hb
  refine ⟨by omega, fun m E d hm hE hd => ?_⟩
  rw [← hm] at hX
  have a1 : X < p ^ (b - j) := lt_of_le_of_lt (by omega) (Nat.lt_pow_self p1)
  have a2 : X < p ^ b := a1.trans_le (Nat.pow_le_pow_right p1.le (by omega))
  have a3 : X < E := a1.trans_le (hE ▸ Nat.le_mul_of_pos_left _ (by omega))
  have a4 : 0 < m := hm ▸ Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have a5 : m.gcd (p ^ b - 1) ≤ m₀ := Nat.le_of_dvd (by omega) ((Nat.Coprime.pow_right i (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun c => by
    have := Nat.dvd_sub (dvd_pow_self p (show b ≠ 0 by omega)) (c.trans (Nat.gcd_dvd_right _ _))
    rw [Nat.sub_sub_self (by omega), Nat.dvd_one] at this
    omega))).dvd_of_dvd_mul_left (hm ▸ Nat.gcd_dvd_left _ _))
  have a6 : p ^ b - 1 ≤ d * m₀ := hd ▸ Nat.mul_le_mul_left d a5
  have a7 : m₀ ≤ m := hm ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have a8 : p ^ i ≤ p ^ b := Nat.pow_le_pow_right p1.le (by omega)
  have e1 : (E : ℝ) = e * p ^ (b - j) := by rw [hE]; push_cast; rfl
  have e2 : (m / E : ℝ) = p ^ (i + 1) / (p - 1) / p ^ b := by
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [e1, ← h, hm, show (p : ℝ) ^ b = p ^ (j - 1) * p ^ (b - j) * p by rw [← pow_add, ← pow_succ]; congr 1; omega]
    push_cast [Nat.cast_sub p1.le]
    field_simp
    ring
  have a9 : ∀ s ≤ e + n₁ + 1, s * m ≤ (e + n₁ + 1) * m := fun s h => Nat.mul_le_mul_right _ h
  have b1 := a9 1 (by omega)
  have b2 := a9 n₁ (by omega)
  have dq := lt_sq_of_sub_one_le_mul (a6.trans (Nat.mul_le_mul_left d a7)) (by omega)
  obtain ⟨r1, r2⟩ := co_re (m := m) (E := E) (q := p ^ b) (n := n₁) (by exact_mod_cast (by omega : 2 * m < E)) (by exact_mod_cast (by omega : 4 * m + 2 ≤ p ^ b))
    (by exact_mod_cast (by omega : n₁ * m ≤ E)) (by exact_mod_cast a4)
  refine ⟨e2, by omega, fun c => by have := Nat.le_of_dvd a4 c; omega, dq, r1, r2, fun c M k hc pM hk => ?_⟩
  have c1 : p ^ c ≤ e := le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h : M = 0 => pM (h ▸ dvd_zero _))) hc
  have c2 := Nat.pow_le_pow_left c1 2
  have c3 := Nat.le_self_pow two_ne_zero e
  have c4 := a9 (p ^ c + k) (by omega)
  have c5 := Nat.mul_le_mul hc c1
  rw [← sq] at c5
  rw [← e1]
  refine co_bd ((Nat.pow_lt_pow_iff_right p1).1 (by omega)) (by omega) (lt_of_pow_lt_pow_left₀ 2 (by omega) (by omega)) pM (by omega) (by omega) (by omega) ?_
  calc _ = p ^ c * M * p ^ c * (p ^ b - 1) := by ring
    _ < p ^ i * (p ^ b - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ d * m := by rw [hm, mul_left_comm]; exact Nat.mul_le_mul_left _ a6

theorem co_m {ζ : Qb p} {j e : ℕ} (j0 : j ≠ 0) (h : IsPrimitiveRoot ζ (p ^ j)) {m : ℤ} (e0 : e ≠ 0) (a : HasValuationEq (ζ - 1) (m / e)) : ∃ m₀ : ℕ, m₀ * (p ^ (j - 1) * (p - 1)) = e ∧ HasValuationEq (ζ - 1) (m₀ / e) := by
  have := SenTheoryCharts.norm_primitiveRoot_sub_one_pow₂ (by omega) h
  rw [a, prime_rpow_neg_pow, ← Real.rpow_neg_one] at this
  have := le_antisymm (prime_rpow_neg_le_rpow_neg_iff.1 this.le) (prime_rpow_neg_le_rpow_neg_iff.1 this.ge)
  rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast e0), one_mul] at this
  have b : (e : ℤ) = (p ^ (j - 1) * (p - 1) : ℕ) * m := by exact_mod_cast this
  obtain ⟨m₀, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by by_contra! c; nlinarith [Nat.pos_of_ne_zero e0, Int.natCast_nonneg (p ^ (j - 1) * (p - 1))])
  exact ⟨m₀, by rw [mul_comm]; exact_mod_cast b.symm, by simpa using a⟩

def characterValueIs {K : IntermediateField ℚ_[p] (Qb p)} (h : Qb p ≃ₐ[K] Qb p) (A n : Qb p) : Prop := ∀ Y, Y ^ p - Y = A → ‖h Y - Y - n‖ < 1

theorem exists_artinSchreier_root₅ (A : Qb p) : ∃ U : Qb p, U ^ p - U = A := by
  obtain ⟨U, hU⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - (Polynomial.X + Polynomial.C A)) (by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rw [Polynomial.degree_X_add_C, Polynomial.degree_X_pow]; exact_mod_cast hp.out.one_lt), Polynomial.degree_X_pow]
    exact_mod_cast hp.out.ne_zero)
  exact ⟨U, by simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hU; linear_combination hU⟩

theorem co_sub {K : IntermediateField ℚ_[p] (Qb p)} (hK : ∀ a, PadicElementCondition a → a ∈ K) {h : Qb p ≃ₐ[K] Qb p} {e A A' n n' : Qb p} (e1 : ‖e‖ ≤ 1) (e2 : ‖(p : Qb p)‖ ≤ ‖e‖)
    (a : ‖e * A‖ ≤ 1 ∧ characterValueIs h A n) (a' : ‖e * A'‖ ≤ 1 ∧ characterValueIs h A' n') : ‖e * (A - A')‖ ≤ 1 ∧ characterValueIs h (A - A') (n - n') := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq e hp.out.pos
  have c1 : ‖c‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rwa [← norm_pow])
  have b : ‖c ^ p * (A - A')‖ ≤ 1 := by rw [mul_sub]; exact r2_sub a.1 a'.1
  refine ⟨b, fun Y hY => ?_⟩
  obtain ⟨U, hU⟩ := exists_artinSchreier_root₅ A
  obtain ⟨V, hV⟩ := exists_artinSchreier_root₅ A'
  have y := c2_le c1 (hY ▸ b)
  have u := c2_le c1 (hU ▸ a.1)
  have v := c2_le c1 (hV ▸ a'.1)
  have k : ‖Y + V - U‖ ≤ 1 := by
    have := r2_sub (c2_fr e2 y v) (c2_fr e2 (x := Y + V - U) (by rw [mul_sub, mul_add]; exact r2_sub (r2_add y v) u) u)
    rw [← one_mul (Y + V - U)]
    refine c2_le (c := 1) (by simp) (this.trans_eq' (congrArg _ ?_))
    rw [sub_add_cancel]; linear_combination hU - hY - hV
  exact (norm_sub_lt_of_lt_of_lt₂ (norm_add_lt_of_lt_of_lt (c2_res hK h k) (a.2 U hU)) (a'.2 V hV)).trans_eq' (congrArg _ (by rw [map_sub, map_add]; ring))

theorem not_dvd_of_characterValueIs {K : IntermediateField ℚ_[p] (Qb p)} {h : Qb p ≃ₐ[K] Qb p} {A Y : Qb p} {n : ℤ} (a : characterValueIs h A n) (hY : Y ^ p - Y = A) (e : ‖h Y - Y‖ = 1) : ¬ (p : ℤ) ∣ n := by
  rintro ⟨k, rfl⟩
  have := norm_add_lt_of_lt_of_lt (a Y hY) (b := ((p * k : ℤ) : Qb p)) (by push_cast; exact (r2_mul le_rfl (IsUltrametricDist.norm_intCast_le_one _ k)).trans_lt padicAlgCl_norm_prime_lt_one₂)
  rw [sub_add_cancel, e] at this
  exact this.false

variable {Y : ClosedProPSurfaceGroup p} {τ : Y.Q →* Multiplicative ℤ_[p]} {U : Subgroup Y.Q} {E : Y.Q → ℤ_[p]}

theorem mem_Ok_iff_pow_dvd_toAdd {k : ℕ} {d : Y.Q} : d ∈ CyclicTowerLevel τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton

theorem co_le {k b : ℕ} (h : k ≤ b) : CyclicTowerLevel τ b ≤ CyclicTowerLevel τ k := fun _ a => mem_Ok_iff_pow_dvd_toAdd.2 ((pow_dvd_pow _ h).trans (mem_Ok_iff_pow_dvd_toAdd.1 a))

theorem co_ker {k : ℕ} {d : Y.Q} (h : τ d = 1) : d ∈ CyclicTowerLevel τ k := mem_Ok_iff_pow_dvd_toAdd.2 (by simp [h])

theorem co_no (k : ℕ) : (CyclicTowerLevel τ k).Normal := Subgroup.Normal.comap inferInstance τ

theorem eventually_pow_dvd_nhds_zero (k : ℕ) : ∀ᶠ z in 𝓝 (0 : ℤ_[p]), (p : ℤ_[p]) ^ k ∣ z := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos (show (0 : ℝ) < p by exact_mod_cast hp.out.pos) (-k : ℤ))] with z hz
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow z k).1 (by simpa using hz))

theorem co_op (h : Continuous τ) (k : ℕ) : IsOpen (CyclicTowerLevel τ k : Set Y.Q) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) ((((continuous_toAdd.comp h).tendsto' 1 0 (by simp)).eventually (eventually_pow_dvd_nhds_zero k)).mono fun _ => mem_Ok_iff_pow_dvd_toAdd.2)

theorem co_a1 (h : SubgroupMapCondition U E) : E 1 = 0 := by simpa using h.2 1 U.one_mem 1 U.one_mem

theorem subgroupMapCondition_mono {V : Subgroup Y.Q} (l : V ≤ U) (h : SubgroupMapCondition U E) : SubgroupMapCondition V E := ⟨h.1.mono l, fun a x b y => h.2 a (l x) b (l y)⟩

theorem co_ev (o : IsOpen (U : Set Y.Q)) (h : SubgroupMapCondition U E) (k : ℕ) : ∀ᶠ d in 𝓝 1, (p : ℤ_[p]) ^ k ∣ E d :=
  (co_a1 h ▸ (h.1.continuousAt (o.mem_nhds U.one_mem)).tendsto).eventually (eventually_pow_dvd_nhds_zero k)

theorem co_P {R : Y.Q → Prop} (h : ∀ᶠ d in 𝓝 1, R d) : ∃ P : OpenNormalSubgroup Y.Q, ∀ d ∈ P, R d := by
  obtain ⟨s, a, b, c⟩ := mem_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
  exact ⟨N, fun d hd => a (hN hd)⟩

theorem subgroupMapCondition_iterate_conj_sub (n : U.Normal) (T₀ : Y.Q) (k : ℕ) (h : SubgroupMapCondition U E) : SubgroupMapCondition U ((fun F d => F (T₀⁻¹ * d * T₀) - F d)^[k] E) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(ih.1.comp (by fun_prop) fun d hd => n.conj_mem' d hd T₀).sub ih.1, fun a x b y => ?_⟩
    simp only [ih.2 a x b y, show T₀⁻¹ * (a * b) * T₀ = T₀⁻¹ * a * T₀ * (T₀⁻¹ * b * T₀) by group, ih.2 _ (n.conj_mem' a x T₀) _ (n.conj_mem' b y T₀)]
    ring

theorem exists_pow_prime_pow_mem_of_isOpen_normal (N : Subgroup Y.Q) [N.Normal] (o : IsOpen (N : Set Y.Q)) : ∃ A, ∀ q : Y.Q, q ^ p ^ A ∈ N := by
  obtain ⟨e, he⟩ := Y.pro ⟨N, o⟩
  exact ⟨e, fun d => he ▸ Subgroup.pow_index_mem N d⟩

theorem exists_not_pow_dvd_map_conj_sub (g9 : G9) {t : Y.Q →* Y.Q} (H : OpenSubgroup Y.Q) (ht : IsRetractionOfRank Y.g t) (c : Continuous τ) (n : τ ≠ 1) (l : t.range ≤ τ.ker) : ∃ V ∈ 𝓝 (1 : Y.Q), ∀ᶠ b in atTop, ∀ γ, τ γ = 1 → γ ∉ H →
    ∃ (E : _) (k : ℕ) (o : _), t o = 1 ∧ τ o = 1 ∧ SubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel τ b) E ∧ o ∈ H.toSubgroup.normalCore ∧ ¬ (p : ℤ_[p]) ^ k ∣ E (γ * o * γ⁻¹) - E o ∧ ∀ d ∈ V, (p : ℤ_[p]) ^ k ∣ E d := by
  have : Finite (Y.Q ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ H.isOpen
  have a : ∀ q : Y.Q ⧸ H.toSubgroup, ∃ (b : ℕ) (E : _) (k : ℕ) (o : _), SubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel τ b) E ∧ ∀ γ : Y.Q, (γ⁻¹ : Y.Q) = q → τ γ = 1 → γ ∉ H →
      t o = 1 ∧ τ o = 1 ∧ o ∈ H.toSubgroup.normalCore ∧ ¬ (p : ℤ_[p]) ^ k ∣ E (γ * o * γ⁻¹) - E o := fun q => by
    by_cases! h : ∃ γ : Y.Q, (γ⁻¹ : Y.Q) = q ∧ τ γ = 1 ∧ γ ∉ H
    swap
    · exact ⟨0, 0, 0, 1, ⟨continuousOn_const, by simp⟩, fun γ a b c => (c (h γ a b)).elim⟩
    obtain ⟨γ, rfl, a, b⟩ := h
    obtain ⟨k, E, o, e1, e2, e3, e4, e5⟩ := g9 p Y t τ H γ ht c n l a b
    refine ⟨k, E, (E (γ * o * γ⁻¹) - E o).valuation + 1, o, e1, fun γ' x y _ => ⟨e2, e3, e4, fun z => ?_⟩⟩
    have u : γ' * γ⁻¹ ∈ H.toSubgroup ⊓ CyclicTowerLevel τ k := ⟨by simpa using QuotientGroup.eq.1 x, co_ker (by simp [a, y])⟩
    have w : γ * o * γ⁻¹ ∈ H.toSubgroup ⊓ CyclicTowerLevel τ k := ⟨e4 γ, co_ker (by simp [e3])⟩
    have s := e1.2 _ u _ (inv_mem u)
    rw [mul_inv_cancel, co_a1 e1] at s
    rw [show γ' * o * γ'⁻¹ = γ' * γ⁻¹ * (γ * o * γ⁻¹) * (γ' * γ⁻¹)⁻¹ by group, e1.2 _ (mul_mem u w) _ (inv_mem u), e1.2 _ u _ w, add_right_comm, ← s, zero_add] at z
    have := (PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.2 e5) _).1 (Ideal.mem_span_singleton.2 z)
    omega
  choose b E k o a1 a2 using a
  refine ⟨_, eventually_all.2 fun q => co_ev (H.isOpen.inter (co_op c (b q))) (a1 q) (k q), (eventually_all.2 fun q => eventually_ge_atTop (b q)).mono fun b' hb γ x y => ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := a2 _ γ rfl x y
  exact ⟨_, _, _, f1, f2, subgroupMapCondition_mono (inf_le_inf_left _ (co_le (hb _))) (a1 _), f3, f4, fun d hd => hd _⟩

theorem co_k {t : Y.Q →* Y.Q} (ht : Continuous t) (c : Continuous τ) {T₀ : Y.Q} (a : t T₀ = 1) (b : τ T₀ = ofAdd 1) (P : OpenNormalSubgroup Y.Q) :
    ∃ k ≥ 2, ∀ d ∈ t.ker ⊓ CyclicTowerLevel τ k, ∃ d', t d' = 1 ∧ τ d' = 1 ∧ d⁻¹ * d' ∈ P := by
  obtain ⟨r, hr⟩ := exists_pow_prime_pow_mem_of_isOpen_normal P.toSubgroup P.isOpen
  have cl : IsClosed (τ '' ({d | t d = 1} ∩ P)) := (((isClosed_eq ht continuous_const).inter P.isClosed).isCompact.image c).isClosed
  have k : ∀ z : ℤ_[p], ofAdd (p ^ r * z) ∈ τ '' ({d | t d = 1} ∩ P) := fun z =>
    PadicInt.denseRange_natCast.induction_on z (cl.preimage (by fun_prop)) fun n => ⟨(T₀ ^ p ^ r) ^ n, ⟨by simp [a], pow_mem (hr _) n⟩, by
      rw [← pow_mul, map_pow, b, ← ofAdd_nsmul]; simp⟩
  refine ⟨r + 2, by omega, fun d hd => ?_⟩
  obtain ⟨z, hz⟩ := mem_Ok_iff_pow_dvd_toAdd.1 (co_le (show r ≤ r + 2 by omega) hd.2)
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ := k z
  exact ⟨d * u⁻¹, by rw [map_mul, map_inv, u1, hd.1]; simp, by rw [map_mul, map_inv, u3, ← hz]; simp, by simpa using inv_mem u2⟩

theorem co_ext {I J P : Subgroup Y.Q} [P.Normal] (h : ∀ d ∈ J, ∃ d' ∈ I, d⁻¹ * d' ∈ P) (ε : Y.Q → ZMod p) (e : ∀ d ∈ I, (d ∈ P → ε d = 0) ∧ ∀ d' ∈ I, ε (d * d') = ε d + ε d') :
    ∃ f : Y.Q ⧸ P → ZMod p, (∀ d ∈ I, f d = ε d) ∧ ∀ a ∈ J, (a ∈ P → f a = 0) ∧ ∀ b ∈ J, f (a * b : Y.Q) = f a + f b := by
  classical
  have k : ∀ q : Y.Q ⧸ P, ∃ c, ∀ d ∈ I, d = q → c = ε d := fun q => by
    by_cases! a : ∃ d ∈ I, d = q
    · obtain ⟨d, a, rfl⟩ := a
      refine ⟨ε d, fun d' a' b => ?_⟩
      have m := mul_mem (inv_mem a') a
      simpa [(e _ m).1 (QuotientGroup.eq.1 b)] using (e _ a').2 _ m
    · exact ⟨0, fun d x y => (a d x y).elim⟩
  choose f hf using k
  refine ⟨f, fun d x => hf _ d x rfl, fun a x => ⟨fun y => ?_, fun b y => ?_⟩⟩
  · rw [hf _ 1 I.one_mem (QuotientGroup.eq.2 (by simpa using y)), (e 1 I.one_mem).1 P.one_mem]
  · obtain ⟨a', a1, a2⟩ := h a x
    obtain ⟨b', b1, b2⟩ := h b y
    rw [QuotientGroup.mk_mul, QuotientGroup.eq.2 a2, QuotientGroup.eq.2 b2, hf _ _ a1 rfl, hf _ _ b1 rfl, hf _ _ (mul_mem a1 b1) (QuotientGroup.mk_mul _ _ _), (e _ a1).2 _ b1]
end ProPGrothendieck.CurveTowers.C
