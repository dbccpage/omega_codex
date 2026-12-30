import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial Topology
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition co_bd lt_sq_of_sub_one_le_mul co_re co_m eventually_pow_dvd_nhds_zero norm_pow_sub_le_inv_and_valuation_pow co_j co_M co_ap dvd_appr_one_of_dvd co_cl co_c2 characterValueIs ultrametric_norm_add_lt₇ ultrametric_norm_add_le₃ ultrametric_norm_sub_lt₄ norm_sub_le_of_norm_le_of_norm_le norm_pow_le_one_of_norm_le_one₃ norm_pow_sub_pow_le_norm_sub₇ norm_pow_sub_sub_pow_sub_pow_le exists_padicAlgCl_norm_sub_lt norm_mul_le_right_of_norm_le_one)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]

theorem iterateEquivariance_num {e m₀ j N : ℕ} (n n₁ C : ℕ) (h : N * m₀ * (p ^ (j - 1) * (p - 1)) = e) (e0 : e ≠ 0) (j0 : j ≠ 0) : ∃ i, (n + 3 : ℝ) ≤ p ^ (i + 1) / (p - 1) ∧ ∀ᶠ b in atTop, j + i + C < b ∧
    ∀ m E d o : ℕ, b ≤ o + C → m = p ^ i * m₀ → E = e * p ^ (b - j) → d * m.gcd (p ^ o - 1) = p ^ o - 1 → (m / E : ℝ) = p ^ (i + 1) / (p - 1) / p ^ b / N ∧ 2 * m < E ∧ ¬ p ^ o ∣ m ∧ p ^ o < d ^ 2 ∧
      (m / E : ℝ) * p ^ b / (p ^ o - 1) < 1 ∧ n₁ * (m / E / p ^ o : ℝ) ≤ 1 ∧ ∀ c M k, p ^ c * M ≤ e → ¬ p ∣ M → k ≤ n₁ → Bd p E o d c i k M (m / E) (1 / (e * p ^ (b - j))) := by
  have p1 := hp.out.one_lt
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast p1
  obtain ⟨i, hi⟩ : ∃ i, e ^ 2 + n + 3 < p ^ i := ⟨_, Nat.lt_pow_self p1⟩
  refine ⟨i, ?_, ?_⟩
  · have : (n + 3 : ℝ) ≤ p ^ i := by exact_mod_cast (by omega : n + 3 ≤ p ^ i)
    rw [le_div_iff₀ (by linarith), pow_succ]
    exact mul_le_mul this (by linarith) (by linarith) (by positivity)
  have m0 : m₀ ≠ 0 := by rintro rfl; simp at h; omega
  obtain ⟨X, hX⟩ : ∃ X, X = 4 * (e + 1) + 4 * ((e + n₁ + 1) * (p ^ i * m₀)) + (p ^ i * m₀) ^ 2 + 2 + p ^ i * m₀ * p ^ j := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (j + i + C + X + 1)] with b hb
  refine ⟨by omega, fun m E d o ho hm hE hd => ?_⟩
  rw [← hm] at hX
  have a1 : X < p ^ (b - j) := lt_of_le_of_lt (by omega) (Nat.lt_pow_self p1)
  have a2 : X < p ^ o := lt_of_le_of_lt (by omega) (Nat.lt_pow_self p1)
  have a3 : X < E := a1.trans_le (hE ▸ Nat.le_mul_of_pos_left _ (by omega))
  have a4 : 0 < m := hm ▸ Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have a5 : m.gcd (p ^ o - 1) ≤ m₀ := Nat.le_of_dvd (by omega) ((Nat.Coprime.pow_right i (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun c => by
    have := Nat.dvd_sub (dvd_pow_self p (show o ≠ 0 by omega)) (c.trans (Nat.gcd_dvd_right _ _))
    rw [Nat.sub_sub_self (by omega), Nat.dvd_one] at this
    omega))).dvd_of_dvd_mul_left (hm ▸ Nat.gcd_dvd_left _ _))
  have a6 : p ^ o - 1 ≤ d * m₀ := hd ▸ Nat.mul_le_mul_left d a5
  have a7 : m₀ ≤ m := hm ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have a8 : p ^ i ≤ p ^ o := Nat.pow_le_pow_right p1.le (by omega)
  have e1 : (E : ℝ) = e * p ^ (b - j) := by rw [hE]; push_cast; rfl
  have e2 : (m / E : ℝ) = p ^ (i + 1) / (p - 1) / p ^ b / N := by
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (N : ℝ) ≠ 0 := by rintro c; simp [Nat.cast_eq_zero.1 c] at h; omega
    rw [e1, ← h, hm, show (p : ℝ) ^ b = p ^ (j - 1) * p ^ (b - j) * p by rw [← pow_add, ← pow_succ]; congr 1; omega]
    push_cast [Nat.cast_sub p1.le]
    field_simp
    ring
  have a9 : ∀ s ≤ e + n₁ + 1, s * m ≤ (e + n₁ + 1) * m := fun s h => Nat.mul_le_mul_right _ h
  have b1 := a9 1 (by omega)
  have b2 := a9 n₁ (by omega)
  have dq := lt_sq_of_sub_one_le_mul (a6.trans (Nat.mul_le_mul_left d a7)) (by omega)
  have r1 : (m / E : ℝ) * p ^ b / (p ^ o - 1) < 1 := by
    have c1 : (m * p ^ j + 2 : ℝ) ≤ p ^ o := by exact_mod_cast (by omega : m * p ^ j + 2 ≤ p ^ o)
    have c2 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.pos_of_ne_zero e0
    have c3 : (0 : ℝ) ≤ m * p ^ j := by positivity
    rw [e1, show (p : ℝ) ^ b = p ^ j * p ^ (b - j) by rw [← pow_add]; congr 1; omega, div_lt_one (by linarith), div_mul_eq_mul_div, ← mul_assoc, mul_div_mul_right _ _ (by positivity), div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨-, r2⟩ := co_re (m := m) (E := E) (q := p ^ o) (n := n₁) (by exact_mod_cast (by omega : 2 * m < E)) (by exact_mod_cast (by omega : 4 * m + 2 ≤ p ^ o))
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
  calc _ = p ^ c * M * p ^ c * (p ^ o - 1) := by ring
    _ < p ^ i * (p ^ o - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ d * m := by rw [hm, mul_left_comm]; exact Nat.mul_le_mul_left _ a6

theorem exists_nat_mul_eq_of_pow_eq_primitiveRoot_sub_one {ζ ϱ : Qb p} {j e N : ℕ} (j0 : j ≠ 0) (h : IsPrimitiveRoot ζ (p ^ j)) {m : ℤ} (e0 : e ≠ 0) (r : ϱ ^ N = ζ - 1) (a : HasValuationEq ϱ (m / e)) :
    ∃ m₀ : ℕ, N * m₀ * (p ^ (j - 1) * (p - 1)) = e ∧ HasValuationEq ϱ (m₀ / e) := by
  have b : HasValuationEq (ζ - 1) ((N * m : ℤ) / e) := by rw [HasValuationEq, ← r, norm_pow, a, prime_rpow_neg_pow]; push_cast; rw [mul_div_assoc]
  obtain ⟨m₁, h1, h2⟩ := co_m j0 h e0 b
  have := h2.symm.trans b
  have := le_antisymm (prime_rpow_neg_le_rpow_neg_iff.1 this.le) (prime_rpow_neg_le_rpow_neg_iff.1 this.ge)
  rw [div_left_inj' (by exact_mod_cast e0)] at this
  have c : (N * m : ℤ) = m₁ := by exact_mod_cast this
  have m1 : 0 < m₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at h1; omega)
  obtain ⟨m₀, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by by_contra! d; nlinarith [Int.natCast_nonneg N])
  exact ⟨m₀, by rw [← h1]; congr 1; exact_mod_cast c, by simpa using a⟩

theorem Te_mul₂ {a b : Qb p} (ha : PadicElementCondition a) (hb : PadicElementCondition b) : PadicElementCondition (a * b) := by
  have k : ∀ (a : Qb p) n m, a ^ p ^ n = a → a ^ p ^ (n * m) = a := fun a n m h => by
    induction m with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]
  obtain ⟨n, n0, ha⟩ := ha
  obtain ⟨m, m0, hb⟩ := hb
  exact ⟨n * m, mul_ne_zero n0 m0, by rw [mul_pow, k a n m ha, mul_comm n, k b m n hb]⟩

theorem eq_of_pow_eq_one_of_norm_sub_lt_one {a b : Qb p} {n : ℕ} (h : ¬ p ∣ n) (ha : a ^ n = 1) (hb : b ^ n = 1) (l : ‖a - b‖ < 1) : a = b := by
  have b1 := r2_n1 (by rintro rfl; simp at h) hb
  have b0 : b ≠ 0 := fun e => by simp [e] at b1
  exact eq_of_div_eq_one (eq_one_of_pow_eq_one_of_norm_sub_one_lt₄ h (by rw [div_pow, ha, hb, div_one]) (by rwa [div_sub_one b0, norm_div, b1, div_one]))

theorem norm_sub_pow_div_add_coeff_one_lt_one {K : IntermediateField ℚ_[p] (Qb p)} {E b m d : ℕ} {ϖ β : Qb p} {Ψ : (Qb p)[X]} {R : Set (Qb p)} (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b m d β X Ψ R) {w w' : Qb p} (hw : w ∈ R) (hw' : w' ∈ R)
    (e : w' ≠ w) : ‖(w' - w) ^ (p ^ b - 1) / β + Ψ.coeff 1‖ < 1 := by
  have pb : ‖(p : Qb p)‖ < ‖β‖ := by rw [norm_prime_eq_rpow_neg_one₂, mo.2.2.2.2.2.2.2.1, prime_rpow_neg_lt_rpow_neg_iff]; linarith [(c2_num ba mo).2.1]
  have b0 : 0 < ‖β‖ := (norm_nonneg _).trans_lt pb
  have d0 := norm_pos_iff.2 (sub_ne_zero.2 e)
  rw [mo.2.2.2.2.2.2.2.2.2.2.2.2] at hw hw'
  obtain ⟨a, a'⟩ := hw
  obtain ⟨c, c'⟩ := hw'
  rw [← Ψ.X_mul_divX_add] at a c
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at a c
  have G : ∀ i, ‖Ψ.divX.coeff i‖ ≤ 1 := fun i => (mo.2.1 _).2.2.2
  have f1 := (r1_frob hp.out b c'.le a'.le).trans_lt (mul_lt_mul_of_pos_right pb d0)
  have f2 : ‖β * (w' * (Ψ.divX.eval w' - Ψ.divX.eval w))‖ < ‖β‖ * ‖w' - w‖ := by
    rw [norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left (r1_lip G c'.le a'.le) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left d0 c')) b0
  have f3 : ‖β * ((w' - w) * (Ψ.divX.eval w - Ψ.divX.eval 0))‖ < ‖β‖ * ‖w' - w‖ := by
    rw [norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right d0 ((r1_lip G a'.le (by simp)).trans_lt (by simpa using a'))) b0
  have := norm_add_lt_of_lt_of_lt (norm_add_lt_of_lt_of_lt f1 f2) f3
  rw [← coeff_zero_eq_eval_zero, coeff_divX, ← norm_neg, ← norm_mul, ← div_lt_one (by rw [norm_mul]; positivity), ← norm_div] at this
  refine lt_of_eq_of_lt (congrArg _ ?_) this
  rw [eq_div_iff (mul_ne_zero (norm_pos_iff.1 b0) (norm_pos_iff.1 d0)), ← pow_sub_one_mul (pow_ne_zero b hp.out.ne_zero) (w' - w), add_mul, ← mul_assoc, div_mul_cancel₀ _ (norm_pos_iff.1 b0)]
  linear_combination c - a

theorem norm_sub_lt_one_of_norm_pow_div_add_lt_one {a a' β c c' : Qb p} {q : ℕ} (h : ‖a ^ q / β + c‖ < 1) (h' : ‖a' ^ q / β + c'‖ < 1) (c1 : ‖c‖ ≤ 1) (l : ‖a - a'‖ < ‖a‖) : ‖c - c'‖ < 1 := by
  have a0 : 0 < ‖a‖ := (norm_nonneg _).trans_lt l
  have a1 := norm_pos_iff.1 a0
  have r : ‖1 - a' / a‖ < 1 := by rwa [one_sub_div a1, norm_div, div_lt_one a0]
  have r1 : ‖a' / a‖ ≤ 1 := by simpa using r2_sub (norm_one.le) r.le
  have := norm_sub_lt_of_lt_of_lt₂ (norm_sub_lt_of_lt_of_lt₂ h h') ((r2_mul le_rfl (show ‖a ^ q / β‖ ≤ 1 by simpa using r2_sub h.le c1)).trans_lt ((norm_pow_sub_pow_le_norm_sub₄ norm_one.le r1 q).trans_lt r))
  convert this using 2
  rw [div_pow]
  field_simp
  ring

theorem norm_pow_prime_pow_sub_lt_of_norm_sub_lt {a c : ℂ_[p]} {r : ℝ} {k : ℕ} (hc : ‖c‖ ≤ 1) (r1 : r ≤ 1) (h : ‖a - c‖ < r) (l : (p : ℝ)⁻¹ < r ^ p ^ k) : ‖a ^ p ^ k - c ^ p ^ k‖ < r ^ p ^ k := by
  have := ultrametric_norm_add_lt₇ ((norm_pow_sub_sub_pow_sub_pow_le (show ‖a‖ ≤ 1 by simpa using ultrametric_norm_add_le₃ (h.le.trans r1) hc) hc k).trans_lt (by simpa using l)) (y := (a - c) ^ p ^ k)
    (by rw [norm_pow]; exact pow_lt_pow_left₀ h (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero))
  convert this using 2
  ring

theorem norm_pow_sub_one_sub_pow_pow_lt {a : ℂ_[p]} {w : Qb p} {r : ℝ} {k j : ℕ} (h : ∀ ρ : Qb p, ‖(ρ : ℂ_[p]) ^ p ^ k - (a - 1)‖ ≤ (p : ℝ)⁻¹ → ‖ρ - w‖ < r) (w1 : ‖w‖ ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (l : (p : ℝ)⁻¹ < (r ^ p ^ k) ^ p ^ j) : ‖a ^ p ^ j - 1 - ((w : ℂ_[p]) ^ p ^ k) ^ p ^ j‖ < (r ^ p ^ k) ^ p ^ j := by
  obtain ⟨c, hc⟩ := exists_padicAlgCl_norm_sub_lt (a - 1) (ε := (p : ℝ)⁻¹) (by have := hp.out.pos; positivity)
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.out.pos k)
  have e : ((ρ ^ p ^ k : Qb p) : ℂ_[p]) = (ρ : ℂ_[p]) ^ p ^ k := map_pow (algebraMap (Qb p) ℂ_[p]) _ _
  have r2 : r ^ p ^ k ≤ 1 := pow_le_one₀ r0 r1
  have l' := l.trans_le (pow_le_of_le_one (by positivity) r2 (pow_ne_zero _ hp.out.ne_zero))
  rw [e] at hc
  have w2 : ‖(w : ℂ_[p])‖ ≤ 1 := by rwa [PadicComplex.norm_extends]
  have b := ultrametric_norm_add_lt₇ (hc.trans l') (norm_pow_prime_pow_sub_lt_of_norm_sub_lt (a := ρ) w2 r1 (by rw [← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends]; exact h ρ (by rw [norm_sub_rev]; exact hc.le)) l')
  rw [sub_add_sub_cancel] at b
  have a1 : ‖a‖ ≤ 1 := by simpa using ultrametric_norm_add_le₃ (ultrametric_norm_add_le₃ (b.le.trans r2) (norm_pow_le_one_of_norm_le_one₃ w2 (p ^ k))) (y := 1) norm_one.le
  convert ultrametric_norm_add_lt₇ ((norm_pow_sub_sub_pow_sub_pow_le a1 (y := 1) norm_one.le j).trans_lt (by simpa using l)) (norm_pow_prime_pow_sub_lt_of_norm_sub_lt (norm_pow_le_one_of_norm_le_one₃ w2 _) r2 b l) using 2
  ring

theorem eq_of_norm_pow_smul_sub_pow_smul_lt {g : padicAbsGaloisGroup p} {c ω : ℂ_[p]} {n t t' : ℕ} (n0 : ¬ p ∣ n) (h : IsPrimitiveRoot ω n) (hg : ∀ a : Qb p, ‖a‖ ≤ 1 → ‖g a - a‖ < 1) (l : ‖g • c / c - ω‖ < 1)
    (a : t < n) (a' : t' < n) (e : ‖g ^ t • c - g ^ t' • c‖ < ‖c‖) : t = t' := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨o, ho⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
  have inj := (algebraMap (Qb p) ℂ_[p]).injective
  obtain ⟨i, -, rfl⟩ := (ho.map_of_injective inj).eq_pow_of_pow_eq_one h.1
  rw [← map_pow] at h l
  generalize o ^ i = o at h l
  replace h := h.of_map_of_injective inj
  have nm : ∀ a : Qb p, ‖algebraMap _ ℂ_[p] a‖ = ‖a‖ := PadicComplex.norm_extends p
  have o1 : ∀ t, ‖o ^ t‖ = 1 := fun t => by rw [norm_pow, r2_n1 (by omega) h.1, one_pow]
  have c0 : 0 < ‖c‖ := (norm_nonneg _).trans_lt e
  have c1 := norm_pos_iff.1 c0
  have k : ∀ t, ‖g ^ t • c - algebraMap _ ℂ_[p] (o ^ t) * c‖ < ‖c‖ := fun t => by
    induction t with
    | zero => rwa [pow_zero, show (1 : padicAbsGaloisGroup p) • c = c from one_smul _ _, pow_zero, map_one, one_mul, sub_self, norm_zero]
    | succ t ih =>
      rw [← galoisExtendCompletion_norm g, map_sub, map_mul, show galoisExtendCompletion g (algebraMap _ ℂ_[p] (o ^ t)) = algebraMap _ ℂ_[p] (g (o ^ t)) from galoisExtendCompletion_coe _ _] at ih
      have f : ‖algebraMap _ ℂ_[p] (g (o ^ t) - o ^ t) * galoisExtendCompletion g c‖ < ‖c‖ := by
        rw [norm_mul, nm, galoisExtendCompletion_norm]; exact mul_lt_of_lt_one_left c0 (hg _ (o1 t).le)
      have f' : ‖algebraMap _ ℂ_[p] (o ^ t) * ((g • c / c - algebraMap _ ℂ_[p] o) * c)‖ < ‖c‖ := by
        rw [norm_mul, norm_mul, nm, o1, one_mul]; exact mul_lt_of_lt_one_left c0 l
      convert ultrametric_norm_add_lt₇ (ultrametric_norm_add_lt₇ ih f) f' using 2
      rw [pow_succ' g, show (g * g ^ t) • c = g • g ^ t • c from mul_smul _ _ _, pow_succ, map_mul, map_sub, sub_mul (_ / _), div_mul_cancel₀ _ c1]
      simp only [padicAbsGalois_smul_def]
      ring
  have := ultrametric_norm_add_lt₇ (ultrametric_norm_sub_lt₄ e (k t)) (k t')
  refine h.pow_inj a a' (eq_of_pow_eq_one_of_norm_sub_lt_one n0 (by rw [pow_right_comm, h.1, one_pow]) (by rw [pow_right_comm, h.1, one_pow]) (lt_of_mul_lt_mul_right ?_ c0.le))
  rw [← nm, ← norm_mul, one_mul, map_sub]
  exact this.trans_eq' (congrArg _ (by ring))

variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {W : ValuationSubring T.KK} {U : Subgroup Y.Q} {E : Y.Q → ℤ_[p]}

theorem mem_Ok_iff_pow_dvd {k : ℕ} {d : Y.Q} : d ∈ OrdinaryCyclicTowerLevel τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton

theorem levelSubgroup_le_of_le₃ {k b : ℕ} (h : k ≤ b) : OrdinaryCyclicTowerLevel τ b ≤ OrdinaryCyclicTowerLevel τ k := fun _ a => mem_Ok_iff_pow_dvd.2 ((pow_dvd_pow _ h).trans (mem_Ok_iff_pow_dvd.1 a))

theorem mem_levelSubgroup_of_map_eq_one {k : ℕ} {d : Y.Q} (h : τ d = 1) : d ∈ OrdinaryCyclicTowerLevel τ k := mem_Ok_iff_pow_dvd.2 (by simp [h])

theorem isOpen_levelSubgroup_of_continuous (h : Continuous τ) (k : ℕ) : IsOpen (OrdinaryCyclicTowerLevel τ k : Set Y.Q) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) ((((continuous_toAdd.comp h).tendsto' 1 0 (by simp)).eventually (eventually_pow_dvd_nhds_zero k)).mono fun _ => mem_Ok_iff_pow_dvd.2)

theorem map_one_eq_zero_of_ordinarySubgroupMapCondition (h : OrdinarySubgroupMapCondition U E) : E 1 = 0 := by simpa using h.2 1 U.one_mem 1 U.one_mem

theorem Ad_anti {V : Subgroup Y.Q} (l : V ≤ U) (h : OrdinarySubgroupMapCondition U E) : OrdinarySubgroupMapCondition V E := ⟨h.1.mono l, fun a x b y => h.2 a (l x) b (l y)⟩

theorem eventually_pow_dvd_of_ordinarySubgroupMapCondition (o : IsOpen (U : Set Y.Q)) (h : OrdinarySubgroupMapCondition U E) (k : ℕ) : ∀ᶠ d in 𝓝 1, (p : ℤ_[p]) ^ k ∣ E d :=
  (map_one_eq_zero_of_ordinarySubgroupMapCondition h ▸ (h.1.continuousAt (o.mem_nhds U.one_mem)).tendsto).eventually (eventually_pow_dvd_nhds_zero k)

theorem exists_openNormalSubgroup_of_eventually_nhds_one₃ {R : Y.Q → Prop} (h : ∀ᶠ d in 𝓝 1, R d) : ∃ P : OpenNormalSubgroup Y.Q, ∀ d ∈ P, R d := by
  obtain ⟨s, a, b, c⟩ := mem_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
  exact ⟨N, fun d hd => a (hN hd)⟩

theorem exists_pow_pow_mem_of_isOpen_normal (N : Subgroup Y.Q) [N.Normal] (o : IsOpen (N : Set Y.Q)) : ∃ A, ∀ q : Y.Q, q ^ p ^ A ∈ N := by
  obtain ⟨e, he⟩ := Y.pro ⟨N, o⟩
  exact ⟨e, fun d => he ▸ Subgroup.pow_index_mem N d⟩

theorem ordinary_exists_not_pow_dvd_map_conj_sub (g9 : ClassesDetectConjugation T v τ) (H : OpenSubgroup Y.Q) (c : Continuous τ) : ∃ V ∈ 𝓝 (1 : Y.Q), ∀ᶠ b in atTop, ∀ γ, τ γ = 1 → γ ∉ H →
    ∃ (E : _) (k : ℕ) (o : _), o ∈ DistinguishedElements T v ∧ τ o = 1 ∧ OrdinarySubgroupMapCondition (H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b) E ∧ o ∈ H.toSubgroup.normalCore ∧ ¬ (p : ℤ_[p]) ^ k ∣ E (γ * o * γ⁻¹) - E o ∧ ∀ d ∈ V, (p : ℤ_[p]) ^ k ∣ E d := by
  have : Finite (Y.Q ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ H.isOpen
  have a : ∀ q : Y.Q ⧸ H.toSubgroup, ∃ (b : ℕ) (E : _) (k : ℕ) (o : _), OrdinarySubgroupMapCondition (H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b) E ∧ ∀ γ : Y.Q, (γ⁻¹ : Y.Q) = q → τ γ = 1 → γ ∉ H →
      o ∈ DistinguishedElements T v ∧ τ o = 1 ∧ o ∈ H.toSubgroup.normalCore ∧ ¬ (p : ℤ_[p]) ^ k ∣ E (γ * o * γ⁻¹) - E o := fun q => by
    by_cases! h : ∃ γ : Y.Q, (γ⁻¹ : Y.Q) = q ∧ τ γ = 1 ∧ γ ∉ H
    swap
    · exact ⟨0, 0, 0, 1, ⟨continuousOn_const, by simp⟩, fun γ a b c => (c (h γ a b)).elim⟩
    obtain ⟨γ, rfl, a, b⟩ := h
    obtain ⟨k, E, o, e2, e1, e3, e4, e5⟩ := g9 H γ a b
    refine ⟨k, E, (E (γ * o * γ⁻¹) - E o).valuation + 1, o, e1, fun γ' x y _ => ⟨e2, e3, e4, fun z => ?_⟩⟩
    have u : γ' * γ⁻¹ ∈ H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ k := ⟨by simpa using QuotientGroup.eq.1 x, mem_levelSubgroup_of_map_eq_one (by simp [a, y])⟩
    have w : γ * o * γ⁻¹ ∈ H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ k := ⟨e4 γ, mem_levelSubgroup_of_map_eq_one (by simp [e3])⟩
    have s := e1.2 _ u _ (inv_mem u)
    rw [mul_inv_cancel, map_one_eq_zero_of_ordinarySubgroupMapCondition e1] at s
    rw [show γ' * o * γ'⁻¹ = γ' * γ⁻¹ * (γ * o * γ⁻¹) * (γ' * γ⁻¹)⁻¹ by group, e1.2 _ (mul_mem u w) _ (inv_mem u), e1.2 _ u _ w, add_right_comm, ← s, zero_add] at z
    have := (PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.2 e5) _).1 (Ideal.mem_span_singleton.2 z)
    omega
  choose b E k o a1 a2 using a
  refine ⟨_, eventually_all.2 fun q => eventually_pow_dvd_of_ordinarySubgroupMapCondition (H.isOpen.inter (isOpen_levelSubgroup_of_continuous c (b q))) (a1 q) (k q), (eventually_all.2 fun q => eventually_ge_atTop (b q)).mono fun b' hb γ x y => ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := a2 _ γ rfl x y
  exact ⟨_, _, _, f1, f2, Ad_anti (inf_le_inf_left _ (levelSubgroup_le_of_le₃ (hb _))) (a1 _), f3, f4, fun d hd => hd _⟩

theorem exists_level_near_ker_inf_ker {t : Y.Q →* Y.Q} (ht : Continuous t) (c : Continuous τ) {T₀ : Y.Q} (a : t T₀ = 1) (b : τ T₀ = ofAdd 1) (P : OpenNormalSubgroup Y.Q) :
    ∃ k ≥ 2, ∀ d ∈ t.ker ⊓ OrdinaryCyclicTowerLevel τ k, ∃ d', t d' = 1 ∧ τ d' = 1 ∧ d⁻¹ * d' ∈ P := by
  obtain ⟨r, hr⟩ := exists_pow_pow_mem_of_isOpen_normal P.toSubgroup P.isOpen
  have cl : IsClosed (τ '' ({d | t d = 1} ∩ P)) := (((isClosed_eq ht continuous_const).inter P.isClosed).isCompact.image c).isClosed
  have k : ∀ z : ℤ_[p], ofAdd (p ^ r * z) ∈ τ '' ({d | t d = 1} ∩ P) := fun z =>
    PadicInt.denseRange_natCast.induction_on z (cl.preimage (by fun_prop)) fun n => ⟨(T₀ ^ p ^ r) ^ n, ⟨by simp [a], pow_mem (hr _) n⟩, by
      rw [← pow_mul, map_pow, b, ← ofAdd_nsmul]; simp⟩
  refine ⟨r + 2, by omega, fun d hd => ?_⟩
  obtain ⟨z, hz⟩ := mem_Ok_iff_pow_dvd.1 (levelSubgroup_le_of_le₃ (show r ≤ r + 2 by omega) hd.2)
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ := k z
  exact ⟨d * u⁻¹, by rw [map_mul, map_inv, u1, hd.1]; simp, by rw [map_mul, map_inv, u3, ← hz]; simp, by simpa using inv_mem u2⟩

theorem exists_additive_extension_on_quotient {I J P : Subgroup Y.Q} [P.Normal] (h : ∀ d ∈ J, ∃ d' ∈ I, d⁻¹ * d' ∈ P) (ε : Y.Q → ZMod p) (e : ∀ d ∈ I, (d ∈ P → ε d = 0) ∧ ∀ d' ∈ I, ε (d * d') = ε d + ε d') :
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

theorem act_eq_self_of_isOrdinaryLevelParameter {j b : ℕ} {u : T.KK} (hζ : ζ j ^ p ^ j = 1) (h : IsOrdinaryLevelParameter T x ζ τ W j u) (l : j ≤ b) {d : Y.Q} (hd : d ∈ OrdinaryLevelSet T v τ b) : T.af d u = u := by
  have := h.2.1.2 ⟨d, trivial⟩
  rwa [pow_appr_eq_pow_of_toZModPow_eq (a := 0) hζ (by rw [Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact levelSubgroup_le_of_le₃ l hd.2), pow_zero, one_smul] at this

theorem iterateEquivariance_nr {n : ℕ} {u : T.KK} {η : ℝ} {z z' : T.KK → ℂ_[p]} {w : Qb p} (h : OrdinaryPointValueCondition T v x W n u η z w) (h' : IsOrdinaryPointOver T v x W z') (e : z' u = z u) : OrdinaryPointValueCondition T v x W n u η z' w :=
  ⟨h', fun ρ a => h.2 ρ (by unfold IsOrdinaryCoordinateRoot at a ⊢; rwa [← e])⟩

theorem pointValueCondition_of_movesPointTo {n : ℕ} {u : T.KK} {η : ℝ} {z z' : T.KK → ℂ_[p]} {w w' : Qb p} {σ : RingAut T.KK} (h : OrdinaryPointValueCondition T v x W n u η z w) (h' : IsOrdinaryPointOver T v x W z') (m : MovesPointTo T x W σ z z') (hu : u ∈ OrdinaryDiscRegularFunctions T x W) (e : σ u = u)
    (e' : σ (algebraMap _ _ w) = algebraMap _ _ w') : OrdinaryPointValueCondition T v x W n u η z' w' := by
  obtain ⟨g, g1, g2⟩ := m
  obtain rfl : g w = w' := (algebraMap (Qb p) T.KK).injective ((g1 w).symm.trans e')
  refine ⟨h', fun ρ a => ?_⟩
  obtain ⟨ρ, rfl⟩ := g.surjective ρ
  have := g2 u hu
  rw [IsOrdinaryCoordinateRoot, ← e, this, ← galoisExtendCompletion_coe, padicAbsGalois_smul_def, ← map_pow, ← map_one (galoisExtendCompletion g), ← map_sub, ← map_sub, galoisExtendCompletion_norm] at a
  rw [ValuationAtLeast₂, ← map_sub, isom_bar]
  exact h.2 ρ a

theorem exists_pow_fixes_Pc_smul_eq {N : Subfield T.KK} {Φ : RingAut T.KK} {g : padicAbsGaloisGroup p} (h : Φ ∈ OrdinaryTowerAutomorphisms T v N) (kd : KeepsOrdinaryDiscAndPoints T v x W Φ) (hg : ∀ c, Φ (algebraMap _ _ c) = algebraMap _ _ (g c)) {Q : (T.KK → ℂ_[p]) → Prop}
    (q : ∀ z z', IsOrdinaryPointOver T v x W z → IsOrdinaryPointOver T v x W z' → MovesPointTo T x W Φ z z' → Q z → Q z') {z : T.KK → ℂ_[p]} (a : IsOrdinaryPointOver T v x W z) (b : Q z) (t : ℕ) : Φ ^ t ∈ OrdinaryTowerAutomorphisms T v N ∧ (Φ ^ t : RingAut T.KK) '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W ∧
      (∀ c, (Φ ^ t) (algebraMap _ _ c) = algebraMap _ _ ((g ^ t) c)) ∧ ∃ z', IsOrdinaryPointOver T v x W z' ∧ Q z' ∧ ∀ c ∈ OrdinaryDiscRegularFunctions T x W, z' ((Φ ^ t) c) = g ^ t • z c := by
  induction t with
  | zero => exact ⟨⟨fun _ _ => rfl, fun _ => by simp, fun _ => rfl⟩, Set.image_id _, fun _ => rfl, z, a, b, fun c _ => (one_smul _ _).symm⟩
  | succ t ih =>
    obtain ⟨⟨i1, i2, i3⟩, i4, i5, y, y1, y2, y3⟩ := ih
    obtain ⟨y', y4, g', y5, y6⟩ := kd.2 y y1
    obtain rfl : g = g' := AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((hg c).symm.trans (y5 c))
    have e : ∀ c, (Φ ^ (t + 1)) c = Φ ((Φ ^ t) c) := fun c => by rw [pow_succ']; rfl
    refine ⟨⟨fun c o => by rw [e, i1 c o, h.1 c o], fun c => (h.2.1 c).pow_left _, fun c => by rw [e, h.2.2, i3]⟩, ?_, fun c => by rw [e, i5, hg, pow_succ']; rfl,
      y', y4, q y y' y1 y4 ⟨g, y5, y6⟩ y2, fun c o => by rw [e, y6 _ (i4 ▸ ⟨c, o, rfl⟩), y3 c o, pow_succ']; exact (mul_smul _ _ _).symm⟩
    simp only [e]
    rw [← Set.image_image Φ, i4, kd.1]
end ProPGrothendieck.CurveTowers.A.P
