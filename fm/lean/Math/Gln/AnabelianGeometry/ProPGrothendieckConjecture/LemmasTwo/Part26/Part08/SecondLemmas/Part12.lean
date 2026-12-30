import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {u a b : F}
theorem hasNoPoleOverDisc_sub (h : HasNoPoleOverDisc p u a) (h' : HasNoPoleOverDisc p u b) : HasNoPoleOverDisc p u (a - b) := fun V c pl c1 l => sub_mem (h V c pl c1 l) (h' V c pl c1 l)
theorem hasNoPoleOverDisc_mul (h : HasNoPoleOverDisc p u a) (h' : HasNoPoleOverDisc p u b) : HasNoPoleOverDisc p u (a * b) := fun V c pl c1 l => mul_mem (h V c pl c1 l) (h' V c pl c1 l)
theorem hasNoPoleOverDisc_algebraMap (c : Qb p) : HasNoPoleOverDisc p u (algebraMap _ F c) := fun _ _ pl _ _ => pl.2 _ (isAlgebraic_algebraMap c)
theorem aeval_mem_intermediateField₄ {L : IntermediateField (Qb p) F} (h : u ∈ L) (P : (Qb p)[X]) : aeval u P ∈ L := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => L.smul_mem (pow_mem h i)
theorem liesOverDiscRadiusGe_one_of_liesOverDiscBoundary {w : AbsoluteValue F ℝ} (g : LiesOverDiscBoundary p w u) : LiesOverDiscRadiusGe p w u 1 :=
  ⟨g.1, by simpa using (g.2 0).le, one_pos, fun c => by rw [g.2]; exact le_max_left _ _⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O' : OpenSubgroup X.P} {e : O'.toSubgroup →* Multiplicative ℤ_[p]}
include hζ
theorem kummer_root_pow_of_succ {k : ℕ} {z : X.T.KK} (h : F.Km X.T ζ e (k + 1) z) : F.Km X.T ζ e k (z ^ p) ∧ (p : X.T.KK) ^ k * X.D (z ^ p) / z ^ p = p ^ (k + 1) * X.D z / z := by
  refine ⟨⟨pow_ne_zero _ h.1, fun d => ?_⟩, ?_⟩
  · rw [map_pow, h.2 d, _root_.smul_pow, ← pow_mul, mul_comm _ p, pow_mul, (hζ k).2]
    refine congrArg (· • z ^ p) (F.pow_appr_eq_pow_of_toZModPow_eq (hζ k).1.pow_eq_one ?_).symm
    have := PadicInt.appr_spec (k + 1) (e d).toAdd
    have o : PadicInt.toZModPow k ((e d).toAdd - (((e d).toAdd.appr (k + 1) : ℕ) : ℤ_[p])) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ k)) this
    rwa [map_sub, map_natCast, sub_eq_zero] at o
  · have z0 := h.1
    have z1 := pow_ne_zero (p - 1) z0
    have e1 : z ^ p = z ^ (p - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hp.1.one_le]
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, e1]
    field_simp
    ring
theorem exists_kummer_root_logDeriv_eq_of_add (j : ℕ) {k : ℕ} {z : X.T.KK} (h : F.Km X.T ζ e (k + j) z) : ∃ z', F.Km X.T ζ e k z' ∧ (p : X.T.KK) ^ k * X.D z' / z' = p ^ (k + j) * X.D z / z := by
  induction j generalizing z with
  | zero => exact ⟨z, h, rfl⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := kummer_root_pow_of_succ X hζ (k := k + j) h
    obtain ⟨z', c, d⟩ := ih a
    exact ⟨z', c, d.trans b⟩
theorem kummer_root_div_mem_fixedField {k : ℕ} {z z' : X.T.KK} (h : F.Km X.T ζ e k z) (h' : F.Km X.T ζ e k z') : z' / z ∈ fx (Qb p) X.T.af O' ∧ z' / z ≠ 0 ∧
    (p : X.T.KK) ^ k * X.D z' / z' - p ^ k * X.D z / z = p ^ k * (X.D (z' / z) / (z' / z)) := by
  have z0 := h.1
  have z1 := h'.1
  refine ⟨(mem_fixedField_action_iff X _ _).2 fun d m => ?_, div_ne_zero z1 z0, ?_⟩
  · have a : X.T.af d z = _ := h.2 ⟨d, m⟩
    have b : X.T.af d z' = _ := h'.2 ⟨d, m⟩
    have c0 : algebraMap (Qb p) X.T.KK (ζ k ^ (e ⟨d, m⟩).toAdd.appr k) ≠ 0 := by
      simpa using pow_ne_zero _ ((hζ k).1.ne_zero (pow_ne_zero k hp.1.ne_zero))
    rw [map_div₀, a, b, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ c0]
  · rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
theorem kummer_root_pow_mem_fixedField {k : ℕ} {z : X.T.KK} (h : F.Km X.T ζ e k z) : z ^ p ^ k ∈ fx (Qb p) X.T.af O' := (mem_fixedField_action_iff X _ _).2 fun d m => by
  have a : X.T.af d z = _ := h.2 ⟨d, m⟩
  rw [map_pow, a, _root_.smul_pow, ← pow_mul, mul_comm, pow_mul, (hζ k).1.pow_eq_one, one_pow, one_smul]
end
def isApproxKummerForm {p : ℕ} [Fact p.Prime] (X : Fr p) (ζ : ℕ → Qb p) (β : Qb p) (δ : (Qb p)[X]) (C : ℝ) (n : ℕ) {O' : OpenSubgroup X.P} (e : O'.toSubgroup →* Multiplicative ℤ_[p]) (k : ℕ) (z φ : X.T.KK) : Prop :=
  F.Km X.T ζ e k z ∧ φ ∈ fx (Qb p) X.T.af O' ∧ HasNoPoleOverDisc p (β • X.x) (aeval (β • X.x) δ * φ) ∧ ∀ w r, LiesOverDiscRadiusGe p w (β • X.x) r → w (p ^ k * X.D z / z / X.D (β • X.x) - φ) * r ^ n ≤ C / p ^ k
section
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (O' : OpenSubgroup X.P)
  (h1 : H1) (h4 : H4) (sm : InertiaFieldSmooth) {O₁ : OpenSubgroup X.P} {v : X.T.KK} (hv : v ∈ fx (Qb p) X.T.af O₁) (tv : Transcendental (Qb p) v) {β : Qb p} (β0 : β ≠ 0) {μ : ℝ} {N : ℕ} (μ0 : 0 < μ)
  (hrg : ∀ a, HasNoPoleOverDisc p (β • X.x) a → HasNoPoleOverDisc p v a) (hiv : ∀ w r, LiesOverDiscRadiusGe p w v r → LiesOverDiscRadiusGe p w (β • X.x) (μ * r ^ N)) (δ : (Qb p)[X]) (C : ℝ) (n : ℕ)
theorem derivation_smul_coordinate (β : Qb p) : X.D (β • X.x) = algebraMap _ _ β := by rw [Derivation.map_smul, X.gd.2.2.1, Algebra.smul_def, mul_one]
theorem prime_pow_pos_real (k : ℕ) : 0 < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.2 hp.1.pos) k
include hζ h1 h4 sm hv tv β0 μ0 hrg hiv
theorem val_sub_le_of_isApproxKummerForm : ∃ q : ℕ, ∀ (e : O'.toSubgroup →* Multiplicative ℤ_[p]) k j z z' φ φ', isApproxKummerForm X ζ β δ C n e k z φ → isApproxKummerForm X ζ β δ C n e (k + j) z' φ' →
    ∀ w, NormalizedValueCondition p w → w v ≤ 1 → w (aeval (β • X.x) δ * (φ' - φ)) ≤ p ^ q / p ^ k := by
  have l1 : fx (Qb p) X.T.af O' ≤ fx (Qb p) X.T.af (O' ⊓ O₁ : OpenSubgroup X.P) := fixedField_action_antitone X inf_le_left
  have l2 : fx (Qb p) X.T.af O₁ ≤ fx (Qb p) X.T.af (O' ⊓ O₁ : OpenSubgroup X.P) := fixedField_action_antitone X inf_le_right
  obtain ⟨B, B0, hB⟩ := exists_uniform_val_derivation_le_mul X h4 sm hζ (O' ⊓ O₁) (l2 hv) tv
  have nβ : 0 < ‖β‖ := norm_pos_iff.2 β0
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = max (|C| / μ ^ n) (B / ‖β‖) := ⟨_, rfl⟩
  have M0 : 0 ≤ M₀ := hM₀ ▸ le_max_of_le_right (div_nonneg B0 nβ.le)
  obtain ⟨Mδ, hMδ⟩ : ∃ Mδ, Mδ = ‖δ.leadingCoeff‖ * (δ.roots.map fun z => max 1 ‖z‖).prod := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (Mδ * M₀) (Nat.one_lt_cast.2 hp.1.one_lt : (1 : ℝ) < p)
  refine ⟨q, fun e k j z z' φ φ' a a' w nw wv => ?_⟩
  have P := prime_pow_pos_real (p := p) k
  have Q := prime_pow_pos_real (p := p) q
  have rim : ∀ w, LiesOverDiscBoundary p w v → w (aeval (β • X.x) δ * (φ' - φ)) ≤ p ^ q / p ^ k := fun w g => by
    have iv := hiv w 1 (liesOverDiscRadiusGe_one_of_liesOverDiscBoundary g)
    rw [one_pow, mul_one] at iv
    have cm : ∀ i : ℕ, C / p ^ (k + i) / μ ^ n ≤ M₀ / p ^ k := fun i => by
      rw [div_right_comm]
      refine (div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right (le_abs_self C) (pow_pos μ0 n).le).trans (hM₀ ▸ le_max_left _ _)) (prime_pow_pos_real (k + i)).le).trans ?_
      exact div_le_div_of_nonneg_left M0 P (pow_le_pow_right₀ (Nat.one_le_cast.2 hp.1.one_le) (Nat.le_add_right k i))
    have e1 := ((le_div_iff₀ (pow_pos μ0 n)).2 (a.2.2.2 w μ iv)).trans (cm 0)
    have e2 := ((le_div_iff₀ (pow_pos μ0 n)).2 (a'.2.2.2 w μ iv)).trans (cm j)
    obtain ⟨z'', k'', eq⟩ := exists_kummer_root_logDeriv_eq_of_add X hζ j a'.1
    obtain ⟨fm, f0, fe⟩ := kummer_root_div_mem_fixedField X hζ a.1 k''
    rw [eq] at fe
    have e3 : w ((p : X.T.KK) ^ (k + j) * X.D z' / z' / X.D (β • X.x) - p ^ k * X.D z / z / X.D (β • X.x)) ≤ M₀ / p ^ k := by
      rw [← sub_div, fe, derivation_smul_coordinate, map_div₀, map_mul, map_pow, val_prime_eq_inv₂ g.1, g.1.2, map_div₀, inv_pow, mul_div_assoc, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right (le_trans ?_ (hM₀ ▸ le_max_right _ _)) P.le
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (w.pos f0)).2 (hB w g _ (l1 fm))) nβ.le
    have s : φ' - φ = (p ^ k * X.D z / z / X.D (β • X.x) - φ) - (p ^ (k + j) * X.D z' / z' / X.D (β • X.x) - φ') +
      (p ^ (k + j) * X.D z' / z' / X.D (β • X.x) - p ^ k * X.D z / z / X.D (β • X.x)) := by ring
    have e4 : w (φ' - φ) ≤ M₀ / p ^ k := by
      rw [s]
      exact (g.1.1 _ _).trans (max_le ((val_sub_le_max g.1 _ _).trans (max_le e1 e2)) e3)
    rw [map_mul]
    refine (mul_le_mul (val_aeval_le_leadingCoeff_mul_prod_max iv.1 iv.2.1 δ) e4 (w.nonneg _) (hMδ ▸ ?_)).trans ?_
    · exact (w.nonneg _).trans (hMδ ▸ val_aeval_le_leadingCoeff_mul_prod_max iv.1 iv.2.1 δ)
    · rw [← hMδ, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hq.le P.le
  have nc : ‖((p : Qb p) ^ q / p ^ k : Qb p)‖ = p ^ k / p ^ q := by
    rw [norm_div, norm_pow, norm_pow, norm_prime_eq_inv₆ X, inv_pow, inv_pow, inv_div_inv]
  have bd : ((p : Qb p) ^ q / p ^ k : Qb p) • (aeval (β • X.x) δ * (φ' - φ)) ∈ Bd v (fx (Qb p) X.T.af (O' ⊓ O₁ : OpenSubgroup X.P)) := by
    refine ⟨?_, ?_, fun w g => ?_⟩
    · refine IntermediateField.smul_mem _ (mul_mem ?_ (sub_mem (l1 a'.2.1) (l1 a.2.1)))
      exact aeval_mem_intermediateField₄ (IntermediateField.smul_mem _ (fixedField_action_antitone X le_top (reduction_condition_on_fixed_field X).1)) δ
    · rw [Algebra.smul_def, mul_sub]
      exact hrg _ (hasNoPoleOverDisc_mul (hasNoPoleOverDisc_algebraMap _) (hasNoPoleOverDisc_sub a'.2.2.1 a.2.2.1))
    · rw [Algebra.smul_def, map_mul, g.1.2, nc]
      calc _ ≤ (p : ℝ) ^ k / p ^ q * (p ^ q / p ^ k) := mul_le_mul_of_nonneg_left (rim w g) (div_pos P Q).le
        _ = 1 := by field_simp
  have := (fixedField_property_of_transcendental X h1 (O' ⊓ O₁) (l2 hv) tv).1 w nw wv _ bd
  rw [Algebra.smul_def, map_mul, nw.2, nc, div_mul_eq_mul_div, div_le_one Q] at this
  exact (le_div_iff₀' P).2 this
end
section
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (O' : OpenSubgroup X.P)
  (h1 : H1) (h4 : H4) (sm : InertiaFieldSmooth) {O₁ : OpenSubgroup X.P} {v : X.T.KK} (hv : v ∈ fx (Qb p) X.T.af O₁) (tv : Transcendental (Qb p) v) {β : Qb p} (β0 : β ≠ 0) {μ : ℝ} {N : ℕ} (μ0 : 0 < μ)
  (hrg : ∀ a, HasNoPoleOverDisc p (β • X.x) a → HasNoPoleOverDisc p v a) (hiv : ∀ w r, LiesOverDiscRadiusGe p w v r → LiesOverDiscRadiusGe p w (β • X.x) (μ * r ^ N)) {δ : (Qb p)[X]} (δ0 : δ ≠ 0) {C : ℝ} {n : ℕ}
  (hA : ∀ (m : ℕ) y, y ^ p ^ m ∈ fx (Qb p) X.T.af O' → ∃ φ ∈ fx (Qb p) X.T.af O', HasNoPoleOverDisc p (β • X.x) (aeval (β • X.x) δ * φ) ∧ ∀ w r, LiesOverDiscRadiusGe p w (β • X.x) r → w (p ^ m * X.D y / y / X.D (β • X.x) - φ) * r ^ n ≤ C / p ^ m)
include hζ hA in
theorem exists_isApproxKummerForm {e : O'.toSubgroup →* Multiplicative ℤ_[p]} {k : ℕ} {z : X.T.KK} (h : F.Km X.T ζ e k z) : ∃ φ, isApproxKummerForm X ζ β δ C n e k z φ :=
  let ⟨φ, a, b, c⟩ := hA k z (kummer_root_pow_mem_fixedField X hζ h); ⟨φ, h, a, b, c⟩
include hζ h1 h4 sm hv tv β0 μ0 hrg hiv δ0 hA
theorem val_logDeriv_sub_form_le_div_prime_pow {r : ℝ} (r0 : 0 < r) : ∃ K : ℝ, ∀ (e : O'.toSubgroup →* Multiplicative ℤ_[p]) k j z z' φ, isApproxKummerForm X ζ β δ C n e k z φ → F.Km X.T ζ e (k + j) z' →
    ∀ w, LiesOverDiscRadiusGe p w v r → w (p ^ (k + j) * X.D z' / z' - φ * X.D (β • X.x)) ≤ K / p ^ k := by
  obtain ⟨q, hq⟩ := val_sub_le_of_isApproxKummerForm X hζ O' h1 h4 sm hv tv β0 μ0 hrg hiv δ C n
  have nβ : 0 < ‖β‖ := norm_pos_iff.2 β0
  have ρ0 : 0 < μ * r ^ N := mul_pos μ0 (pow_pos r0 N)
  have ℓ0 : 0 < ‖δ.leadingCoeff‖ * (μ * r ^ N) ^ δ.roots.card := mul_pos (norm_pos_iff.2 (leadingCoeff_ne_zero.2 δ0)) (pow_pos ρ0 _)
  refine ⟨‖β‖ * max (|C| / (μ * r ^ N) ^ n) (p ^ q / (‖δ.leadingCoeff‖ * (μ * r ^ N) ^ δ.roots.card)), fun e k j z z' φ a k' w i => ?_⟩
  obtain ⟨φ', a'⟩ := exists_isApproxKummerForm X hζ O' hA k'
  have P := prime_pow_pos_real (p := p) k
  have iv := hiv w r i
  have c1 := hq e k j z z' φ φ' a a' w i.1 i.2.1
  rw [map_mul] at c1
  have c2 : w (φ' - φ) ≤ p ^ q / (‖δ.leadingCoeff‖ * (μ * r ^ N) ^ δ.roots.card) / p ^ k := by
    rw [div_right_comm, le_div_iff₀' ℓ0]
    exact (mul_le_mul_of_nonneg_right (leadingCoeff_mul_pow_le_val_aeval iv δ) (w.nonneg _)).trans c1
  have c3 : w (p ^ (k + j) * X.D z' / z' / X.D (β • X.x) - φ') ≤ |C| / (μ * r ^ N) ^ n / p ^ k := by
    refine ((le_div_iff₀ (pow_pos ρ0 n)).2 (a'.2.2.2 w _ iv)).trans ?_
    rw [div_right_comm]
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C) (pow_pos ρ0 n).le) (prime_pow_pos_real (k + j)).le).trans ?_
    exact div_le_div_of_nonneg_left (div_nonneg (abs_nonneg C) (pow_pos ρ0 n).le) P (pow_le_pow_right₀ (Nat.one_le_cast.2 hp.1.one_le) (Nat.le_add_right k j))
  have b0 : algebraMap (Qb p) X.T.KK β ≠ 0 := by simpa using β0
  have s : p ^ (k + j) * X.D z' / z' - φ * X.D (β • X.x) = algebraMap (Qb p) X.T.KK β * ((p ^ (k + j) * X.D z' / z' / X.D (β • X.x) - φ') + (φ' - φ)) := by
    rw [derivation_smul_coordinate]
    field_simp
    ring
  rw [s, map_mul, i.1.2, mul_div_assoc ‖β‖]
  refine mul_le_mul_of_nonneg_left ((i.1.1 _ _).trans ?_) nβ.le
  rw [← max_div_div_right P.le]
  exact max_le_max c3 c2
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
