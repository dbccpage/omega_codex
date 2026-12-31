import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part09
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open IntermediateField PowerSeries Finset IsUltrametricDist ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem normalForms_deriv_lt {S : Type} [CommRing S] [Nontrivial S] {p : ℕ} (pp : p.Prime) (N : AbsoluteValue S ℝ) (na : IsNonarchimedean N) (n1 : ∀ a, N a ≤ 1) (d : Derivation ℤ S S) (hd : ∀ a, N (d a) ≤ N a)
    {l R : ℝ} (l0 : 0 ≤ l) (hl : N p = l ^ (p - 1)) (lR : l ^ p < R) {h α β γ Z : S} (a1 : N α = 1) (b1 : N β = 1) (z1 : N (1 + Z) = 1) (g : N γ ≤ R) (z : N Z ≤ R)
    (e : h ^ p * (β * (1 + Z)) = α ^ p * (β + γ)) : (N Z < R → N (β * d γ - γ * d β) < R) ∧ (N γ < R → R ≤ 1 → N (d Z) < R) := by
  have sb : ∀ a b, N (a - b) ≤ max (N a) (N b) := fun a b => by simpa [sub_eq_add_neg] using na a (-b)
  have ml : ∀ a b, N (a * b) ≤ N b := fun a b => by rw [N.map_mul]; exact mul_le_of_le_one_left (N.nonneg _) (n1 a)
  have wr : ∀ a b, N (a * d b - b * d a) ≤ N b := fun a b => (sb _ _).trans (max_le ((ml _ _).trans (hd b)) (mul_comm b _ ▸ ml _ _))
  obtain ⟨k, rfl⟩ : ∃ k, h = α + k := ⟨h - α, by ring⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq pp α k
  have e1 : N (k ^ p + α * r * (p * k)) ≤ R := by
    have : (k ^ p + α * r * (p * k)) * (β * (1 + Z)) = α ^ p * (γ - β * Z) := by rw [hr] at e; linear_combination e
    have := congrArg N this
    rw [N.map_mul, N.map_mul β, b1, z1, mul_one, mul_one] at this
    exact this.trans_le ((ml _ _).trans ((sb _ _).trans (max_le g ((ml _ _).trans z))))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pp.ne_zero
  have e2 : N ((m + 1 : ℕ) * k) < R := by
    have e3 := (sb _ (α * r * ((m + 1 : ℕ) * k))).trans (max_le_max e1 (ml _ _))
    rw [add_sub_cancel_right, map_pow] at e3
    rw [N.map_mul, hl, Nat.add_sub_cancel] at e3 ⊢
    rcases le_or_gt (N k) l with o | o
    · exact (mul_le_mul_of_nonneg_left o (pow_nonneg l0 m)).trans_lt (by rwa [← pow_succ])
    · have : l ^ m * N k < N k ^ (m + 1) := by
        rw [pow_succ]; exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ o l0 (by have := pp.two_le; omega)) (l0.trans_lt o)
      exact this.trans_le ((le_max_iff.1 e3).resolve_right this.not_ge)
  have e' := congrArg d e
  simp only [d.leibniz, d.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, d.map_one_eq_zero] at e'
  have e4 : α ^ (m + 2) * ((β * d γ - γ * d β) * (1 + Z) - β * (β + γ) * d Z) = (β * (1 + Z)) ^ 2 * (α + k) ^ m * ((m + 1 : ℕ) * (α * d k - k * d α)) := by
    linear_combination (-α * (β * (1 + Z))) * e' + (α * (β * d Z + (1 + Z) * d β) + (m + 1 : ℕ) * (β * (1 + Z)) * d α) * e
  have e5 : N ((β * d γ - γ * d β) * (1 + Z) - β * (β + γ) * d Z) < R := by
    have := congrArg N e4
    rw [N.map_mul, map_pow, a1, one_pow, one_mul] at this
    refine (this.trans_le ((ml _ _).trans ?_)).trans_lt e2
    rw [N.map_mul, N.map_mul]
    exact mul_le_mul_of_nonneg_left (wr _ _) (N.nonneg _)
  refine ⟨fun o => ?_, fun o R1 => ?_⟩
  · simpa [z1] using (na _ (β * (β + γ) * d Z)).trans_lt (max_lt e5 (((ml _ _).trans (hd Z)).trans_lt o))
  · have : N (β + γ) = 1 := (n1 _).eq_of_not_lt fun u => by simpa [b1] using (sb _ γ).trans_lt (max_lt u (o.trans_le R1))
    simpa [b1, this] using (sb ((β * d γ - γ * d β) * (1 + Z)) _).trans_lt (max_lt ((((congrArg N (mul_comm _ _)).trans_le (ml (1 + Z) _)).trans (wr _ _)).trans_lt o) e5)
theorem norm_sub_le_max_of_isUltrametricDist {K : Type} [NormedField K] [IsUltrametricDist K] (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by simpa [sub_eq_add_neg] using norm_add_le_max a (-b)
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_coeff_mul_le_mul₄ {F G : (Qb p)⟦X⟧} {a b : ℝ} (h : ∀ n, ‖coeff n F‖ ≤ a) (k : ∀ n, ‖coeff n G‖ ≤ b) (n : ℕ) : ‖coeff n (F * G)‖ ≤ a * b := by
  have := (norm_nonneg _).trans (h 0)
  rw [coeff_mul]
  exact norm_sum_le_of_forall_le_of_nonneg (mul_nonneg this ((norm_nonneg _).trans (k 0))) fun _ _ => (norm_mul_le _ _).trans (mul_le_mul (h _) (k _) (norm_nonneg _) this)
variable (p) in
def integralSeriesOverFiniteExtensions : Subring (Qb p)⟦X⟧ where
  carrier := {F | (∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ ∀ n, coeff n F ∈ K) ∧ ∀ n, ‖coeff n F‖ ≤ 1}
  mul_mem' := fun ⟨⟨K, _, a⟩, b⟩ ⟨⟨L, _, c⟩, d⟩ => ⟨⟨K ⊔ L, inferInstance, fun n => by
    rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (le_sup_left (a := K) (a _)) (le_sup_right (b := L) (c _))⟩, fun n => (norm_coeff_mul_le_mul₄ b d n).trans_eq (mul_one _)⟩
  one_mem' := ⟨⟨⊥, inferInstance, fun n => by rw [coeff_one]; split_ifs <;> simp⟩, fun n => by rw [coeff_one]; split_ifs <;> simp⟩
  add_mem' := fun ⟨⟨K, _, a⟩, b⟩ ⟨⟨L, _, c⟩, d⟩ => ⟨⟨K ⊔ L, inferInstance, fun n => add_mem (le_sup_left (a := K) (a _)) (le_sup_right (b := L) (c _))⟩,
    fun n => (norm_add_le_max _ _).trans (max_le (b n) (d n))⟩
  zero_mem' := ⟨⟨⊥, inferInstance, by simp⟩, by simp⟩
  neg_mem' := fun ⟨⟨K, _, a⟩, b⟩ => ⟨⟨K, inferInstance, fun n => neg_mem (a n)⟩, by simpa using b⟩
theorem norm_coeff_le_iSup_integralSeries (F : integralSeriesOverFiniteExtensions p) (n : ℕ) : ‖coeff n F.1‖ ≤ ⨆ n, ‖coeff n F.1‖ := le_ciSup (f := fun n => ‖coeff n F.1‖) ⟨1, by rintro _ ⟨n, rfl⟩; exact F.2.2 n⟩ n
theorem exists_first_norm_coeff_eq_iSup (F : integralSeriesOverFiniteExtensions p) : ∃ n, ‖coeff n F.1‖ = ⨆ n, ‖coeff n F.1‖ ∧ ∀ m < n, ‖coeff m F.1‖ < ⨆ n, ‖coeff n F.1‖ := by
  classical
  have : ∃ n, ‖coeff n F.1‖ = ⨆ n, ‖coeff n F.1‖ := by
    obtain ⟨K, _, a⟩ := F.2.1
    obtain ⟨ρ, r1, r2⟩ := AbsoluteGenusZero.disc_base K
    rcases ((norm_nonneg _).trans (norm_coeff_le_iSup_integralSeries F 0)).eq_or_lt with o | o
    · exact ⟨0, le_antisymm (norm_coeff_le_iSup_integralSeries F 0) (o ▸ norm_nonneg _)⟩
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (mul_lt_of_lt_one_left o r1)
    refine ⟨n, le_antisymm (norm_coeff_le_iSup_integralSeries F n) (ciSup_le fun m => not_lt.1 fun u => hn.not_ge ?_)⟩
    have m0 := (norm_nonneg _).trans_lt u
    have := r2 _ (div_mem (a n) (a m)) (by rwa [norm_div, div_lt_one m0])
    rw [norm_div, div_le_iff₀ m0] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_coeff_le_iSup_integralSeries F m) (by simpa using r2 0 (zero_mem _) (by simp)))
  exact ⟨_, Nat.find_spec this, fun m l => (norm_coeff_le_iSup_integralSeries F m).lt_of_ne (Nat.find_min this l)⟩
variable (p) in
def integralSeriesGaussNorm : AbsoluteValue (integralSeriesOverFiniteExtensions p) ℝ where
  toFun F := ⨆ n, ‖coeff n F.1‖
  map_mul' F G := le_antisymm (ciSup_le (norm_coeff_mul_le_mul₄ (norm_coeff_le_iSup_integralSeries F) (norm_coeff_le_iSup_integralSeries G))) (by
    obtain ⟨i, i1, i2⟩ := exists_first_norm_coeff_eq_iSup F
    obtain ⟨j, j1, j2⟩ := exists_first_norm_coeff_eq_iSup G
    refine le_trans (not_lt.1 fun o => ?_) (norm_coeff_le_iSup_integralSeries _ (i + j))
    have o0 := (norm_nonneg _).trans_lt o
    have f0 := pos_of_mul_pos_left o0 (j1 ▸ norm_nonneg _)
    have g0 := pos_of_mul_pos_right o0 f0.le
    rw [Subring.coe_mul, coeff_mul, ← add_sum_erase _ _ (HasAntidiagonal.mem_antidiagonal.2 (rfl : (i, j).1 + (i, j).2 = _))] at o
    have := sum_induction (s := (antidiagonal (i + j)).erase (i, j)) (fun q : ℕ × ℕ => coeff q.1 F.1 * coeff q.2 G.1) (‖·‖ < (⨆ n, ‖coeff n F.1‖) * ⨆ n, ‖coeff n G.1‖)
      (fun a b u w => (norm_add_le_max a b).trans_lt (max_lt u w)) (by simpa using o0) fun q m => by
        rw [norm_mul]
        obtain ⟨m1, m2⟩ := mem_erase.1 m
        rw [HasAntidiagonal.mem_antidiagonal] at m2
        rcases lt_or_ge q.1 i with u | u
        · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (i2 _ u) (norm_coeff_le_iSup_integralSeries G _) (norm_nonneg _) g0
        · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (norm_coeff_le_iSup_integralSeries F _) (j2 _ (by have := mt (Prod.ext_iff.2) m1; simp at this; omega)) (norm_nonneg _) f0
    have := (norm_sub_le_max_of_isUltrametricDist _ _).trans_lt (max_lt o this)
    rw [add_sub_cancel_right, norm_mul, i1, j1] at this
    exact this.false)
  nonneg' F := (norm_nonneg _).trans (norm_coeff_le_iSup_integralSeries F 0)
  eq_zero' F := ⟨fun o => Subtype.ext (PowerSeries.ext fun n => norm_le_zero_iff.1 ((norm_coeff_le_iSup_integralSeries F n).trans_eq o)), by rintro rfl; simp⟩
  add_le' F G := ciSup_le fun n => by rw [Subring.coe_add, map_add]; exact (norm_add_le _ _).trans (add_le_add (norm_coeff_le_iSup_integralSeries F n) (norm_coeff_le_iSup_integralSeries G n))
theorem norm_coeff_le_integralSeriesGaussNorm (F : integralSeriesOverFiniteExtensions p) (n : ℕ) : ‖coeff n F.1‖ ≤ integralSeriesGaussNorm p F := norm_coeff_le_iSup_integralSeries F n
theorem integralSeriesGaussNorm_le_of_norm_coeff_le {F : integralSeriesOverFiniteExtensions p} {r : ℝ} (h : ∀ n, ‖coeff n F.1‖ ≤ r) : integralSeriesGaussNorm p F ≤ r := ciSup_le h
theorem integralSeriesGaussNorm_le_one (F : integralSeriesOverFiniteExtensions p) : integralSeriesGaussNorm p F ≤ 1 := integralSeriesGaussNorm_le_of_norm_coeff_le F.2.2
theorem isNonarchimedean_integralSeriesGaussNorm : IsNonarchimedean (integralSeriesGaussNorm p) := fun F G => integralSeriesGaussNorm_le_of_norm_coeff_le fun n => by rw [Subring.coe_add, map_add]; exact (norm_add_le_max _ _).trans (max_le_max (norm_coeff_le_integralSeriesGaussNorm F n) (norm_coeff_le_integralSeriesGaussNorm G n))
theorem integralSeriesGaussNorm_prime : integralSeriesGaussNorm p p = ‖(p : Qb p)‖ := by
  have e : ((p : integralSeriesOverFiniteExtensions p) : (Qb p)⟦X⟧) = C (p : Qb p) := by simp
  exact le_antisymm (integralSeriesGaussNorm_le_of_norm_coeff_le fun n => by rw [e, coeff_C]; split_ifs <;> simp) (by simpa [e] using norm_coeff_le_integralSeriesGaussNorm (p : integralSeriesOverFiniteExtensions p) 0)
theorem norm_coeff_powerSeries_derivative (F : (Qb p)⟦X⟧) (n : ℕ) : ‖coeff n (derivative (R := _) F)‖ ≤ ‖coeff (n + 1) F‖ := by
  rw [coeff_derivative, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by exact_mod_cast norm_natCast_le_one (Qb p) (n + 1))
variable (p) in
def integralSeriesDerivation : Derivation ℤ (integralSeriesOverFiniteExtensions p) (integralSeriesOverFiniteExtensions p) := .mk' (AddMonoidHom.mk' (fun F : integralSeriesOverFiniteExtensions p => (⟨CompatibilityTheory.PowerSeries.derivative (R := _) F.1, F.2.1.imp fun K a => ⟨a.1, fun n => by
    rw [coeff_derivative]; exact mul_mem (a.2 _) (add_mem (K.natCast_mem n) (one_mem K))⟩, fun n => (norm_coeff_powerSeries_derivative _ n).trans (F.2.2 _)⟩ : integralSeriesOverFiniteExtensions p))
  fun F G => Subtype.ext (map_add (CompatibilityTheory.PowerSeries.derivative _) F.1 G.1)).toIntLinearMap fun F G => Subtype.ext ((CompatibilityTheory.PowerSeries.derivative _).leibniz F.1 G.1)
theorem integralSeriesGaussNorm_derivation_le (F : integralSeriesOverFiniteExtensions p) : integralSeriesGaussNorm p (integralSeriesDerivation p F) ≤ integralSeriesGaussNorm p F := integralSeriesGaussNorm_le_of_norm_coeff_le fun n => (norm_coeff_powerSeries_derivative F.1 n).trans (norm_coeff_le_integralSeriesGaussNorm F (n + 1))
theorem integralSeries_isUnit_of_norm_coeff_zero (F : integralSeriesOverFiniteExtensions p) (h : ‖coeff 0 F.1‖ = 1) : IsUnit F := by
  obtain ⟨K, _, a⟩ := F.2.1
  rw [coeff_zero_eq_constantCoeff] at h
  have : ∀ n, coeff n F.1⁻¹ ∈ K ∧ ‖coeff n F.1⁻¹‖ ≤ 1 := fun n => by
    have a0 : constantCoeff F.1 ∈ K := by simpa using a 0
    induction n using Nat.strong_induction_on with | _ n ih =>
    rw [coeff_inv]
    split_ifs
    · exact ⟨inv_mem a0, by simp [h]⟩
    refine ⟨mul_mem (neg_mem (inv_mem a0)) (sum_mem fun q _ => ?_), ?_⟩
    · split_ifs with u
      exacts [mul_mem (a _) (ih _ u).1, zero_mem _]
    rw [norm_mul, norm_neg, norm_inv, h, inv_one, one_mul]
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q _ => ?_
    split_ifs with u
    exacts [(norm_mul_le _ _).trans (mul_le_one₀ (F.2.2 _) (norm_nonneg _) (ih _ u).2), by simp]
  exact .of_mul_eq_one ⟨F.1⁻¹, ⟨K, ‹_›, fun n => (this n).1⟩, fun n => (this n).2⟩ (Subtype.ext (PowerSeries.mul_inv_cancel _ (norm_ne_zero_iff.1 (h ▸ one_ne_zero))))
theorem norm_coeff_zero_of_integralSeries_isUnit {F : integralSeriesOverFiniteExtensions p} (h : IsUnit F) : ‖coeff 0 F.1‖ = 1 := by
  obtain ⟨G, e⟩ := h.exists_right_inv
  have := congrArg (fun H : integralSeriesOverFiniteExtensions p => ‖coeff 0 H.1‖) e
  simp only [Subring.coe_mul, coeff_zero_eq_constantCoeff, map_mul, norm_mul, Subring.coe_one, map_one, norm_one] at this
  refine (F.2.2 0).eq_of_not_lt fun o => (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) o (G.2.2 0)).ne ?_
  simpa using this
theorem norm_coeff_pow_prime_sub_le (n : ℕ) : ∀ B : integralSeriesOverFiniteExtensions p, ‖coeff n (B ^ p).1 - if p ∣ n then coeff (n / p) B.1 ^ p else 0‖ ≤ ‖(p : Qb p)‖ * integralSeriesGaussNorm p B := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro B
  have pp := hp.out
  let B' : integralSeriesOverFiniteExtensions p := ⟨.mk fun n => coeff (n + 1) B.1, B.2.1.imp fun K a => ⟨a.1, fun n => by simpa using a.2 _⟩, fun n => by simpa using B.2.2 _⟩
  let x : integralSeriesOverFiniteExtensions p := ⟨X, ⟨⊥, inferInstance, fun n => by rw [coeff_X]; split_ifs <;> simp⟩, fun n => by rw [coeff_X]; split_ifs <;> simp⟩
  have b : integralSeriesGaussNorm p B' ≤ integralSeriesGaussNorm p B := integralSeriesGaussNorm_le_of_norm_coeff_le fun n => by simpa [B'] using norm_coeff_le_integralSeriesGaussNorm B _
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq pp (x * B') (B - x * B')
  have e : (B - x * B').1 = C (coeff 0 B.1) := sub_eq_of_eq_add' (by simpa using eq_X_mul_shift_add_const B.1)
  have u := (norm_coeff_le_integralSeriesGaussNorm ((p : integralSeriesOverFiniteExtensions p) * B' * (x * (B - x * B') * r)) n).trans (show _ ≤ ‖(p : Qb p)‖ * integralSeriesGaussNorm p B by
    rw [map_mul, map_mul, integralSeriesGaussNorm_prime]
    exact (mul_le_of_le_one_right (by positivity) (integralSeriesGaussNorm_le_one _)).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _)))
  rw [show B ^ p = x ^ p * B' ^ p + (B - x * B') ^ p + p * B' * (x * (B - x * B') * r) by rw [add_sub_cancel, mul_pow] at hr; linear_combination hr,
    Subring.coe_add, map_add, add_sub_right_comm]
  refine (norm_add_le_max _ _).trans (max_le ?_ u)
  rw [Subring.coe_add, map_add, Subring.coe_pow, e, ← map_pow, coeff_C, Subring.coe_mul, Subring.coe_pow, coeff_X_pow_mul']
  rcases lt_or_ge n p with l | l
  · rw [if_neg l.not_ge]
    obtain rfl | n0 := eq_or_ne n 0
    · simp; positivity
    · rw [if_neg n0, if_neg (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero n0) l)]; simp; positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
    have := pp.pos
    rw [if_pos l, if_neg (by omega), add_zero, Nat.add_sub_cancel, Nat.add_div_right _ this]
    simpa [B'] using (ih m (by omega) B').trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
theorem norm_coeff_one_add_pow_prime_sub_le (B : integralSeriesOverFiniteExtensions p) (n : ℕ) : ‖coeff n ((1 + B) ^ p - 1).1 - if p ∣ n then coeff (n / p) B.1 ^ p else 0‖ ≤ ‖(p : Qb p)‖ * integralSeriesGaussNorm p B := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out 1 B
  rw [show (1 + B) ^ p - 1 = B ^ p + p * B * r by rw [hr]; ring, Subring.coe_add, map_add, add_sub_right_comm]
  refine (norm_add_le_max _ _).trans (max_le (norm_coeff_pow_prime_sub_le n B) ((norm_coeff_le_integralSeriesGaussNorm _ n).trans ?_))
  rw [map_mul, map_mul, integralSeriesGaussNorm_prime]
  exact mul_le_of_le_one_right (by positivity) (integralSeriesGaussNorm_le_one _)
theorem exists_finite_extension_norm_sub_pow_lt (K : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] K] {δ : ℝ} (d : 0 < δ) :
    ∃ L : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] L ∧ ∀ a ∈ K, ‖a‖ ≤ 1 → ∃ b ∈ L, ‖a - b ^ p‖ < δ := by
  obtain ⟨t, f, h⟩ := Metric.totallyBounded_iff.1 (AbsoluteGenusZero.isCompact_unitBall_finite_extension K).totallyBounded δ d
  choose r hr using fun a : Qb p => IsAlgClosed.exists_pow_nat_eq a hp.out.pos
  have := (f.image r).to_subtype
  refine ⟨adjoin _ (r '' t), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun a m l => ?_⟩
  obtain ⟨c, u, w⟩ := Set.mem_iUnion₂.1 (h ⟨m, l⟩)
  exact ⟨r c, subset_adjoin _ _ ⟨c, u, rfl⟩, by rwa [hr, ← dist_eq_norm]⟩
theorem integralSeries_one_add_eq_pow_mul_one_add {Z : integralSeriesOverFiniteExtensions p} (u : IsUnit (1 + Z)) {ρ : ℝ} (r0 : 0 < ρ) (h : ∀ n, ‖coeff (p * n) Z.1‖ ≤ ρ ^ p) :
    ∃ g Z' : integralSeriesOverFiniteExtensions p, 1 + Z = g ^ p * (1 + Z') ∧ ∀ n, ‖coeff (p * n) Z'.1‖ ≤ ‖(p : Qb p)‖ * ρ := by
  have pp := hp.out
  have p0 : 0 < ‖(p : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 pp.ne_zero)
  obtain ⟨K, _, a⟩ := Z.2.1
  obtain ⟨L, _, hL⟩ := exists_finite_extension_norm_sub_pow_lt K (δ := min 1 (min (ρ ^ p) (‖(p : Qb p)‖ * ρ))) (by positivity)
  choose b b1 b2 using fun n => hL _ (a (p * n)) (Z.2.2 _)
  simp only [lt_min_iff] at b2
  have sb : ∀ {a b : Qb p} {r}, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖a - b‖ ≤ r := fun {a b r} u w => (norm_sub_le_max_of_isUltrametricDist a b).trans (max_le u w)
  have b3 : ∀ n {r}, ‖coeff (p * n) Z.1‖ ≤ r → ‖coeff (p * n) Z.1 - b n ^ p‖ ≤ r → ‖b n‖ ^ p ≤ r := fun n r u w => by
    have := sb u w
    rwa [sub_sub_cancel, norm_pow] at this
  let B : integralSeriesOverFiniteExtensions p := ⟨.mk b, ⟨L, ‹_›, fun n => by rw [coeff_mk]; exact b1 n⟩, fun n => by rw [coeff_mk]; exact (pow_le_one_iff_of_nonneg (norm_nonneg _) pp.ne_zero).1 (b3 n (Z.2.2 (p * n)) (b2 n).1.le)⟩
  have nB : integralSeriesGaussNorm p B ≤ ρ := integralSeriesGaussNorm_le_of_norm_coeff_le fun n => (pow_le_pow_iff_left₀ (norm_nonneg _) r0.le pp.ne_zero).1 (by rw [coeff_mk]; exact b3 n (h n) (b2 n).2.1.le)
  have e : ∀ n {r}, ‖coeff (p * n) Z.1 - b n ^ p‖ ≤ r → ‖(p : Qb p)‖ * integralSeriesGaussNorm p B ≤ r → ‖coeff (p * n) (Z - ((1 + B) ^ p - 1)).1‖ ≤ r := fun n r u w => by
    have := sb u ((norm_coeff_one_add_pow_prime_sub_le B (p * n)).trans w)
    rwa [if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left _ pp.pos, coeff_mk, sub_sub_sub_cancel_right, ← map_sub, ← AddSubgroupClass.coe_sub] at this
  have uB : IsUnit (1 + B) := (isUnit_pow_iff pp.ne_zero).1 (integralSeries_isUnit_of_norm_coeff_zero _ (((1 + B) ^ p).2.2 0 |>.eq_of_not_lt fun o => by
    have := (norm_add_le_max _ _).trans_lt (max_lt o ((e 0 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt (b2 0).1
      (mul_lt_one_of_nonneg_of_lt_one_left p0.le AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂ (integralSeriesGaussNorm_le_one B)))))
    rw [mul_zero, ← map_add, ← Subring.coe_add, show (1 + B) ^ p + (Z - ((1 + B) ^ p - 1)) = 1 + Z by ring, norm_coeff_zero_of_integralSeries_isUnit u] at this
    exact this.false))
  obtain ⟨r, hr⟩ := uB.exists_right_inv
  refine ⟨1 + B, (Z - ((1 + B) ^ p - 1)) * r ^ p, by rw [mul_add, mul_left_comm, ← mul_pow, hr]; ring, fun n => ?_⟩
  rw [Subring.coe_mul, coeff_mul]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q m => (norm_mul_le _ _).trans ?_
  by_cases o : p ∣ q.1
  · obtain ⟨i, o⟩ := o
    rw [o]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((r ^ p).2.2 _)).trans (e i (b2 i).2.2.le (mul_le_mul_of_nonneg_left nB p0.le))
  · have o' : ¬ p ∣ q.2 := fun w => o ((Nat.dvd_add_left w).1 (HasAntidiagonal.mem_antidiagonal.1 m ▸ dvd_mul_right p n))
    have := norm_coeff_one_add_pow_prime_sub_le (-(B * r)) q.2
    rw [if_neg o', sub_zero, show 1 + -(B * r) = r by linear_combination -hr, AddSubgroupClass.coe_sub, map_sub, Subring.coe_one, coeff_one, if_neg (by rintro w; simp [w] at o'), sub_zero,
      AbsoluteValue.map_neg, map_mul] at this
    exact (mul_le_of_le_one_left (norm_nonneg _) ((Z - _).2.2 _)).trans (this.trans (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right ((integralSeriesGaussNorm p).nonneg _) (integralSeriesGaussNorm_le_one _)).trans nB) p0.le))
variable {w : ℂ_[p]} (hw : ‖w‖ < 1)
include hw
theorem summable_norm_integralSeries_coeff_mul_pow (F : integralSeriesOverFiniteExtensions p) : Summable fun n => ‖((coeff n F.1 : Qb p) : ℂ_[p]) * w ^ n‖ := .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
  rw [norm_mul, norm_pow, PadicComplex.norm_extends]; exact mul_le_of_le_one_left (by positivity) (F.2.2 n)) (summable_geometric_of_lt_one (norm_nonneg _) hw)
def integralSeriesEval : integralSeriesOverFiniteExtensions p →+* ℂ_[p] where
  toFun F := ∑' n, (coeff n F.1 : Qb p) * w ^ n
  map_one' := by rw [tsum_eq_single 0 fun n o => by simp [coeff_one, o]]; simp
  map_zero' := by simp
  map_add' F G := by rw [← (summable_norm_integralSeries_coeff_mul_pow hw F).of_norm.tsum_add (summable_norm_integralSeries_coeff_mul_pow hw G).of_norm]; simp [PadicComplex.coe_eq, add_mul]
  map_mul' F G := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_integralSeries_coeff_mul_pow hw F) (summable_norm_integralSeries_coeff_mul_pow hw G)]
    refine tsum_congr fun n => ?_
    simp only [PadicComplex.coe_eq, Subring.coe_mul, coeff_mul, map_sum, map_mul, sum_mul]
    exact sum_congr rfl fun q m => by rw [← HasAntidiagonal.mem_antidiagonal.1 m]; ring
theorem hasSum_integralSeriesEval (F : integralSeriesOverFiniteExtensions p) : HasSum (fun n => ((coeff n F.1 : Qb p) : ℂ_[p]) * w ^ n) (integralSeriesEval hw F) := (summable_norm_integralSeries_coeff_mul_pow hw F).of_norm.hasSum
theorem norm_integralSeriesEval_le_gaussNorm (F : integralSeriesOverFiniteExtensions p) : ‖integralSeriesEval hw F‖ ≤ integralSeriesGaussNorm p F := O.norm_le_of_hasSum_of_forall_le (hasSum_integralSeriesEval hw F) fun n => by
  rw [norm_mul, norm_pow, PadicComplex.norm_extends]; exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw.le)).trans (norm_coeff_le_integralSeriesGaussNorm F n)
omit hw in
theorem coeff_eq_of_hasSum_eq_on_unit_disc {a b : ℕ → ℂ_[p]} (h : ∀ w : ℂ_[p], ‖w‖ < 1 → ∃ S, HasSum (fun n => a n * w ^ n) S ∧ HasSum (fun n => b n * w ^ n) S) (n : ℕ) : a n = b n := by
  have := O.norm_coeff_le_maximum_principle (p := p) (ε := 0) (b := fun n => (a n - b n) * p ^ n) (fun ω o => by
    obtain ⟨S, u, w⟩ := h (p * ω) (by simpa [o] using O.padicComplex_norm_prime_lt_one₆)
    exact ⟨_, by simpa only [sub_mul, mul_pow, mul_assoc] using u.sub w, by simp⟩) n
  simpa [hp.out.ne_zero, sub_eq_zero, -norm_mul] using this
omit hw in
theorem val_artinSchreier_lt_one_of_kummer {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ζ : Qb p} (z : IsPrimitiveRoot ζ p) {A x : F}
    (h : ‖ζ - 1‖ * v x < 1) (e : (1 + (ζ - 1) • A) ^ p = 1 + (ζ - 1) ^ p • x) : v (A ^ p - A - x) < 1 := by
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one z
  have pp := hp.out
  obtain ⟨κ, k1, k2, k3⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na vc z
  have a1 : v ((ζ - 1) • A) ≤ 1 := by
    have : v (1 + (ζ - 1) • A) ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 (by
      rw [← map_pow, e]
      refine abv_add_le_of_le_of_le na v.map_one.le (le_trans ?_ h.le)
      rw [abv_smul_eq_norm_mul vc, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one l0.le l1.le pp.ne_zero) (v.nonneg _))
    simpa using abv_sub_le_of_le_of_le na this v.map_one.le
  obtain ⟨c, c1, c2⟩ := exists_one_add_pow_prime_eq₂ na pp a1
  have e2 : A ^ p - A - x = -((κ + 1) * A + κ * c * (A * (ζ - 1) • A)) := by
    refine smul_right_injective F (pow_ne_zero p (norm_pos_iff.1 l0)) ?_
    rw [e, smul_pow, mul_smul_comm, ← smul_mul_assoc, k1] at c2
    simp only [Algebra.smul_def] at c2 ⊢
    linear_combination -c2
  have b : ∀ r, ‖ζ - 1‖ * v A < r → ‖ζ - 1‖ * v A ^ 2 < r → v (A ^ p - A - x) < r := fun r u w => by
    rw [e2, v.map_neg]
    refine abv_add_lt_of_lt_of_lt na (lt_of_le_of_lt ?_ u) (lt_of_le_of_lt ?_ w)
    · rw [map_mul]; exact mul_le_mul_of_nonneg_right k3 (v.nonneg _)
    · rw [map_mul, map_mul, map_mul, k2, one_mul, abv_smul_eq_norm_mul vc, mul_left_comm (v A), ← sq]
      exact mul_le_of_le_one_left (by positivity) c1
  have := v.nonneg A
  rcases le_or_gt (v A) 1 with o | o
  · exact b 1 (by nlinarith) (by nlinarith [mul_le_one₀ o this o])
  have o2 : v A ^ 2 ≤ v x := not_lt.1 fun u => by
    have := abv_add_lt_of_lt_of_lt na (abv_add_lt_of_lt_of_lt na (b (v A ^ 2) (by nlinarith) (mul_lt_of_lt_one_left (by positivity) l1)) u) (show v A < v A ^ 2 by nlinarith)
    rw [sub_add_cancel, sub_add_cancel, map_pow] at this
    exact this.not_ge (pow_le_pow_right₀ o.le pp.two_le)
  exact b 1 (by nlinarith) (by nlinarith)
end ProPGrothendieck.CurveTowers.C
