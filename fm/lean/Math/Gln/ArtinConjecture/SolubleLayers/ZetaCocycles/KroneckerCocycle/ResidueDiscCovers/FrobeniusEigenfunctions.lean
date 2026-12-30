import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.StandardCovers
noncomputable section
namespace ArtinSoluble.C.Rec.FrobeniusEigenfunction
open Filter Topology Tower₄
open P.Phase (frobeniusZPow frobenius_pow_prime_pow frobeniusIterate_natCast)
variable {p : ℕ} [hp : Fact p.Prime] {g : TiltCp p → ℂ_[p]} {y : TiltCp p} {β : ℂ_[p]}

def cv (x) := co (std p Unit) x ()
theorem norm_cv_lt (x) : ‖cv (p := p) x‖ < 1 := co_lt _ _ _
theorem exists_preimage_of_norm_lt_one (h : ‖y‖ < 1) : ∃ x, cv x = y := (co_surj (std p Unit) fun _ => h).imp fun _ e => congrFun e ()

variable (p) in
def ex (m : ℕ) (l : ℤ) : Unit → PInvertedNaturals p := fun _ => m • ppow p l

theorem ex_surj (a) : ∃ m l, ex p m l = a := let ⟨m, _, e⟩ := exists_eq_nsmul_ppow_neg (a ()); ⟨m, _, funext fun _ => e.symm⟩
theorem deg_ex (m l) : deg (ex p m l) = m * (p : ℝ) ^ l := by simp [deg, ex, ppow, Ser.coe_nat]
theorem deg_inj : Function.Injective (deg (p := p) (ι := Unit)) := fun a b e => funext fun _ => by simpa [deg] using e
theorem mon_ex (m l x) : (std p Unit).mon (ex p m l) x = sharp (frobeniusZPow p l (cv x ^ m)) := by
  simp only [Disc.mon, ex, AddChar.map_nsmul_eq_pow, T_eq]; simp [cv]

def IsHolomorphicOnCover₂ (g : TiltCp p → ℂ_[p]) : Prop := (fun x => g (cv x)) ∈ (std p Unit).hol
def cf (g : TiltCp p → ℂ_[p]) := (std p Unit).coeff fun x => g (cv x)

theorem IsHolomorphicOnCover₂.comb {g'} (h : IsHolomorphicOnCover₂ g) (h' : IsHolomorphicOnCover₂ g') (c : ℂ_[p]) :
    IsHolomorphicOnCover₂ (fun y => g y + c * g' y) ∧ ∀ a, cf (fun y => g y + c * g' y) a = cf g a + c * cf g' a :=
  have := Ser.series_add (Disc.isSeries_coeff h) (Ser.series_smul c (Disc.isSeries_coeff h'))
  ⟨this.mem fun _ => trivial, congrFun this.coeff_eq⟩

theorem IsHolomorphicOnCover₂.rel (h : IsHolomorphicOnCover₂ g) {ω : TiltCp p} (hω : ‖ω‖ ≤ 1) {n : ℕ} (hn : n ≠ 0) (e : ∀ y, ‖y‖ < 1 → g (ω * y ^ n) = β * g y) (m l) :
    β * cf g (ex p (n * m) l) = sharp (frobeniusZPow p l (ω ^ m)) * cf g (ex p m l) := by
  have : ∀ a, ∃ m' l', ex p m' l' = a ∧ (ex p m l = a → m' = m ∧ l' = l) := fun a => by
    by_cases h : ex p m l = a
    · exact ⟨m, l, h, by simp⟩
    · simpa only [h, false_imp_iff, and_true] using ex_surj a
  choose M L e1 e2 using this
  have d : ∀ m l, deg (ex p (n * m) l) = n * deg (ex p m l) := by simp [deg_ex, mul_assoc]
  have S : (std p Unit).IsSeries (cf g) _ := Disc.isSeries_coeff h
  have := Ser.hasSum_coeff (D := std p Unit) (f := β • fun x => g (cv x)) (fun a => ex p (n * M a) (L a))
    (fun a => sharp (frobeniusZPow p (L a) (ω ^ M a)) * cf g a) (fun ρ h0 h1 => squeeze_zero (fun _ => by positivity) (fun a => by
      rw [d, e1, norm_mul, norm_sharp]
      refine mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (norm_frobenius_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hω) _))
        (Real.rpow_le_rpow_of_exponent_ge h0 h1.le (le_mul_of_one_le_left ?_ (by norm_cast; omega))) (by positivity) (norm_nonneg _)
      rw [← e1 a, deg_ex]; positivity) (S.conv ρ h0 h1)) (fun x => by
      obtain ⟨z, hz⟩ := exists_preimage_of_norm_lt_one (y := ω * cv x ^ n) (by
        rw [norm_mul, norm_pow]; exact mul_lt_one_of_nonneg_of_lt_one_right hω (by positivity) (pow_lt_one₀ (norm_nonneg _) (norm_cv_lt x) hn))
      have := S.sum z
      rw [hz, e _ (norm_cv_lt x)] at this
      refine this.congr_fun fun a => ?_
      have := mon_ex (M a) (L a) z
      rw [e1] at this
      simp [this, mon_ex, hz]; ring) (ex p (n * m) l)
  have k : ∀ a, ex p (n * M a) (L a) = ex p (n * m) l ↔ a = ex p m l := fun a => by
    rw [← deg_inj.eq_iff, d, d, e1, mul_right_inj' (by simpa), deg_inj.eq_iff]
  simpa [k, e2 _ rfl, (Ser.series_smul β S).coeff_eq] using this.tsum_eq.symm

theorem dominant {σ : Type} {c d : σ → ℝ} (c0 : ∀ a, 0 ≤ c a) (d0 : ∀ a, 0 ≤ d a) (inj : Function.Injective d) {ρ M : ℝ} (h0 : 0 < ρ)
    (conv : Tendsto (fun a => c a * ρ ^ d a) cofinite (𝓝 0)) (M0 : 0 < M) {o} (ho : M < c o * ρ ^ d o) :
    ∀ᶠ r in 𝓝[<] ρ, ∃ a, M < c a * r ^ d a ∧ ∀ b ≠ a, c b * r ^ d b < c a * r ^ d a := by
  let F := {a | ¬ c a * ρ ^ d a < M}
  have fin : F.Finite := conv.eventually_lt_const M0
  have ne : ∀ᶠ r in 𝓝[<] ρ, ∀ a ∈ F, ∀ b ∈ F, ¬ (0 < r ∧ b ≠ a ∧ c b * r ^ d b = c a * r ^ d a) := by
    simp only [fin.eventually_all]
    refine fun a _ b hb => (nhdsLT_le_nhdsNE ρ).trans (nhdsNE_le_cofinite ρ)
      (Set.Subsingleton.finite (s := {r | 0 < r ∧ b ≠ a ∧ c b * r ^ d b = c a * r ^ d a}) ?_).compl_mem_cofinite
    rintro x ⟨x0, n, hx⟩ y ⟨y0, -, hy⟩
    refine (Real.rpow_left_inj x0.le y0.le (sub_ne_zero.2 (inj.ne n))).1 (mul_left_cancel₀ (a := c b) (fun e => hb (by simpa [e])) ?_)
    rw [Real.rpow_sub x0, Real.rpow_sub y0, ← mul_div_assoc, ← mul_div_assoc, hx, hy]; field_simp
  filter_upwards [ne, Ioo_mem_nhdsLT h0, eventually_nhdsWithin_of_eventually_nhds
    (((Real.continuousAt_rpow_const ρ (d o) (.inl h0.ne')).tendsto.const_mul (c o)).eventually_const_lt ho)] with r ne hr h
  obtain ⟨a, ha, mx⟩ := Set.exists_max_image F (fun a => c a * r ^ d a) fin ⟨o, ho.not_gt⟩
  replace h := h.trans_le (mx o ho.not_gt)
  refine ⟨a, h, fun b n => ?_⟩
  by_cases hb : c b * ρ ^ d b < M
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1.le hr.2.le (d0 b)) (c0 b)).trans_lt (hb.trans h)
  · exact (mx b hb).lt_of_ne fun e => ne a ha b hb ⟨hr.1, n, e⟩

theorem IsHolomorphicOnCover₂.circle (h : IsHolomorphicOnCover₂ g) {s θ : ℝ} {N : ℕ} (s0 : 0 < s) (N0 : N ≠ 0) (hβ : ‖β‖⁻¹ = ((p : ℝ) ^ N) ^ s)
    (fr : ∀ y, ‖y‖ < 1 → g (y ^ p ^ N) = β * g y) (θ0 : 0 < θ) (θ1 : θ < 1) {o} (ho : cf g o ≠ 0) :
    (∀ l, cf g (ex p 0 l) = 0) ∧ ∃ C ≥ 0, (∀ y, ‖y‖ < 1 → ‖g y‖ ≤ C * sz s ‖y‖) ∧ ∃ t : TiltCp p, ‖t‖ < 1 ∧ ∃ a,
      θ * (C * sz s ‖t‖) < ‖cf g a‖ * ‖t‖ ^ deg a ∧ ∀ b ≠ a, ‖cf g b‖ * ‖t‖ ^ deg b < ‖cf g a‖ * ‖t‖ ^ deg a := by
  have S : (std p Unit).IsSeries (cf g) _ := Disc.isSeries_coeff h
  have p1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have Q1 := one_lt_pow₀ p1 N0
  have rel := h.rel (β := β) norm_one.le (pow_ne_zero N hp.out.ne_zero) (by simpa using fr)
  simp only [one_pow, map_one, one_mul] at rel
  have z : ∀ l, cf g (ex p 0 l) = 0 := fun l => eq_zero_of_mul_eq_self_left
    (fun e => (Real.one_lt_rpow Q1 s0).ne (by simpa [e] using hβ)) (rel 0 l)
  have d0 : ∀ a : Unit → PInvertedNaturals p, 0 ≤ deg a := fun a => Finset.sum_nonneg fun _ _ => Ser.exponent_nonneg₂ _
  have dp : ∀ {a}, cf g a ≠ 0 → 0 < deg a := fun {a} n => (d0 a).lt_of_ne fun e =>
    n (deg_inj (show deg (ex p 0 0) = deg a by simpa [deg_ex]) ▸ z 0)
  let w := fun a => ‖cf g a‖ / deg a ^ s
  have bd : BddAbove (Set.range w) := by
    obtain ⟨B, hB⟩ := (S.conv 2⁻¹ (by norm_num) (by norm_num)).bddAbove_range_of_cofinite
    refine ⟨max 0 (B / 2⁻¹ ^ (p : ℝ) ^ N), Set.forall_mem_range.2 fun a => ?_⟩
    by_cases ne : cf g a = 0; · simp [w, ne]
    obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow (dp ne) Q1
    obtain ⟨m, l, rfl⟩ := ex_surj a
    have per : Function.Periodic (fun l => w (ex p m l)) N := fun l => by
      have : ex p m (l + N) = ex p (p ^ N * m) l := deg_inj (by simp [deg_ex, zpow_add₀ (zero_lt_one.trans p1).ne']; ring)
      simp only [w, this, ← rel m l, deg_ex, Nat.cast_mul, Nat.cast_pow, mul_assoc]
      rw [Real.mul_rpow (by positivity) (by positivity), ← hβ, ← div_div, div_inv_eq_mul, norm_mul, mul_comm]
    have e : deg (ex p m (l - n * N)) = deg (ex p m l) / ((p : ℝ) ^ N) ^ n := by
      rw [deg_ex, deg_ex, zpow_sub₀ (by positivity), zpow_mul', zpow_natCast, mul_div_assoc]
    rw [← one_le_div (by positivity), ← e] at h1
    rw [zpow_add_one₀ (by positivity), ← div_lt_iff₀' (by positivity), ← e] at h2
    refine le_max_of_le_right ((per.sub_int_mul_eq n).ge.trans ((div_le_self (norm_nonneg _) (Real.one_le_rpow h1 s0.le)).trans ?_))
    exact (le_div_iff₀ (by positivity)).2 ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2.le) (norm_nonneg _)).trans (hB ⟨_, rfl⟩))
  have W0 : 0 < iSup w := lt_of_lt_of_le (have := dp ho; by positivity) (le_ciSup bd o)
  have cs0 := cs_pos s0
  have k : ∀ {a} (r : ℝ), cf g a ≠ 0 → ‖cf g a‖ * r ^ deg a = w a * (deg a ^ s * r ^ deg a) := fun r n => by
    have := dp n; simp only [w]; field_simp
  refine ⟨z, iSup w * cs s, by positivity, fun y hy => ?_, ?_⟩
  · have := sz_nonneg (s := s) (norm_nonneg _) hy
    obtain ⟨x, rfl⟩ := exists_preimage_of_norm_lt_one hy
    refine Ser.hasSum_norm_le (S.sum x) (by positivity) fun a =>
      (Ser.norm_term_le ((rad_eq x).trans_le (pi_norm_const_le (cv x))) _ a).trans ?_
    by_cases n : cf g a = 0; · rw [n, norm_zero, zero_mul]; positivity
    have := dp n
    rw [k _ n, mul_assoc]
    exact mul_le_mul (le_ciSup bd a) (le_sz s0 (norm_nonneg _) hy this) (by positivity) W0.le
  obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup (mul_lt_of_lt_one_left W0 θ1)
  have n : cf g a ≠ 0 := fun e => ((mul_pos θ0 W0).trans ha).ne (by simp [w, e])
  obtain ⟨ρ, h0, h1, e⟩ : ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ deg a ^ s * ρ ^ deg a = cs s * sz s ρ := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos s0 (dp n)))
    refine ⟨_, Real.exp_pos _, this, ?_⟩
    rw [rpow_eq_sz s0 (Real.exp_pos _) this (dp n), Real.log_exp, neg_neg, mul_div_cancel₀ _ (dp n).ne', div_self s0.ne', one_mul, cs]
  have := sz_pos (s := s) h0 h1
  obtain ⟨r, hr, H⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset (half_lt_self h0)).1
    (dominant (M := θ * (iSup w * cs s * sz s ρ)) (o := a) (fun _ => norm_nonneg _) d0 deg_inj h0 (S.conv ρ h0 h1) (by positivity)
      (by rw [k _ n, e, mul_assoc, ← mul_assoc]; gcongr))
  obtain ⟨t, ht⟩ := Ser.exists_norm_btwn p ((half_pos h0).trans_le hr.1) hr.2
  obtain ⟨t, rfl⟩ := sharp_surj t
  rw [norm_sharp] at ht
  exact ⟨t, ht.2.trans h1, (H ht).imp fun a => And.imp_left (lt_of_le_of_lt (by gcongr; exact sz_mono s0 (norm_nonneg _) ht.2.le h1))⟩

theorem exists_root {m : ℕ} (hm : ¬ p ∣ m) (m1 : m ≠ 1) : ∃ ζ : TiltCp p, ζ ^ m = 1 ∧ ‖ζ‖ = 1 ∧ ‖ζ - 1‖ = 1 := by
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have : NeZero m := ⟨m0⟩
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] m
  obtain ⟨ζ, h, -, rfl⟩ := exists_teich (Nat.totient_pos.2 (NeZero.pos m))
    ((pow_eq_pow_of_modEq (Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.2 hm)) hu.1).trans (pow_one u))
  exact ⟨ζ, eq_of_mem_Fb_of_norm_sharp_sub_lt (pow_mem h m) (one_mem _) (by simp [hu.1]), norm_eq_one_of_mem_Fb h fun e => hu.ne_zero m0 (by simp [e]),
    norm_eq_one_of_mem_Fb (sub_mem h (one_mem _)) (sub_ne_zero.2 fun e => hu.ne_one (by omega) (by simp [e]))⟩

theorem IsHolomorphicOnCover₂.eq_zero (h : IsHolomorphicOnCover₂ g) {s θ : ℝ} {N : ℕ} (s0 : 0 < s) (N0 : N ≠ 0) (hβ : ‖β‖⁻¹ = ((p : ℝ) ^ N) ^ s)
    (fr : ∀ y, ‖y‖ < 1 → g (y ^ p ^ N) = β * g y) (θ0 : 0 < θ) (θ1 : θ < 1) (d : ℤ) (h1 : ∀ r < N, cf g (ex p 1 (r + d)) = 0)
    (add : ∀ C ≥ 0, (∀ y, ‖y‖ < 1 → ‖g y‖ ≤ C * sz s ‖y‖) → ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 →
      ∃ z, ‖z‖ = ‖y‖ ∧ ‖g (x + y) - g x - g z‖ ≤ θ * (C * sz s ‖y‖)) (hy : ‖y‖ < 1) : g y = 0 := by
  have S : (std p Unit).IsSeries (cf g) _ := Disc.isSeries_coeff h
  suffices ∀ a, cf g a = 0 by obtain ⟨x, rfl⟩ := exists_preimage_of_norm_lt_one hy; simp [← (S.sum x).tsum_eq, this]
  have sh : ∀ (n m : ℕ) l, ex p (p ^ n * m) l = ex p m (l + n) := fun n m l =>
    deg_inj (by simp [deg_ex, zpow_add₀ (NeZero.ne (p : ℝ))]; ring)
  replace h1 : ∀ l, cf g (ex p 1 l) = 0 := fun l => by
    have := hp.out.pos
    have β0 : β ≠ 0 := norm_pos_iff.1 (inv_pos.1 (by rw [hβ]; positivity))
    have per : Function.Periodic (fun l => cf g (ex p 1 l) = 0) N := fun l => by
      simpa [← sh, β0] using congrArg (· = 0) (h.rel (β := β) norm_one.le (pow_ne_zero N hp.out.ne_zero) (by simpa using fr) 1 l)
    obtain ⟨k, ⟨k1, k2⟩, e⟩ := per.exists_mem_Ico (by omega) l d
    exact e.mpr (by convert h1 (k - d).toNat (by omega) using 3; omega)
  refine fun o => by_contra fun ho => ?_
  obtain ⟨h0, C, C0, hC, t, t1, a, lt, dom⟩ := h.circle s0 N0 hβ fr θ0 θ1 ho
  have M0 := (mul_nonneg θ0.le (mul_nonneg C0 (sz_nonneg (norm_nonneg _) t1))).trans_lt lt
  obtain ⟨m, l, hm, rfl⟩ : ∃ m l, ¬ p ∣ m ∧ ex p m l = a := by
    obtain ⟨m, l, rfl⟩ := ex_surj a
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m) (by rintro rfl; simp [h0] at M0) p hp.out.ne_one
    exact ⟨m, _, hm, (sh _ _ _).symm⟩
  obtain ⟨ζ, e, ζ0, ζ1⟩ := exists_root hm (by rintro rfl; simp [h1] at M0)
  have key : ∀ y, ‖y‖ = ‖t‖ → ‖cf g (ex p m l) * sharp (frobeniusZPow p l (y ^ m))‖ = ‖cf g (ex p m l)‖ * ‖t‖ ^ deg (ex p m l) ∧
      ‖g y - cf g (ex p m l) * sharp (frobeniusZPow p l (y ^ m))‖ < ‖cf g (ex p m l)‖ * ‖t‖ ^ deg (ex p m l) := fun y hy => by
    obtain ⟨x, rfl⟩ := exists_preimage_of_norm_lt_one (hy.trans_lt t1)
    have n : ∀ a, ‖(std p Unit).mon a x‖ = ‖t‖ ^ deg a := fun a => by
      obtain ⟨m, l, rfl⟩ := ex_surj a
      rw [mon_ex, deg_ex, norm_sharp, P.Phase.norm_frobeniusIterate, norm_pow, hy, Real.rpow_natCast_mul (norm_nonneg _)]
    rw [← mon_ex]
    refine ⟨by rw [norm_mul, n], Ser.hasSum_norm_lt (hasSum_ite_sub_hasSum (S.sum x) (ex p m l)) fun b => ?_⟩
    split_ifs with hb
    · rwa [norm_zero]
    · rw [norm_mul, n]; exact dom b hb
  have n : ‖(ζ - 1) * t‖ = ‖t‖ := by simp [ζ1]
  obtain ⟨z, hz, le⟩ := add C C0 hC t _ t1 (n.trans_lt t1)
  rw [n] at hz le
  refine (key z hz).1.not_lt (lt_of_eq_of_lt (congrArg norm ?_)
    (Ser.sub_lt' (Ser.sub_lt' (Ser.sub_lt' (key (ζ * t) (by simp [ζ0])).2 (key t rfl).2) (key z hz).2) (le.trans_lt lt)))
  rw [mul_pow, e, one_mul, show t + (ζ - 1) * t = ζ * t by ring]; ring

end ArtinSoluble.C.Rec.FrobeniusEigenfunction
