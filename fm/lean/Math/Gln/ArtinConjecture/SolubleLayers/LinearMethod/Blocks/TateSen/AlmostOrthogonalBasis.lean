import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.EquivariantMeans
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.Defs
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tate
open Tilt Ann
variable {p : ℕ} [hp : Fact p.Prime] {J J' : Ivl} (z : P.Roots p)

theorem isCompact_deg : IsCompact {w : Weil p | deg w = 0} := by
  have c : IsClosed {g : PadicAbsoluteGaloisGroup₂ p | Inert g} := by
    simp only [Inert, Set.setOf_forall]
    exact isClosed_biInter fun t _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) t)
  have := isCompact_iff_compactSpace.1 c.isCompact
  convert isCompact_range (f := fun g : {g : PadicAbsoluteGaloisGroup₂ p | Inert g} => Inert.weil g.2) ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  refine Set.ext fun w => ⟨fun (h : deg w = 0) => ⟨⟨gal w, fun t ht => ?_⟩, Subtype.ext (Prod.ext rfl h.symm)⟩, by rintro ⟨_, rfl⟩; rfl⟩
  obtain ⟨x, a, b⟩ := exists_untilt_per ht
  have e := untilt_σF (gal w) x
  rw [IsFractionRing.injective _ _ ((smul_algebraMap_of_deg_eq_zero h x).symm.trans (smul_eq_of_mem_fbar_of_deg_zero h (algebraMap_mem_fbar_iff.2 a)))] at e
  have e : σC (gal w) x.untilt = x.untilt := congrArg Subtype.val e.symm
  rw [b, σC_coe] at e
  exact (algebraMap (Qp p) ℂ_[p]).injective e

theorem continuous_cyc : Continuous (cyc (p := p)) := (cyclotomicCharacter.continuous p ℚ_[p] (Qp p)).comp gal.continuous

theorem isCompact_cycKer : IsCompact (cycKer p : Set (Weil p)) := isCompact_deg.inter_right (isClosed_eq continuous_cyc continuous_const)

instance : CompactSpace (cycKer p) := isCompact_iff_compactSpace.1 isCompact_cycKer

variable (p) in
def reps : Set ℚ_[p] := {x | ∃ k i : ℕ, i < p ^ k ∧ x = i / p ^ k}

theorem reps_of_norm {x : ℚ_[p]} (h : x ∈ reps p) {n : ℕ} (b : ‖x‖ ≤ p ^ n) : ∃ i < p ^ n, x = (i : ℕ) / p ^ n := by
  obtain ⟨k, i, lt, e⟩ := h
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have := p_pos (p := p)
  rw [eq_div_iff (pow_ne_zero _ p0)] at e
  obtain ⟨j, hj⟩ : p ^ k ∣ i * p ^ n := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd]
    push_cast
    simp only [← e, norm_mul, norm_pow, Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
    grw [b]; apply le_of_eq; field_simp
  refine ⟨j, Nat.lt_of_mul_lt_mul_left (hj ▸ Nat.mul_lt_mul_of_pos_right lt (pow_pos hp.out.pos n)), ?_⟩
  have : (i : ℚ_[p]) * p ^ n = p ^ k * j := by exact_mod_cast hj
  rw [eq_div_iff (pow_ne_zero _ p0), ← mul_right_inj' (pow_ne_zero k p0), ← this, ← e]; ring

theorem reps_finite (M : ℝ) : {x : reps p | ‖x.1‖ ≤ M}.Finite := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (one_lt_p (p := p))
  exact (((Set.finite_Iio (p ^ n)).image fun i : ℕ => (i / p ^ n : ℚ_[p])).preimage Subtype.val_injective.injOn).subset fun x h =>
    (reps_of_norm x.2 (le_trans h hn.le)).imp fun _ h => ⟨h.1, h.2.symm⟩

theorem reps_dense (a : ℚ_[p]) {ε : ℝ} (e0 : 0 < ε) : ∃ x ∈ reps p, ∃ n : ℕ, ‖a - x - n‖ < ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖a‖ (one_lt_p (p := p))
  have p0 : (p : ℚ_[p]) ^ k ≠ 0 := NeZero.ne _
  obtain ⟨i, hi⟩ := PadicInt.denseRange_natCast.exists_dist_lt (α := ℤ_[p]) ⟨p ^ k * a, by simpa using inv_mul_le_one_of_le₀ hk.le (by positivity)⟩
    (mul_pos (norm_pos_iff.2 p0) e0)
  refine ⟨_, ⟨k, i % p ^ k, Nat.mod_lt _ (pow_pos hp.out.pos k), rfl⟩, i / p ^ k, lt_of_mul_lt_mul_left (lt_of_eq_of_lt ?_ hi) (norm_nonneg _)⟩
  refine Eq.trans ?_ (dist_eq_norm (p ^ k * a) (i : ℚ_[p])).symm
  rw [← norm_mul, sub_sub, mul_sub, mul_add, mul_div_cancel₀ _ p0]
  congr 2; exact_mod_cast Nat.mod_add_div i (p ^ k)

irreducible_def pi : Cfl p := zeta z 1 - 1

@[simp] theorem norm_pi : ‖pi z‖ = rho p := by simp [pi_def, norm_zeta_sub_one]
theorem pi_ne : pi z ≠ 0 := norm_pos_iff.1 (by simpa using rho_pos)

theorem norm_zeta_le {a : ℚ_[p]} {d : ℝ} (h : ‖a‖ ≤ d) : ‖zeta z a - 1‖ ≤ rho p ^ d⁻¹ := by
  have := rho_pos (p := p)
  obtain rfl | a0 := eq_or_ne a 0
  · simp; positivity
  rw [norm_zeta_sub_one z a0]
  exact Real.rpow_le_rpow_of_exponent_ge this rho_lt.le (inv_anti₀ (norm_pos_iff.2 a0) h)

theorem tendsto_zeta : Tendsto (fun a => zeta z a - 1) (𝓝 0) (𝓝 0) := Metric.tendsto_nhds_nhds.2 fun ε e0 => by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 (rho_lt (p := p))
  simp only [dist_zero_right]
  refine ⟨((n + 1 : ℕ) : ℝ)⁻¹, by positivity, fun a h => ((norm_zeta_le z h.le).trans ?_).trans_lt hn⟩
  rw [inv_inv, Real.rpow_natCast]
  exact pow_le_pow_of_le_one rho_pos.le rho_lt.le n.le_succ

variable (p) in
def cst (J : Ivl) : ℝ := (rho p)⁻¹ ^ (p : ℝ) ^ J.snd

theorem one_lt_rho_inv : 1 < (rho p)⁻¹ := (one_lt_inv₀ rho_pos).2 rho_lt
variable (p J) in
theorem one_lt_cst : 1 < cst p J := Real.one_lt_rpow one_lt_rho_inv (rad_pos _)

theorem gw_le_cst_of_norm_le {y : Cfl p} (h : ‖y‖ ≤ (rho p)⁻¹) : gw J y ≤ cst p J := by
  obtain ⟨z⟩ := P.Disc.nonempty_roots (p := p)
  refine (gaussWeight_mono (y := (pi z)⁻¹) (by simpa)).trans ?_
  rw [gw_eq_of_one_le_norm (by simpa using one_lt_rho_inv.le), norm_inv, norm_pi, cst]

theorem decay (h : Inner J J') {ε : ℝ} (e0 : 0 < ε) : ∀ᶠ m : ℤ in cofinite, gw J (pi z ^ m) ≤ gw J' (pi z ^ m) * ε := by
  have k {r a b : ℝ} (r0 : 0 < r) (h : r ^ a < r ^ b) : ∀ᶠ m : ℕ in atTop, (r ^ m) ^ a ≤ (r ^ m) ^ b * ε := by
    filter_upwards [(isLittleO_pow_pow_of_lt_left (by positivity) h).def e0] with m hm
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.rpow_pow_comm r0.le, Real.rpow_pow_comm r0.le, mul_comm] at hm
  rw [Int.cofinite_eq, eventually_sup, ← map_neg_atTop, ← Nat.map_cast_int_atTop]
  simp only [eventually_map]
  constructor
  · filter_upwards [k (inv_pos.2 rho_pos) (Real.rpow_lt_rpow_of_exponent_lt (one_lt_rho_inv (p := p)) (Real.rpow_lt_rpow_of_exponent_lt (one_lt_p (p := p)) h.2))] with m hm
    have e : ‖pi z ^ (-m : ℤ)‖ = (rho p)⁻¹ ^ m := by simp
    have := (one_le_pow₀ one_lt_rho_inv.le).trans e.ge
    rwa [gw_eq_of_one_le_norm this, gw_eq_of_one_le_norm this, e]
  · filter_upwards [k rho_pos (Real.rpow_lt_rpow_of_exponent_gt (rho_pos (p := p)) rho_lt (Real.rpow_lt_rpow_of_exponent_lt (one_lt_p (p := p)) h.1))] with m hm
    have e : ‖pi z ^ (m : ℤ)‖ = rho p ^ m := by simp
    have := e.le.trans (pow_le_one₀ rho_pos.le rho_lt.le)
    rwa [gw_eq_of_norm_le_one this, gw_eq_of_norm_le_one this, e]

variable {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R] {η c : ℝ}

theorem norm_teichmuller_le_one {y : Cfl p} (h : ‖y‖ ≤ 1) : ‖tch R J y‖ ≤ 1 := (norm_teichmuller_le_gw y).trans ((gaussWeight_mono (y := 1) (by simpa)).trans_eq gw_one_eq_one)

theorem carry_pow {a : BoundedDigitWittVectors p} (h : a ∈ fil 1) (n : ℕ) : ‖wb R J a ^ n - tch R J (red a ^ n)‖ ≤ ‖(p : R)‖ := by
  obtain ⟨b, e⟩ := mem_fil.1 h
  simpa using carry (R := R) (J := J) (y := 1) (z := a ^ n) (mem_fil.2 ⟨b ^ n, by simp [← e]⟩)

variable (J) in
theorem near_line (e0 : 0 < η) (ep : ‖(p : R)‖ ≤ η) (a : ℚ_[p]) :
    ∃ (x : reps p) (y : ℚ_[p]) (n : ℕ), a = x + y ∧ ‖y‖ ≤ 1 ∧ ‖tch R J (zeta z y) - (1 + tch R J (pi z)) ^ n‖ ≤ η := by
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 ((((continuous_gaussWeight (J := J)).tendsto' 0 0 gaussWeight_zero).comp (tendsto_zeta z)).eventually (ge_mem_nhds e0))
  obtain ⟨x, hx, n, h⟩ := reps_dense a (lt_min d0 one_pos)
  rw [lt_min_iff] at h
  refine ⟨⟨x, hx⟩, a - x, n, by simp, by simpa using tri (z := 0) _ h.2.le (by simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] n),
    tri (tch R J (zeta z n)) ((norm_teichmuller_sub_le _ _).trans (max_le (le_trans (gaussWeight_mono ?_) (hd (y := a - x - n) (by simpa using h.1))) (by simpa [gw]))) ?_⟩
  · rw [← one_mul ‖_ - (1 : Cfl p)‖, ← norm_zeta z n, ← norm_mul, mul_sub_one, ← AddChar.map_add_eq_mul, add_sub_cancel]
  · have := carry_pow (R := R) (J := J) (add_mem (teichmuller_mem_fil_of_norm_le le_rfl) (teichmuller_mem_fil_of_norm_le (x' := pi z) (by simpa using rho_lt.le))) n
    rw [map_add, map_add, wb_teichmuller, wb_teichmuller, red_teichmuller₂, red_teichmuller₂, map_one, norm_sub_rev, show 1 + pi z = zeta z 1 by simp [pi_def], zeta_pow, mul_one] at this
    exact this.trans ep

theorem poly_ind {P : Ann p R J → Prop} (add : ∀ a b, P a → P b → P (a + b)) (h : ∀ m : ℤ, P (tch R J (pi z ^ m))) (m : ℤ) (n : ℕ) :
    P (tch R J (pi z ^ m) * (1 + tch R J (pi z)) ^ n) := by
  induction n generalizing m with
  | zero => simpa using h m
  | succ n ih => convert add _ _ (ih m) (ih (m + 1)) using 1; rw [zpow_add_one₀ (pi_ne z), map_mul]; ring

variable (R J) in
def line (i : reps p × ℤ) : Ann p R J := tch R J (pi z ^ i.2) * tch R J (zeta z i.1)

theorem zeta_fixed {g : Weil p} (h : g ∈ cycKer p) (a : ℚ_[p]) : g • zeta z a = zeta z a := by simp [smul_zeta z h.1, (mem_cycKer.1 h).2]

theorem pi_fixed {g : Weil p} (h : g ∈ cycKer p) (m : ℤ) : g • pi z ^ m = pi z ^ m :=
  (map_zpow₀ (MulSemiringAction.toRingHom _ (Cfl p) g) _ m).trans (by simp [pi_def, smul_sub, zeta_fixed z h])

theorem line_fixed (i) : ∀ g ∈ cycKer p, ia g (line J z R i) = line J z R i := fun g h => by
  simp only [line, map_mul, annulusAction_teichmuller h.1, pi_fixed z h, zeta_fixed z h]

theorem binom {A : Type} [CommRing A] (x : A) {n Q : ℕ} (h : n < Q) : ∑ j ∈ Finset.range Q, n.choose j • (x - 1) ^ j = x ^ n := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt h)) fun j _ k => by rw [Nat.choose_eq_zero_of_lt (by simpa using k), zero_smul]]
  simpa [mul_comm] using (add_pow (x - 1) 1 n).symm

theorem taylor_coef {A B ι : Type} [NormedCommRing A] [IsUltrametricDist A] [CommRing B] [Algebra A B] (s : Finset ι) (N : ι → ℕ) (m : ι → ℤ) {Q : ℕ}
    (lt : ∀ i ∈ s, N i < Q) (c : ι → A) {k : ι} (hk : k ∈ s) (inj : ∀ i ∈ s, N k = N i → m i = m k → i = k) (u : ℤ → B) (x : B) :
    ∃ d : ℕ × ℤ → A, (∃ j < Q, ‖c k‖ ≤ ‖d (j, m k)‖) ∧
      ∑ j ∈ Finset.range Q ×ˢ s.image m, d j • (u j.2 * (x - 1) ^ j.1) = ∑ i ∈ s, c i • (u (m i) * x ^ N i) := by
  let d (j : ℕ × ℤ) := ∑ i ∈ s, (N i).choose j.1 • if m i = j.2 then c i else 0
  refine ⟨d, ?_, ?_⟩
  · obtain ⟨j, a, b⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨_, Finset.mem_range.2 (lt k hk)⟩
      fun j => ((Polynomial.X - 1 : Polynomial ℤ) ^ j).coeff (N k) • d (j, m k)
    refine ⟨j, Finset.mem_range.1 a, le_trans (le_of_eq (congrArg _ ?_)) (b.trans (IsUltrametricDist.norm_zsmul_le _ _))⟩
    simp only [d, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_congr (g := fun i => (Polynomial.X ^ N i : Polynomial ℤ).coeff (N k) • if m i = m k then c i else 0) rfl,
      Finset.sum_eq_single_of_mem k hk]
    · simp
    · intro i hi ne; have := inj i hi; simp; tauto
    · intro i hi
      rw [← binom _ (lt i hi), Polynomial.finsetSum_coeff, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_smul, smul_assoc, smul_comm]
  · simp only [d, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← binom x (lt i hi), Finset.mul_sum, Finset.smul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem m hi) fun _ _ h => by simp [h.symm]]
    simp [Algebra.smul_def]; ring

theorem orth_circle {s : ℝ} (h : ‖(p : R)‖ < rho p ^ (p : ℝ) ^ s) (c : reps p × ℤ →₀ R) (i) :
    ‖c i‖ * (‖pi z ^ i.2‖ ^ (p : ℝ) ^ s * rho p ^ (p : ℝ) ^ s) ≤ ‖c.sum fun i a => a • line (.pure s) z R i‖ := by
  have := hR.ultra
  have r0 := rho_pos (p := p)
  by_cases hi : c i = 0
  · simp [hi]
  have hi := Finsupp.mem_support_iff.2 hi
  obtain ⟨k, hk⟩ := (c.support.eventually_all.2 fun i _ => (tendsto_pow_atTop_atTop_of_one_lt (one_lt_p (p := p))).eventually_ge_atTop ‖i.1.1‖).exists
  choose! N N1 N2 using fun i hi => reps_of_norm i.1.2 (hk i hi)
  obtain ⟨t, t1, t2, t3⟩ : ∃ t : Cfl p, ‖t‖ = 1 ∧ ‖t - 1‖ ^ p ^ k = rho p ∧ ∀ n : ℕ, t ^ n = zeta z (n / p ^ k) :=
    ⟨zeta z (p ^ k)⁻¹, norm_zeta .., by
      rw [← norm_pow, sub_pow_char_pow, zeta_pow, one_pow, Nat.cast_pow, mul_inv_cancel₀ (NeZero.ne _), ← pi_def, norm_pi], zeta_pow z _⟩
  have u1 : ‖t - 1‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ k))).1 (t2.trans_lt rho_lt)
  have lo {j : ℕ} (h : j ≤ p ^ k) : rho p ≤ ‖t - 1‖ ^ j := t2.ge.trans (pow_le_pow_of_le_one (norm_nonneg _) u1.le h)
  have u0 : 0 < ‖t - 1‖ := r0.trans_le ((lo NeZero.one_le).trans_eq (pow_one _))
  have lo' (m : ℤ) {j : ℕ} (h : j < p ^ k) : ‖pi z ^ m‖ ^ (p : ℝ) ^ s * rho p ^ (p : ℝ) ^ s ≤ ‖pi z ^ m * (t - 1) ^ j‖ ^ (p : ℝ) ^ s := by
    rw [norm_mul, norm_pow, Real.mul_rpow (by positivity) (by positivity)]; gcongr; exact lo h.le
  obtain ⟨d, ⟨j, j1, j2⟩, e⟩ := taylor_coef c.support N Prod.snd N1 c hi
    (fun j hj a b => Prod.ext (Subtype.ext (by rw [N2 j hj, N2 i hi, a])) b) (fun m => tch R (.pure s) (pi z ^ m)) (tch R _ t)
  rw [Finsupp.sum, ← e.trans (Finset.sum_congr (g := fun i => c i • line (.pure s) z R i) rfl fun i hi => by rw [← map_pow, t3, ← N2 i hi, line])]
  grw [j2, lo' _ j1]
  refine orthogonal _ (fun j : ℕ × ℤ => pi z ^ j.2 * (t - 1) ^ j.1) _ ?_ (fun j hj => ?_) d
    (Finset.mk_mem_product (Finset.mem_range.2 j1) (Finset.mem_image_of_mem _ hi))
  · rintro ⟨a, m⟩ ha ⟨b, n⟩ hb e
    have ha : a < p ^ k := Finset.mem_range.1 (Finset.mem_product.1 ha).1
    have hb : b < p ^ k := Finset.mem_range.1 (Finset.mem_product.1 hb).1
    simp only [norm_mul, norm_pow, norm_zpow, norm_pi, ← t2] at e
    generalize p ^ k = Q at e ha hb
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ u0.ne', zpow_right_inj₀ u0 u1.ne] at e
    clear * - e ha hb
    obtain rfl : m = n := by nlinarith
    simpa using e
  · refine lt_of_lt_of_le ?_ (lo' _ (Finset.mem_range.1 (Finset.mem_product.1 hj).1))
    rw [map_mul, ← mul_sub, norm_teichmuller_mul]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ h) (by rw [norm_zpow, norm_pi]; positivity)
    simpa using carry_pow (R := R) (J := .pure s) (sub_mem (teichmuller_mem_fil_of_norm_le (t1.trans norm_one.symm).le) (teichmuller_mem_fil_of_norm_le le_rfl)) j.1

theorem res_line (h : J' ≤ J) (i) : res h (line J z R i) = line J' z R i := by simp only [line, map_mul, res_annulusTeichmuller]

theorem orth (h : ‖(p : R)‖ * cst p J < 1) : Orth R (line J z R) (fun i => gw J (pi z ^ i.2)) (cst p J) := by
  have c0 := one_pos.trans (one_lt_cst p J)
  refine ⟨fun i => gaussWeight_pos (norm_pos_iff.2 (zpow_ne_zero _ (pi_ne z))), c0.le, fun c i => (mul_gaussWeight_le_iff (norm_nonneg _)).2 fun s hs => ?_⟩
  have k : 1 / cst p J ≤ rho p ^ (p : ℝ) ^ s := by
    rw [cst, Real.inv_rpow rho_pos.le, one_div, inv_inv]
    exact Real.rpow_le_rpow_of_exponent_ge rho_pos rho_lt.le (rad_le hs.2)
  have a : ‖res (pure_le hs) (c.sum fun i a => a • line J z R i)‖ ≤ _ := norm_mor_le ..
  simp only [map_finsuppSum, map_smul, res_line] at a
  grw [← a, ← orth_circle z (((lt_div_iff₀ c0).2 h).trans_le k) c i, ← k]
  apply le_of_eq; field_simp

theorem mem_clSpan (h : ‖(p : R)‖ * cst p J < 1) {x : Ann p R J} (hx : ∀ g ∈ cycKer p, ia g x = x) : x ∈ clSpan R (line J z R) := by
  have c0 := one_pos.trans (one_lt_cst p J)
  have r0 := rho_pos (p := p)
  obtain ⟨η, ep, e1⟩ := exists_between ((lt_div_iff₀ c0).2 h)
  have e0 := (norm_nonneg _).trans_lt ep
  set S := Submodule.span R (Set.range (line J z R))
  refine mem_closure_of_fixed le_rfl S (fun s hs g hg => LinearMap.eqOn_span (f := (ia g).toLinearMap) (g := .id)
    (Set.forall_mem_range.2 fun i => line_fixed z i g hg) hs) ((lt_div_iff₀ c0).1 e1) (fun y hy => ?_) hx
  obtain rfl | y0 := eq_or_ne y 0
  · exact ⟨0, by simp⟩
  obtain ⟨m, m1, m2⟩ : ∃ m : ℤ, ‖y‖ ≤ ‖pi z ^ m‖ ∧ ‖pi z ^ m / y‖ ≤ (rho p)⁻¹ := by
    obtain ⟨m, a, b⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 y0) (one_lt_rho_inv (p := p))
    use -(m + 1)
    rw [norm_div, norm_zpow, norm_pi, ← inv_zpow', div_le_iff₀' (norm_pos_iff.2 y0)]
    exact ⟨b, by rw [zpow_add_one₀ (by positivity)]; gcongr⟩
  let G (u : Cfl p) := ‖u‖ ≤ ‖(1 : Cfl p)‖ ∧ ∃ s, tch R J (pi z ^ m) * s ∈ S ∧ ‖tch R J u - s‖ ≤ η
  have g0 : G 0 := ⟨by simp, 0, by simp, by simp [e0.le]⟩
  have sub {u v} : G u → G v → G (u - v) := fun ⟨a, s, b, c⟩ ⟨a', s', b', c'⟩ =>
    ⟨(norm_sub_le_max_ultrametric₃ _ _).trans (max_le a a'), s - s', by rw [mul_sub]; exact sub_mem b b',
      tri _ ((norm_sub_rev _ _).trans_le ((carry_sub a a').trans (by simpa using ep.le)))
        (by rw [sub_sub_sub_comm]; exact (norm_sub_le_max_ultrametric₃ _ _).trans (max_le c c'))⟩
  obtain ⟨d, d0, hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (((continuous_gaussWeight (p := p) (J := J)).tendsto' 0 0 gaussWeight_zero).eventually (ge_mem_nhds e0))
  obtain ⟨u, u1, u2⟩ := approx_zeta z (x := y / pi z ^ m) (fun g hg => by rw [smul_div₀', hy g hg, pi_fixed z hg])
    (by rw [norm_div]; exact div_le_one_of_le₀ m1 (norm_nonneg _)) d0
  obtain ⟨a, s, b, c⟩ : G u := by
    clear u2
    induction u1 using AddSubgroup.closure_induction with
    | zero => exact g0
    | neg _ _ a => simpa using sub g0 a
    | add _ _ _ _ a b => simpa using sub a (sub g0 b)
    | mem _ h =>
      obtain ⟨c, hc, a, rfl⟩ := h
      obtain ⟨r, r1, r2⟩ := exists_teichmuller_eq_algebraMap R hc
      obtain ⟨x, y, n, rfl, -, k⟩ := near_line J z e0 ep.le a
      refine ⟨by simpa using norm_per_le (p := p) hc, r • ((1 + tch R J (pi z)) ^ n * tch R J (zeta z x)), ?_, ?_⟩
      · rw [mul_smul_comm, ← mul_assoc]
        exact S.smul_mem _ (poly_ind z (P := fun a => a * tch R J (zeta z x) ∈ S) (fun _ _ a b => by rw [add_mul]; exact add_mem a b)
          (fun m => Submodule.subset_span ⟨(x, m), rfl⟩) m n)
      · convert norm_mul_le_of_le ((norm_algebraMap_le r).trans r1) (norm_mul_le_of_le k (norm_teichmuller_le_one (norm_zeta z x).le)) using 1
        · simp only [AddChar.map_add_eq_mul, map_mul, r2, Algebra.smul_def]; congr 1; ring
        · ring
  have k := tri _ ((norm_teichmuller_sub_le _ _).trans (max_le (hd (mem_closedBall_zero_iff.2 u2)) (by grw [gaussWeight_mono a]; simpa using ep.le))) c
  have k := norm_mul_le_of_le (norm_teichmuller_le_gw (pi z ^ m)) k
  rw [mul_sub, ← map_mul, mul_div_cancel₀ _ (zpow_ne_zero _ (pi_ne z))] at k
  refine ⟨_, b, k.trans ?_⟩
  have := gaussWeight_nonneg₂ (J := J) y
  grw [← div_mul_cancel₀ (pi z ^ m) y0, gw_mul_le_mul, gw_le_cst_of_norm_le m2]; apply le_of_eq; ring

end ArtinSoluble.L.Blk.Tate
