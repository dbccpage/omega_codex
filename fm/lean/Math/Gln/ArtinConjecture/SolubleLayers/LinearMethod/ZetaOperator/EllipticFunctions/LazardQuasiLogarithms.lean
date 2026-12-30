import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.HondaDisc
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.BoundedSeries
noncomputable section
open Filter Topology PowerSeries Finset
namespace ArtinSoluble.L.Op.EllipticFunctions.LazardHondaQuasiLogarithm
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {s : Bool} {G H : ℂ_[p]⟦X⟧} {B ρ : ℝ} {u v : ℂ_[p]}

theorem norm_add_le_of_le_bound (h : ‖u‖ ≤ B) (k : ‖v‖ ≤ B) : ‖u + v‖ ≤ B := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

theorem norm_sub_le_of_le_bound (h : ‖u‖ ≤ B) (k : ‖v‖ ≤ B) : ‖u - v‖ ≤ B := sub_eq_add_neg u v ▸ norm_add_le_of_le_bound h (by rwa [norm_neg])

theorem norm_natCast_eq_padic (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']

theorem np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [norm_natCast_eq_padic, Padic.norm_p]

theorem norm_prime_lt_one₈ : ‖(p : ℂ_[p])‖ < 1 := norm_natCast_eq_padic (p := p) p ▸ Padic.norm_p_lt_one

theorem p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem norm_natCast_eq_pow_factorization {n : ℕ} (h : n ≠ 0) : ‖(n : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ n.factorization p := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, norm_mul, norm_natCast_eq_padic (_ / _), Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_ordCompl Fact.out h), mul_one,
    Nat.cast_pow, norm_pow]

theorem one_le {n : ℕ} (h : n ≠ 0) : 1 ≤ ‖(n : ℂ_[p])‖ * n := by
  have := (Fact.out : p.Prime).pos
  rw [norm_natCast_eq_pow_factorization h, np, inv_pow, one_le_inv_mul₀ (by positivity)]
  exact_mod_cast Nat.ordProj_le p h

theorem convergent_sub₂ (h : Conv G) (k : Conv H) : Conv (G - H) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem eval_series_sub (h : Conv G) (k : Conv H) (hu : ‖u‖ < 1) : ev (G - H) u = ev G u - ev H u := by
  rw [eq_sub_iff_add_eq, ← ev_add (convergent_sub₂ h k) k hu, sub_add_cancel]

theorem monomial_le_one_of_norm_le (n : ℕ) (h : ‖v‖ ≤ 1) : SeriesBoundedBy (monomial n v) 1 := fun m => by rw [coeff_monomial]; split_ifs <;> simp [h]

theorem eval_series_monomial (n : ℕ) : ev (monomial n v) u = v * u ^ n := by simp [ev, coeff_monomial]

theorem norm_levelPoint_lt_one (x : 𝔈.X) : ‖lev 𝔈 s x‖ < 1 := (range_lev 𝔈 s).le ⟨x, rfl⟩

theorem cLg (m i : ℕ) : coeff (p ^ (m + 2 * i)) (HondaQuasiLog₂ p m) = ((p : ℂ_[p]) ^ i)⁻¹ := by
  have h : ∃ j, p ^ (m + 2 * i) = p ^ (m + 2 * j) := ⟨i, rfl⟩
  have := Nat.pow_right_injective (Fact.out : p.Prime).two_le h.choose_spec
  rw [HondaQuasiLog₂, coeff_mk, dif_pos h, show h.choose = i by omega]

theorem coeff_hondaLog_eq_zero {m d : ℕ} (h : ∀ i, d ≠ p ^ (m + 2 * i)) : coeff d (HondaQuasiLog₂ p m) = 0 := by simp [HondaQuasiLog₂, h]

theorem diff_le (h : Conv G) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (b : ∀ n j, ‖coeff n G * n.choose (j + 1)‖ * ‖u - v‖ ^ (j + 1) ≤ B) :
    ‖ev G u - ev G v‖ ≤ B := by
  have B0 : 0 ≤ B := le_trans (by positivity) (b 0 0)
  rw [← ((h.hasSum hu).sub (h.hasSum hv)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
  rw [← mul_sub, ← sub_add_cancel u v, add_pow, sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, add_sub_cancel_right, mul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg B0 fun j _ => le_trans ?_ (b n j)
  simp only [norm_mul, norm_pow]
  grw [pow_le_one₀ (norm_nonneg v) hv.le]
  exact le_of_eq (by ring)

theorem lev_near (x y : 𝔈.X) : ‖lev 𝔈 s (x + y) - lev 𝔈 s x‖ ≤ ‖lev 𝔈 s y‖ := by
  obtain ⟨h, l, -, e⟩ := exists_law 𝔈 s (a := 1) norm_one.le (monomial_le_one_of_norm_le 0 (norm_levelPoint_lt_one (s := s) x).le) (monomial_le_one_of_norm_le 1 norm_one.le)
    (by simpa using norm_levelPoint_lt_one x) (by simp [← coeff_zero_eq_constantCoeff_apply, coeff_monomial])
  have e (y) := e x y _ (norm_levelPoint_lt_one (s := s) y) (by rw [eval_series_monomial]; simp) (by rw [eval_series_monomial]; simp)
  have e0 := e 0
  simp only [one_smul, add_zero, lev_zero] at e e0
  rw [e, e0]
  refine diff_le l.conv (norm_levelPoint_lt_one y) (by simp) fun n j => ?_
  grw [norm_mul, l n, IsUltrametricDist.norm_natCast_le_one, sub_zero, pow_succ, pow_le_one₀ (norm_nonneg _) (norm_levelPoint_lt_one y).le]
  simp

variable (𝔈 s) in
def dd (G : ℂ_[p]⟦X⟧) (x y : 𝔈.X) : ℂ_[p] := ev G (lev 𝔈 s (x + y)) - ev G (lev 𝔈 s x) - ev G (lev 𝔈 s y)

theorem torsion_norm_dd_le_of_bound_on_multiples (h : Bdd (CompatibilityTheory.PowerSeries.derivative ℂ_[p] G)) (y : 𝔈.X) (b : ∀ a : Q2 p, ‖dd 𝔈 s G (a • 𝔈.ξ s) y‖ ≤ B) (x) : ‖dd 𝔈 s G x y‖ ≤ B := by
  obtain ⟨A, hA⟩ := h
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have c := conv_derivative.1 hA.conv
  obtain ⟨H, cH, e⟩ : ∃ H, Conv H ∧ ∀ x, ev H (lev 𝔈 s x) = dd 𝔈 s G x y := by
    obtain ⟨H, cH, e⟩ := exists_affine 𝔈 s c (a := 1) norm_one.le y
    have c1 := (monomial_le_one_of_norm_le (p := p) 0 norm_one.le).conv.smul (ev G (lev 𝔈 s y))
    refine ⟨_, convergent_sub₂ (convergent_sub₂ cH c) c1, fun x => ?_⟩
    rw [eval_series_sub (convergent_sub₂ cH c) c1 (norm_levelPoint_lt_one x), eval_series_sub cH c (norm_levelPoint_lt_one x), ev_smul, eval_series_monomial]
    simpa [dd] using e x 0
  obtain ⟨M, hM⟩ := (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg _) (norm_levelPoint_lt_one (s := s) y)).bddAbove_range
  have : Bdd H := ⟨max (A * M) ‖ev G (lev 𝔈 s y)‖, cH.le_iff.2 fun u hu => by
    obtain ⟨x, rfl⟩ := (range_lev 𝔈 s).ge hu
    rw [e]
    refine norm_sub_le_of_le_bound (le_max_of_le_left (diff_le c (norm_levelPoint_lt_one _) (norm_levelPoint_lt_one _) fun n j => ?_)) (le_max_right _ _)
    have : ‖coeff n G * n.choose (j + 1) * (j + 1 : ℕ)‖ ≤ A := by
      cases n with
      | zero => simpa
      | succ n =>
        rw [mul_assoc, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul, ← mul_assoc, norm_mul]
        grw [IsUltrametricDist.norm_natCast_le_one]
        simpa [coeff_derivative] using hA n
    refine (le_mul_of_one_le_right (by positivity) (one_le (p := p) j.succ_ne_zero)).trans ?_
    refine le_trans ?_ (mul_le_mul this (hM ⟨j + 1, rfl⟩) (by positivity) A0)
    grw [lev_near]
    exact le_of_eq (by simp only [norm_mul, Nat.succ_eq_add_one]; ring)⟩
  exact e x ▸ cH.le_iff.1 (this.le_of_tor 𝔈 s fun a => (e _).symm ▸ b a) _ (norm_levelPoint_lt_one x)

theorem lowest (c : Conv G) (b : ∀ x y, ‖dd 𝔈 s G x y‖ ≤ B) {n j : ℕ} (l : ∀ d < n, ‖coeff d G‖ ≤ B) (j0 : j ≠ 0) (jn : j ≠ n) :
    ‖coeff n G * n.choose j‖ ≤ B := by
  have B0 := (norm_nonneg _).trans (b 0 0)
  have key (θ : ℂ_[p]) (hθ : ‖θ‖ < 1) : ‖coeff n G * ((1 + θ) ^ n - 1 - θ ^ n)‖ ≤ B := by
    have z (v : ℂ_[p]) : constantCoeff (monomial 1 v) = 0 := by simp [← coeff_zero_eq_constantCoeff_apply, coeff_monomial]
    obtain ⟨h, lh, h1, e⟩ := exists_law 𝔈 s (a := 1) norm_one.le (monomial_le_one_of_norm_le 1 norm_one.le) (monomial_le_one_of_norm_le 1 hθ.le) (by simp [z]) (by simp [z])
    simp only [eval_series_monomial, one_smul, pow_one, one_mul] at e
    have h0 : constantCoeff h = 0 := by
      have := e 0 0 0 (by simp) (lev_zero _ _) (by simp [lev_zero])
      rw [add_zero, lev_zero, ev, tsum_eq_single 0 (by simp +contextual)] at this
      simpa using this.symm
    have sb (G h : ℂ_[p]⟦X⟧) (h0 : constantCoeff h = 0) (n) :
        coeff n (G.subst h) = ∑ d ∈ range n, coeff d G * coeff n (h ^ d) + coeff n G * coeff 1 h ^ n := by
      rw [← Ser.sb_eq_subst₂ h0, Ser.coeff_substitution, h0, map_zero, sub_zero, sum_range_succ]
      obtain ⟨h, rfl⟩ := X_dvd_iff.2 h0
      congr 2
      simp [mul_pow, coeff_X_pow_mul']
    have main (G : ℂ_[p]⟦X⟧) (B) (n) (c : Conv G) (b : ∀ x y, ‖dd 𝔈 s G x y‖ ≤ B) (l : ∀ d < n, ‖coeff d G‖ ≤ B) :
        ‖coeff n G * (coeff 1 h ^ n - 1 - θ ^ n)‖ ≤ B := by
      obtain ⟨G₁, c₁, s₁, e₁⟩ := c.exists_comp lh h1
      obtain ⟨G₂, c₂, s₂, e₂⟩ := c.exists_comp (monomial_le_one_of_norm_le 1 hθ.le) (by simp [z])
      have : SeriesBoundedBy (G₁ - G - G₂) B := (convergent_sub₂ (convergent_sub₂ c₁ c) c₂).le_iff.2 fun u hu => by
        obtain ⟨x, hx⟩ := (range_lev 𝔈 s).ge hu
        obtain ⟨y, hy⟩ := (range_lev 𝔈 s).ge (show ‖θ * u‖ < 1 by rw [norm_mul]; nlinarith [norm_nonneg u])
        rw [eval_series_sub (convergent_sub₂ c₁ c) c₂ hu, eval_series_sub c₁ c hu, e₁ u hu, e₂ u hu, eval_series_monomial, pow_one, ← e x y u hu hx hy, ← hy, ← hx]
        exact b x y
      have sm (h : ℂ_[p]⟦X⟧) (lh : SeriesBoundedBy h 1) : ‖∑ d ∈ range n, coeff d G * coeff n (h ^ d)‖ ≤ B :=
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (b 0 0)) fun d hd =>
          (norm_mul_le_of_le (l d (mem_range.1 hd)) ((Ser.IntegralSeries₂ ℂ_[p]).pow_mem (x := h) lh d n)).trans (mul_one _).le
      convert norm_add_le_of_le_bound (norm_sub_le_of_le_bound (this n) (sm h lh)) (sm _ (monomial_le_one_of_norm_le 1 hθ.le)) using 2
      rw [map_sub, map_sub, s₁ h0, s₂ (z θ), sb _ _ h0, sb _ _ (z θ), coeff_monomial_same]
      ring
    have : coeff 1 h = 1 + θ := by
      have := main (HondaQuasiLog₂ p 0) 0 1 (converges_hondaLog 0) (by simp [dd, (lev_spec 𝔈 s _).2]) fun d hd => by
        rw [coeff_hondaLog_eq_zero fun i => (hd.trans_le (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).ne, norm_zero]
      rw [show coeff 1 (HondaQuasiLog₂ p 0) = 1 by simpa using cLg (p := p) 0 0, norm_le_zero_iff] at this
      linear_combination this
    exact this ▸ main G B n c b l
  let P : Polynomial ℂ_[p] := .C (coeff n G) * ((1 + .X) ^ n - 1 - .X ^ n)
  have cP : Conv (P : ℂ_[p]⟦X⟧) := fun r _ _ => tendsto_const_nhds.congr' <| (eventually_gt_atTop P.natDegree).mono fun m hm => by
    simp only [Polynomial.coeff_coe, P.coeff_eq_zero_of_natDegree_lt hm, norm_zero, zero_mul]
  have := cP.le_iff (C := B).2 (fun θ hθ => by
    simp only [ev, Polynomial.coeff_coe]
    rw [tsum_eq_sum (s := P.support) (by simp +contextual), ← Polynomial.sum_def P fun n a => a * θ ^ n, ← Polynomial.eval_eq_sum]
    simpa [P] using key θ hθ) j
  rw [Polynomial.coeff_coe] at this
  simpa [P, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one, j0, jn] using this

theorem norm_dd_Lg_le (m : Fin 2) (x y) : ‖dd 𝔈 s (HondaQuasiLog₂ p m) x y‖ ≤ ‖(p : ℂ_[p])‖ * (m : ℕ) := by
  fin_cases m
  · simp [dd, (lev_spec 𝔈 s _).2]
  · rw [np]
    convert norm_sub_le_of_le_bound (norm_sub_le_of_le_bound (norm_ev_Lg_one_sub_le 𝔈 s (x + y)) (norm_ev_Lg_one_sub_le 𝔈 s x)) (norm_ev_Lg_one_sub_le 𝔈 s y) using 1
    · simp only [dd, map_add]; ring_nf
    · simp

theorem step (c : Conv G) (b : ∀ x y, ‖dd 𝔈 s G x y‖ ≤ B) {n : ℕ} (l : ∀ d < n, ‖coeff d G‖ ≤ B) :
    ∃ (m : Fin 2) (u : ℂ_[p]), ‖u * p‖ * (m : ℕ) ≤ B ∧ ∀ d < n + 1, ‖coeff d (G - u • HondaQuasiLog₂ p m)‖ ≤ B := by
  have B0 := (norm_nonneg _).trans (b 0 0)
  have hp : p.Prime := Fact.out
  by_cases bad : ‖coeff n G‖ ≤ B
  · exact ⟨0, 0, by simpa, by simpa only [zero_smul, sub_zero, Nat.forall_lt_succ_right] using ⟨l, bad⟩⟩
  have n0 : 0 < n := Nat.pos_of_ne_zero <| by
    rintro rfl
    have := b 0 0
    rw [dd, add_zero, lev_zero, ev, tsum_eq_single 0 (by simp +contextual)] at this
    exact bad (by simpa using this)
  obtain ⟨e, rfl⟩ : ∃ e, n = p ^ e := ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat n0 fun j hj => by
    have := lowest c b l (j := j) (by grind) (by grind)
    rw [Nat.modEq_zero_iff_dvd, ← Padic.norm_natCast_lt_one_iff, ← norm_natCast_eq_padic]
    rw [norm_mul] at this
    nlinarith⟩
  have sm (he : e ≠ 0) (i : ℕ) : ‖coeff (p ^ e) G * p ^ i * p‖ ≤ B := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    have lt := Nat.pow_lt_pow_right hp.one_lt e.lt_succ_self
    have ne := pow_ne_zero e hp.ne_zero
    have := lowest c b l ne lt.ne
    rw [norm_mul, norm_natCast_eq_pow_factorization (Nat.choose_pos lt.le).ne', Nat.factorization_choose_prime_pow hp lt.le ne, Nat.factorization_pow_self hp] at this
    grw [norm_mul, norm_mul, norm_pow, pow_le_one₀ (norm_nonneg _) norm_prime_lt_one₈.le]
    simpa using this
  obtain ⟨m, i, rfl⟩ : ∃ (m : Fin 2) (i : ℕ), e = m + 2 * i := ⟨⟨e % 2, by omega⟩, e / 2, by dsimp; omega⟩
  refine ⟨m, coeff (p ^ (m + 2 * i)) G * p ^ i, ?_, Nat.forall_lt_succ_right.2 ⟨fun d hd => ?_, ?_⟩⟩
  · fin_cases m
    · simpa
    · simpa using sm (by simp) i
  · rw [map_sub, coeff_smul]
    refine norm_sub_le_of_le_bound (l d hd) ?_
    by_cases! h : ∃ j : ℕ, d = p ^ (m + 2 * j)
    · obtain ⟨j, rfl⟩ := h
      rw [Nat.pow_lt_pow_iff_right hp.one_lt] at hd
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (show j < i by omega)
      convert sm (by omega) t using 2
      generalize coeff (p ^ (m + 2 * i)) G = a
      have := p0 (p := p)
      rw [cLg, ht, smul_eq_mul]; field_simp; ring
    · simpa [coeff_hondaLog_eq_zero h]
  · simpa [cLg, hp.ne_zero]

theorem lazard_quasiLog_rank_two (c : Conv G) (b : ∀ x y, ‖dd 𝔈 s G x y‖ ≤ B) : ∃ u : Fin 2 → ℂ_[p], SeriesBoundedBy (G - ∑ m, u m • HondaQuasiLog₂ p m) B := by
  have hp : p.Prime := Fact.out
  have (n : ℕ) : ∃ (u : Fin 2 → ℂ_[p]) (H : _), H = G - ∑ m, u m • HondaQuasiLog₂ p m ∧ Conv H ∧ (∀ x y, ‖dd 𝔈 s H x y‖ ≤ B) ∧ ∀ d < n, ‖coeff d H‖ ≤ B := by
    induction n with
    | zero => exact ⟨0, G, by simp, c, b, by simp⟩
    | succ n ih =>
      obtain ⟨u, H, e, c, b, l⟩ := ih
      obtain ⟨m, v, hv, l⟩ := step c b l
      have c' := (converges_hondaLog m).smul v
      refine ⟨u + Pi.single m v, _, ?_, convergent_sub₂ c c', fun x y => ?_, l⟩
      · simp [-Fin.sum_univ_two, e, add_smul, sum_add_distrib, Pi.single_apply, sub_sub]
      · have : ‖v * dd 𝔈 s (HondaQuasiLog₂ p m) x y‖ ≤ B := by grw [norm_mul, norm_dd_Lg_le, ← mul_assoc, ← norm_mul, hv]
        convert norm_sub_le_of_le_bound (b x y) this using 2
        simp only [dd, eval_series_sub c c' (norm_levelPoint_lt_one _), ev_smul]; ring
  choose u H e _ _ l using this
  have (m : Fin 2) : CauchySeq (u · m) := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨i, hi⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_lt_one₈ (p := p))).const_mul B).eventually_lt_const
      (show _ < ε by simpa)).exists
    have cf (n) : coeff (p ^ (m + 2 * i)) (H n) = coeff (p ^ (m + 2 * i)) G - u n m * ((p : ℂ_[p]) ^ i)⁻¹ := by
      rw [e, map_sub, map_sum, Fintype.sum_eq_single m, coeff_smul, cLg, smul_eq_mul]
      intro m' hm
      rw [coeff_smul, coeff_hondaLog_eq_zero fun j h => by have := Nat.pow_right_injective hp.two_le h; omega, smul_zero]
    refine ⟨p ^ (m + 2 * i) + 1, fun a ha b hb => lt_of_le_of_lt ?_ hi⟩
    grw [← norm_sub_le_of_le_bound (l b _ hb) (l a _ ha)]
    rw [dist_eq_norm, ← norm_pow, ← norm_mul, cf, cf, sub_sub_sub_cancel_left, ← sub_mul, inv_mul_cancel_right₀ (pow_ne_zero _ p0)]
  choose v hv using fun m => cauchySeq_tendsto_of_complete (this m)
  refine ⟨v, fun d => le_of_tendsto (f := fun n => ‖coeff d (H n)‖) ?_ ((eventually_gt_atTop d).mono fun n => l n d)⟩
  simp only [e, map_sub, map_sum, coeff_smul]
  exact ((tendsto_finsetSum _ fun m _ => (hv m).smul_const _).const_sub _).norm

variable (𝔈 s) in
theorem lam_near : ∃ A, ∀ x, ‖ev (Lam 𝔈 s) (lev 𝔈 s x) - 𝔈.coord s (!s) x‖ ≤ A := by
  refine ⟨_, fun x => le_trans (le_of_eq ?_) (norm_mul_le_of_le (le_refl ‖𝔈.per s (!s) / (p : ℂ_[p]) ^ rot s‖) (norm_ev_Lg_one_sub_le 𝔈 s x))⟩
  have := p0 (p := p)
  congr 1
  simp only [Lam, ev_smul, Curve.coord]
  field_simp

theorem exists_log (h : Bdd (CompatibilityTheory.PowerSeries.derivative ℂ_[p] G)) (b : ∀ a, ‖ev G (tor 𝔈 s a)‖ ≤ B) : ∃ u, ∀ x, ‖ev G (lev 𝔈 s x) - u * 𝔈.q s x‖ ≤ B := by
  have c := conv_derivative.1 h.choose_spec.conv
  obtain ⟨u, l⟩ := lazard_quasiLog_rank_two (𝔈 := 𝔈) (s := s) (B := B) c fun x y => torsion_norm_dd_le_of_bound_on_multiples h y (fun a => by
    rw [dd, add_comm, sub_right_comm]
    exact torsion_norm_dd_le_of_bound_on_multiples h _ (fun a' => by rw [dd, ← add_smul]; exact norm_sub_le_of_le_bound (norm_sub_le_of_le_bound (b _) (b _)) (b _)) y) x
  have e (x) := l.conv.le_iff.1 l _ (norm_levelPoint_lt_one (𝔈 := 𝔈) (s := s) x)
  have c0 := (converges_hondaLog 0).smul (u 0)
  have c1 := (converges_hondaLog 1).smul (u 1)
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, eval_series_sub c (c0.add c1) (norm_levelPoint_lt_one _), ev_add c0 c1 (norm_levelPoint_lt_one _), ev_smul, (lev_spec 𝔈 s _).2] at e
  suffices u 1 = 0 from ⟨u 0, by simpa [this] using e⟩
  have (n : ℕ) : ‖u 1 * p ^ rot s * 𝔈.q (!s) (𝔈.ξ s)‖ ≤ (B + ‖u 1‖ * (p : ℝ)⁻¹) * ‖(p : ℂ_[p])‖ ^ n := by
    let a := ((p : Q2 p) ^ n)⁻¹
    grw [← norm_sub_le_of_le (norm_sub_le_of_le_bound (b a) (e (a • 𝔈.ξ s))) (norm_mul_le_of_le (le_refl ‖u 1‖) (norm_ev_Lg_one_sub_le 𝔈 s (a • 𝔈.ξ s)))]
    rw [← norm_pow, ← norm_mul]
    refine le_of_eq (congrArg _ ?_)
    have := p0 (p := p)
    simp only [tor, 𝔈.q_smul, (𝔈.q_ξ_eq_zero s s).2 rfl, show e2 (!s) a = ((p : ℂ_[p]) ^ n)⁻¹ by simp [a]]
    field_simp; ring
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_lt_one₈ (p := p))).const_mul _) this
  rw [mul_zero, norm_le_zero_iff] at this
  simpa [𝔈.q_ξ_eq_zero, (Fact.out : p.Prime).ne_zero] using this

end ArtinSoluble.L.Op.EllipticFunctions.LazardHondaQuasiLogarithm
