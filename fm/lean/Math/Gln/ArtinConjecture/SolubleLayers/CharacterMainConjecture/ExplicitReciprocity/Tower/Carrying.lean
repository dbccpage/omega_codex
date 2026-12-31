import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.PointEstimates
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {U : Unif p K} {s : ℝ} {j : ℕ}

theorem Hol.pow {t : X → TiltCp p} (h : Hol K D t) (n : ℕ) : Hol K D fun x => t x ^ n := fun l => by simp only [map_pow]; exact pow_mem (h l) n

theorem rad_scale {x y : X} {e : ℝ} (he : 0 < e) (h : ∀ i, ‖co D y i‖ = ‖co D x i‖ ^ e) : D.rad y = D.rad x ^ e := by
  rw [rad_eq, rad_eq]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by rw [h]; gcongr; exact norm_le_pi_norm ..) ?_
  rw [← Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _) he, pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => by rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _) he, ← h]; exact norm_le_pi_norm ..

namespace Slope
variable (h : Slope U j s) {F : Disc p (Fin j) Y}
include h

theorem comp_coordinates_mem_holIn (τ) : (fun x => LL U τ (co F x)) ∈ F.holIn (CompletedUnramifiedField p K) := by
  simp only [LL, ← Finset.sum_fn]
  exact sum_mem fun c _ => mul_mem (Disc.const_mem (LF.emb_mem_Wf τ _)) (lam_mem U h.b0 h.b1 τ (.coord c) fun _ => co_lt ..)

theorem isometry (τ : Emb p K) (c : Fin j) : ∃ C > 0, ∀ φ ψ, D.IsMor F (CompletedUnramifiedIntegers p K) φ → D.IsMor F (CompletedUnramifiedIntegers p K) ψ → ∀ ρ η,
    (∀ x, D.rad x ≤ ρ → ‖LL U τ (co F (φ x)) - LL U τ (co F (ψ x))‖ ≤ η) → ∀ x, D.rad x < ρ → C * ‖co F (φ x) c - co F (ψ x) c‖ ≤ η := by
  obtain ⟨γ, γ1, γ2⟩ := exists_between h.θ_lt
  have γ0 : 0 < γ := lt_of_le_of_lt (by positivity) γ1
  have w := h.wt_pos τ
  have c0 := cs_pos h.pos
  have s0 := h.pos
  have p0 := hp.1.pos
  have π0 := norm_pos_iff.2 (pow_ne_zero c.1 U.ne)
  refine ⟨γ * wt U s τ * ‖U.π ^ c.1‖ / (cs s * ((p : ℝ) ^ U.f) ^ s), by positivity, fun φ ψ hφ hψ ρ η H z hz => ?_⟩
  let y x c := co F (φ x) c - co F (ψ x) c
  have hy c : Hol K D (y · c) := (isMor_iff.1 hφ c).sub (isMor_iff.1 hψ c)
  have lt x c : ‖y x c‖ < 1 := (norm_sub_le_of_le_ultrametric₂ le_sup_left le_sup_right).trans_lt (max_lt (co_lt F _ c) (co_lt F _ c))
  have η0 := (norm_nonneg _).trans (H z hz.le)
  refine isClosed_Iic.mem_of_frequently_of_tendsto (((frequently_scales K z).and_eventually ((tendsto_rad z).eventually_le_const hz)).mono
    fun x ⟨sc, hx⟩ => ?_) (((hy c).tendsto z).norm.const_mul _)
  rw [Set.mem_Iic]
  obtain z | y0 := (norm_nonneg (y x c)).eq_or_lt
  · rwa [← z, mul_zero]
  obtain ⟨e₀, he₀, ev⟩ := h.sharp_low τ (lt x) y0 γ0 γ2
  obtain ⟨e, ⟨x', hx'⟩, e1, e2, low⟩ := ((sc e₀ he₀).and_eventually ev).exists
  have e0 := one_pos.trans_le e1
  replace low := low (y x') fun c => hx' _ (hy c)
  have h1 := H x' (by rw [rad_scale e0 fun i => hx' _ (.coord i)]; exact (Real.rpow_le_self_of_le_one (norm_nonneg _) (D.rad_lt x).le e1).trans hx)
  have h2 : ‖LL U τ (co F (φ x')) - LL U τ (co F (ψ x')) - LL U τ (y x')‖ ≤ ‖(p : ℂ_[p])‖ ^ (1 - s) / γ * ‖LL U τ (y x')‖ := by
    conv_lhs => simp only [LL, ← Finset.sum_sub_distrib, ← mul_sub]
    refine norm_sum_le_of_le_ultrametric (by positivity) fun c _ => ?_
    have := h.add_le τ (co_lt F (ψ x') c) (lt x' c)
    rw [show co F (ψ x') c + y x' c = _ from add_sub_cancel _ _] at this
    grw [norm_mul, LF.norm_emb, this, ← low c]
    exact le_of_eq (by field_simp)
  have h3 : ‖LL U τ (y x')‖ ≤ η := le_of_not_gt fun l =>
    l.not_ge (neq (h2.trans_lt (mul_lt_of_lt_one_left (η0.trans_lt l) ((div_lt_one γ0).2 γ1))) ▸ h1)
  have h4 : ‖y x c‖ ≤ cs s * sz s ‖y x c‖ := by simpa using le_sz s0 y0.le (lt x c) one_pos
  refine le_trans ?_ ((low c).trans h3)
  rw [hx' _ (hy c), sz_rpow s0 y0.le (lt x c) e0]
  calc _ ≤ γ * wt U s τ * ‖U.π ^ c.1‖ / (cs s * e ^ s) * (cs s * sz s ‖y x c‖) := by gcongr
    _ = _ := by field_simp

theorem unique {φ ψ} (a : D.IsMor F (CompletedUnramifiedIntegers p K) φ) (b : D.IsMor F (CompletedUnramifiedIntegers p K) ψ) (e : ∀ τ x, LL U τ (co F (φ x)) = LL U τ (co F (ψ x))) (x) :
    φ x = ψ x := co_inj (D := F) <| funext fun c => by
  obtain ⟨C, C0, H⟩ := h.isometry (D := D) (F := F) (LF.nonempty_emb p K).some c
  exact eq_of_norm_sub_le_zero (nonpos_of_mul_nonpos_right (H φ ψ a b 1 0 (by simp [e]) x (D.rad_lt x)) C0)

variable (U D F) in
def _root_.ArtinSoluble.C.Rec.Tower₄.absorbed (ρ : ℝ) {η : ℝ} (hη : 0 < η) : AddSubmonoid (Emb p K → X → ℂ_[p]) where
  carrier := {g | ∀ φ, D.IsMor F (CompletedUnramifiedIntegers p K) φ → ∃ ψ, D.IsMor F (CompletedUnramifiedIntegers p K) ψ ∧ ∀ τ x, D.rad x ≤ ρ → ‖LL U τ (co F (ψ x)) - (g τ x + LL U τ (co F (φ x)))‖ ≤ η}
  zero_mem' φ h := ⟨φ, h, by simp [hη.le]⟩
  add_mem' a b φ h := by
    obtain ⟨ψ, h, a⟩ := a φ h
    obtain ⟨χ, h, b⟩ := b ψ h
    exact ⟨χ, h, fun τ x hx => le_of_eq_of_le (congrArg norm (by simp only [Pi.add_apply]; ring)) (norm_add_le_of_le_ultrametric₄ (a τ x hx) (b τ x hx))⟩

theorem absorb (hρ : ρ < 1) {η : ℝ} (hη : 0 < η) (a : K) {y : X → TiltCp p} (hy : Hol K D y) (lt : ∀ x, ‖y x‖ < 1) :
    (fun τ x => τ a * lam U (U.π ^ j) τ (y x)) ∈ absorbed D U F ρ hη := by
  obtain ⟨θ, θ1, θ2, θ3⟩ : ∃ θ, ‖U.π‖ ≤ θ ∧ ‖(p : ℂ_[p])‖ ^ (1 - s) ≤ θ ∧ θ < 1 := ⟨_, le_sup_left, le_sup_right, max_lt U.lt h.θ_lt⟩
  have θ0 := (norm_nonneg _).trans θ1
  have c0 := cs_pos h.pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x, D.rad x ≤ ρ → θ ^ n * (cs s * (‖a‖ * sz s ‖y x‖)) ≤ η := by
    obtain ⟨r, -, r1, hr⟩ := hy.bound lt hρ
    refine (((tendsto_pow_atTop_nhds_zero_of_lt_one θ0 θ3).mul_const (cs s * (‖a‖ * sz s r))).eventually_le_const ((zero_mul _).trans_lt hη)).exists.imp
      fun n hn x hx => ?_
    grw [sz_mono h.pos (norm_nonneg _) (hr x hx) r1, hn]
  induction n generalizing a y with
  | zero =>
    refine fun φ hφ => ⟨φ, hφ, fun τ x hx => le_trans ?_ (hn x hx)⟩
    have := sz_nonneg (s := s) (norm_nonneg _) (lt x)
    rw [sub_add_cancel_right, norm_neg, norm_mul, LF.norm_emb]
    grw [h.lam_le τ (lt x), h.wt_le τ]; exact le_of_eq (by ring)
  | succ n ih =>
    replace ih (a' : K) {y'} hy' lt' (e : ∀ x, ‖a'‖ * sz s ‖y' x‖ ≤ θ * (‖a‖ * sz s ‖y x‖)) := @ih a' y' hy' lt' fun x hx => by
      grw [e x, ← hn x hx]; exact le_of_eq (by ring)
    obtain rfl | a0 := eq_or_ne a 0
    · exact ih 0 hy lt (by simp)
    have : NeZero j := ⟨h.ne⟩
    obtain ⟨c, m, hk⟩ : ∃ (c : Fin j) (m : ℤ), ‖a‖ = ‖U.π ^ c.1 * (U.π ^ j) ^ m‖ := by
      obtain ⟨k, hk⟩ := LF.exists_zpow U.ne U.lt U.max a0
      obtain ⟨⟨m, c⟩, rfl⟩ := (Int.divModEquiv j).symm.surjective k
      exact ⟨c, m, by rw [hk, ← norm_zpow, Int.divModEquiv_symm_apply, zpow_add₀ U.ne, zpow_mul', mul_comm]; simp⟩
    have k0 : U.π ^ c.1 * (U.π ^ j) ^ m ≠ 0 := norm_ne_zero_iff.1 (hk ▸ norm_ne_zero_iff.2 a0)
    obtain ⟨u, hu⟩ : ∃ u, a = u * (U.π ^ c.1 * (U.π ^ j) ^ m) := ⟨_, (div_mul_cancel₀ a k0).symm⟩
    obtain ⟨t, ⟨t1, t2⟩, -⟩ := LF.existsUnique_digit U (a := u) ((mul_eq_right₀ (norm_ne_zero_iff.2 k0)).1 (by rwa [← norm_mul, ← hu])).le
    obtain ⟨ω, hω, ωt⟩ := exists_omega U t1
    let z x := ω * frobeniusZPow p (U.f * m) (y x)
    have hz : Hol K D z := (Hol.const hω).mul (hy.frob _)
    have zle x : ‖z x‖ ≤ ‖frobeniusZPow p (U.f * m) (y x)‖ := nmul (norm_le_one_of_mem_algClosurePrimeField hω) le_rfl
    have zlt x := (zle x).trans_lt (norm_frobenius_lt_one (lt x) _)
    have zsz x : ‖U.π ^ c.1‖ * sz s ‖z x‖ ≤ ‖a‖ * sz s ‖y x‖ := by
      grw [sz_mono h.pos (norm_nonneg _) (zle x) (norm_frobenius_lt_one (lt x) _)]
      rw [norm_frobeniusIterate, sz_rpow h.pos (norm_nonneg _) (lt x) (zpow_pos pR0 _), zpow_mul, zpow_natCast, ← h.zpow, hk, norm_mul, norm_zpow, zpow_neg, div_inv_eq_mul]
      exact le_of_eq (by ring)
    have zlam τ x : lam U (U.π ^ j) τ (z x) = τ t * (τ (U.π ^ j) ^ m * lam U (U.π ^ j) τ (y x)) := by
      rw [← lam_frobenius_mul U h.b0, lam, lam, ← tsum_mul_left]
      exact tsum_congr fun i => by simp only [term, z, map_mul, ωt]; ring
    intro φ hφ
    have hc := isMor_iff.1 hφ c
    obtain ⟨r, r0, r1, hr⟩ := hz.bound zlt hρ
    obtain ⟨r', -, r1', hr'⟩ := hc.bound (fun _ => co_lt ..) hρ
    obtain ⟨N, hN⟩ := (eventually_all.2 (lam_add U h.b0 h.b1 (by positivity) (max_lt r1 r1') hη)).exists
    have m1 := ih ((u - t) * (U.π ^ c.1 * (U.π ^ j) ^ m)) hy lt fun x => by
      have := sz_nonneg (s := s) (norm_nonneg _) (lt x)
      rw [norm_mul, ← hk, mul_assoc]; gcongr; exact (U.max _ t2).trans θ1
    have m2 k (hk : k ∈ Finset.Ioo 0 (p ^ N)) := ih (-(U.π ^ c.1 * (p ^ N).choose k)) (y' := fun x => mono N k (co F (φ x) c) (z x))
      (((hz.frob _).pow _).mul ((hc.frob _).pow _)) (fun x => mono_lt hk (hc.le x) (zlt x)) fun x => by
        have := sz_nonneg (s := s) (norm_nonneg _) (zlt x)
        rw [norm_neg, norm_mul, mul_assoc, ← LF.norm_emb (LF.nonempty_emb p K).some (Nat.cast _), map_natCast]
        grw [choose_sz h.pos h.lt hk (hc.le x) (zlt x), θ2, mul_left_comm, zsz x]
    obtain ⟨χ, hχ, cχ⟩ := exists_mor (K := K) (D := D) F (t := fun i x => if i = c then co F (φ x) c + z x else co F (φ x) i)
      (fun i => by split_ifs; exacts [hc.add hz, isMor_iff.1 hφ i])
      fun i x => by split_ifs; exacts [(IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (co_lt ..) (zlt x)), co_lt ..]
    obtain ⟨ψ, hψ, e⟩ := add_mem m1 (sum_mem m2) χ hχ
    refine ⟨ψ, hψ, fun τ x hx => le_of_eq_of_le (congrArg norm ?_)
      (norm_add_le_of_le_ultrametric₄ (e τ x hx) (hN τ _ _ (le_max_of_le_right (hr' x hx)) (le_max_of_le_left (hr x hx)) |> nmul (a := τ (U.π ^ c.1))
        (by rw [LF.norm_emb, norm_pow]; exact pow_le_one₀ (norm_nonneg _) U.lt.le)))⟩
    have : LL U τ (co F (χ x)) - LL U τ (co F (φ x)) = τ (U.π ^ c.1) * (lam U (U.π ^ j) τ (co F (φ x) c + z x) - lam U (U.π ^ j) τ (co F (φ x) c)) := by
      rw [cχ, LL, LL, ← Finset.sum_sub_distrib, Fintype.sum_eq_single c fun i hi => by simp [hi]]; simp [mul_sub]
    simp only [Pi.add_apply, Finset.sum_apply, map_neg, map_mul, map_sub, map_zpow₀, map_natCast, neg_mul, Finset.sum_neg_distrib, mul_assoc,
      ← Finset.mul_sum, zlam, hu]
    linear_combination this

theorem exists_op (a : K) {φ ψ} (hφ : D.IsMor F (CompletedUnramifiedIntegers p K) φ) (hψ : D.IsMor F (CompletedUnramifiedIntegers p K) ψ) :
    ∃ χ, D.IsMor F (CompletedUnramifiedIntegers p K) χ ∧ ∀ τ x, LL U τ (co F (χ x)) = τ a * LL U τ (co F (φ x)) + LL U τ (co F (ψ x)) := by
  obtain ⟨η, -, η0, hη⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose χ hχ e using fun n => sum_mem (t := .univ) (fun (c : Fin j) _ =>
    h.absorb (F := F) (sub_lt_self 1 (η0 n)) (η0 n) (a * U.π ^ c.1) (isMor_iff.1 hφ c) fun _ => co_lt ..) ψ hψ
  simp only [Finset.sum_apply, map_mul, mul_assoc, ← Finset.mul_sum] at e
  have key τ {ρ ε : ℝ} (hρ : ρ < 1) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, D.rad x ≤ ρ →
      ‖LL U τ (co F (χ n x)) - (τ a * LL U τ (co F (φ x)) + LL U τ (co F (ψ x)))‖ ≤ ε := by
    filter_upwards [hη.eventually_le_const hε, hη.eventually_le_const (sub_pos.2 hρ)] with n a b x hx using (e n τ x (by linarith)).trans a
  obtain ⟨χ', hχ', l⟩ := exists_limit hχ fun ρ hρ ε hε => by
    obtain ⟨τ⟩ := LF.nonempty_emb p K
    obtain ⟨r, r0, r1⟩ := exists_between hρ
    choose C C0 H using h.isometry (D := D) (F := F) τ
    have := eventually_all.2 fun c => key τ r1 (mul_pos (C0 c) hε)
    filter_upwards [this, (tendsto_add_atTop_nat 1).eventually this] with n a b x hx c
    exact le_of_mul_le_mul_left (H c _ _ (hχ _) (hχ _) r _ (fun x hx => norm_sub_le_trans_ultrametric₂ (b c x hx) ((norm_sub_rev _ _).trans_le (a c x hx))) x (hx.trans_lt r0)) (C0 c)
  exact ⟨χ', hχ', fun τ x => tendsto_nhds_unique (tendsto_of_co (Disc.mem_hol (h.comp_coordinates_mem_holIn τ)) (l x))
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (key τ (D.rad_lt x) hε).mono fun _ h => mem_closedBall_iff_norm.2 (h x le_rfl))⟩
end Slope
end ArtinSoluble.C.Rec.Tower₄
