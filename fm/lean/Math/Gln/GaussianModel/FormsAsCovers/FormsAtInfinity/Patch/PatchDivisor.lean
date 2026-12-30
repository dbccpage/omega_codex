import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.StoppingTimeDivisor
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.PerturbedStandardBasis

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.Entry Grand.Limit Grand.𝔸 Filter Set Topology
open Grand.BallForms (gauss)
open Matrix hiding vec

variable {n j M : ℕ} {c : Chain n} {ε ε' : ℝ}

section Blurred

variable {b : BlurredBall n j} (h : c.IsSmoothedChain b)

abbrev toBlurred : Blurred c where
  j := j
  le := b.rank_le
  z_pos := h.z_pos
  atom := (AddMonoidHom.mk' (fun t : Fin j → ℚ => vec (b.pos fun i => t i) (b.fin t)) fun s t => by
    rw [← 𝔸.vec_add, ← map_add, ← map_add]; congr; ext; simp).toRatLinearMap
  root := (exists_root b.toBallForms).choose.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _
  mem_lattice := b.fin_mem_lattice
  mem_core := h.atom_mem_core
  hasSum' r φ := by
    rw [c.mass_apply, h.measure_eq]
    refine ((b.flow (r / c.z)).hasSum_integral φ).congr_fun fun t => ?_
    change exp (-π * (exp (-r / c.z) * ‖(exists_root b.toBallForms).choose fun i => t i‖) ^ 2) *
      ∫ v, φ (vec (b.pos fun i => t i) (b.fin t) + vec v 0) ∂gauss (Entry.blur c r) =
      exp (-π * (b.flow (r / c.z)).quad fun i => t i) *
        ∫ v, φ (vec ((b.pos fun i => t i) + v) (b.fin t)) ∂gauss (exp (2 * (r / c.z)) • b.q')
    simp only [← 𝔸.vec_add, add_zero, blur_of_blurred h, mul_pow, ← (exists_root b.toBallForms).choose_spec,
      Chain.SmoothedBallAction.quad_flow, ← exp_nat_mul]
    ring_nf

theorem real_atom (t) : real ((toBlurred h).atom t) = b.pos fun i => t i := rfl

theorem finite_atom (t) : finite ((toBlurred h).atom t) = b.fin t := rfl

theorem norm_root (t) : ‖(toBlurred h).root t‖ = √(b.quad fun i => t i) := by
  rw [(exists_root b.toBallForms).choose_spec, sqrt_sq (norm_nonneg _)]; rfl

theorem addr_eq (m) : addr (toBlurred h) m = b.pos fun i => m i :=
  (real_atom h _).trans (by simp [Blurred.int])

theorem norm_wt (m) : ‖wt (toBlurred h) m‖ = √(b.quad fun i => m i) :=
  (norm_root h _).trans (by simp [Blurred.int])

include h in
theorem spread_of (τ : ℝ) : spread c τ = exp (τ / c.z) * √b.q'.trace := by
  rw [spread_eq c τ 0, spread, blur_of_blurred h]; simp

theorem exists_free (R : ℝ) : ∃ θ > 0, Free (wt (toBlurred h)) (addr (toBlurred h)) θ R := by
  obtain ⟨C, hC, H⟩ := b.exists_sq_le
  have fin := (isCompact_closedBall (0 : Fin j → ℤ) √(C * (1 + R ^ 2))).finite_of_discrete
  have (m : Fin j → ℤ) : ∀ᶠ θ in 𝓝 0, m ≠ 0 → θ ≤ √(b.quad fun i => m i) := eventually_imp_distrib_left.2 fun ne =>
    eventually_le_nhds (sqrt_pos.2 (by simpa using h.quad_pos (t := fun i => m i) (by simpa [funext_iff] using ne)))
  obtain ⟨θ, pθ, o, all⟩ := ((eventually_le_nhds one_pos).and (fin.eventually_all.2 fun m _ => this m)).exists_gt
  refine ⟨θ, pθ, fun m ne => ?_⟩
  rw [norm_wt, addr_eq]
  by_contra! k
  refine k.1.not_ge (all m (mem_closedBall_zero_iff.2 (le_sqrt_of_sq_le ((H fun i => m i).trans ?_))) ne)
  grw [k.2, sqrt_le_one.1 (k.1.le.trans o)]

end Blurred

def rho (b : BlurredBall n j) : ℝ := √b.q.trace * √b.q'.trace

structure InPatch (c : Chain n) (ε : ℝ) (b : BlurredBall n n) : Prop where
  blurred : c.IsSmoothedChain b
  near (i) : ‖b.pos (Pi.single i 1) - EuclideanSpace.single i 1‖ ≤ ε
  small : rho b ≤ ε

def HasCells (b : BlurredBall n j) (M : ℕ) (y : Fin j → Fin n → 𝔸f) : Prop :=
  ∀ i, b.fin (Pi.single i 1) - y i ∈ lattice (Fin n) M

variable {b : BlurredBall n n}

theorem cast_single (i : Fin n) : (fun k => ((Pi.single i 1 : Fin n → ℚ) k : ℝ)) = Pi.single i 1 := by
  ext k; by_cases e : k = i <;> simp [e]

theorem lattice_nat_le {y : Fin n → 𝔸f} (h : y ∈ lattice (Fin n) M) : y ∈ lattice (Fin n) 1 :=
  lattice_le_one h

theorem ratF_single_mem (i : Fin n) : ratToFinite (Pi.single i 1) ∈ lattice (Fin n) 1 :=
  mem_lattice_one.2 fun k => by by_cases e : k = i <;> simp [e]

theorem trace_eq (b : BlurredBall n j) : b.q.trace = ∑ i, b.quad (Pi.single i 1) := by simp [trace, BallForms.quad]

theorem trace_pos (h : c.IsSmoothedChain b) : 0 < b.q.trace := by
  have : NeZero n := ⟨c.dim_ne_zero⟩
  rw [trace_eq]
  exact Finset.sum_pos (fun i _ => cast_single i ▸ h.quad_pos (by simp)) Finset.univ_nonempty

theorem rho_pos (h : c.IsSmoothedChain b) : 0 < rho b :=
  mul_pos (sqrt_pos.2 (trace_pos h)) (pos_of_mul_pos_right (spread_of h 0 ▸ spread_pos h.z_pos 0) (exp_nonneg _))

namespace InPatch

variable (h : InPatch c ε b)
include h

theorem mono (l : ε ≤ ε') : InPatch c ε' b := ⟨h.1, fun i => (h.2 i).trans l, h.3.trans l⟩

theorem norm_sub_le (v : Euc (Fin n)) : ‖b.pos v - v‖ ≤ n * ε * ‖v‖ := by
  have : b.pos v - v = ∑ i, v i • (b.pos (Pi.single i 1) - EuclideanSpace.single i 1) := by
    ext k; simp [BallForms.pos_apply, mulVec, dotProduct, mul_sub, Pi.single_apply, mul_comm]
  rw [this]
  refine (norm_sum_le_of_le _ (n := fun _ => ε * ‖v‖) fun i _ => ?_).trans (by simp [mul_assoc])
  grw [norm_smul, PiLp.norm_apply_le v i, h.near, mul_comm]

theorem half_le (l : n * ε ≤ 2⁻¹) {m : Fin n → ℤ} (ne : m ≠ 0) : 2⁻¹ ≤ ‖b.pos fun i => m i‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  let v : Euc (Fin n) := .toLp 2 fun i => m i
  have o : 1 ≤ ‖v‖ := le_trans (show (1 : ℝ) ≤ |(m i : ℝ)| from mod_cast Int.one_le_abs hi) (PiLp.norm_apply_le v i)
  have := h.norm_sub_le v
  grw [l] at this
  change _ ≤ ‖b.pos v‖
  linarith [norm_le_insert (b.pos v) v]

theorem free (l : n * ε ≤ 2⁻¹) (θ : ℝ) : Free (wt (toBlurred h.1)) (addr (toBlurred h.1)) θ 2⁻¹ :=
  fun _ ne => .inr (addr_eq h.1 _ ▸ h.half_le l ne)

theorem mass_le (l : n * ε ≤ 2⁻¹) (r : ℝ) : c.mass 1 r (bump (round _ 1) 1 0) ≤ 5 ^ n := by
  classical
  have free := h.free l
  generalize toBlurred h.1 = B at free
  have β := isBump_round (E := Euc (Fin n)) one_pos
  refine hasSum_le_of_sum_le (B.hasSum r _) fun s => (Finset.sum_le_sum fun t _ =>
    mul_le_of_le_one_left (smear_nonneg (β.bump_nonneg 0) _) (exp_le_one_iff.2 (by simp; positivity))).trans ?_
  unfold smear
  rw [← integral_finsetSum _ fun t _ => integrable_of_abs_le (by fun_prop) fun _ => (β.lives 1 0).abs_le _]
  refine (integral_mono_of_nonneg (.of_forall fun v => Finset.sum_nonneg fun _ _ => β.bump_nonneg ..)
    (integrable_const (5 ^ n : ℝ)) (.of_forall fun v => ?_)).trans (by simp)
  dsimp only
  rw [← Finset.sum_filter_ne_zero]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => le_of_abs_le ((β.lives 1 0).abs_le _)).trans ?_
  rw [nsmul_one]
  refine (card_le_of_apart (p := fun t => real (B.atom t)) (x := -v) (d := n) (ε := 2⁻¹) (by simp) (by simp) zero_le_one
    (fun t m t' m' ne => ?_) fun t m => ?_).trans (by norm_num)
  · simpa using (Free.far (τ := 0) (K := B.size 0 (t - t') + 1) (free _) (sub_ne_zero.2 ne) (by
      simpa using sub_mem ((β.lives 1 0).mem (Finset.mem_filter.1 m).2) ((β.lives 1 0).mem (Finset.mem_filter.1 m').2))).resolve_left (by simp)
  · simpa using (β.lives 1 0).near (Finset.mem_filter.1 m).2

end InPatch

variable (n) in
theorem exists_entry_le_patch : ∃ C, ∀ {c : Chain n} {M : ℕ} [NeZero M] {ε w τ : ℝ} {b} (h : InPatch c ε b), n * ε ≤ 2⁻¹ →
    0 < w → 2 * w ≤ 2⁻¹ → spread c τ ≤ w → exp (τ / c.z) = √b.q.trace → ∀ i,
    c.G (gap (round _ w) M ((toBlurred h.1).atom (Pi.single i 1))) ≤ τ + C * c.z := by
  obtain ⟨A, hA, sparse⟩ := exists_sparse n
  obtain ⟨C, hC, H⟩ := exists_G_gap_le n
  refine ⟨(π * n + C) * 2 + π * n * (A * 5 ^ n) * 2, fun {c M _ ε w τ b} h l hw l' sp e i => ?_⟩
  have z := h.1.z_pos
  have wM : w ≤ M := le_trans (b := 1) (by linarith) (mod_cast NeZero.one_le)
  have β := isBump_round (E := Euc (Fin n)) hw
  have := H (toBlurred h.1) (π * n) (sparse (toBlurred h.1) (one_le_pow₀ (by norm_num)) (h.mass_le l)) β wM sp
    (((h.free l _).mono le_rfl l').apart M) le_rfl le_rfl ((toBlurred h.1).steady_atom (t := Pi.single i 1) ?_) ?_
    (hasTotal_step τ) (fun r l => ?_) fun r l => ?_
  · grw [sub_self, div_le_one_of_le₀ wM M.cast_nonneg] at this; linarith
  · rw [Blurred.size, norm_root, cast_single, neg_div, Real.exp_neg, inv_mul_le_one₀ (exp_pos _), e, trace_eq]
    gcongr
    exact Finset.single_le_sum (f := fun i => b.quad (Pi.single i 1)) (fun _ _ => b.zero_le_quad _) (Finset.mem_univ i)
  · by_contra ne
    have h₁ := (β.lives M _).near ne
    have h₂ := h.half_le l (m := Pi.single i 1) (by simp)
    rw [map_zero, zero_sub, norm_neg, real_atom, cast_single] at h₁
    rw [show (fun k => ((Pi.single i 1 : Fin n → ℤ) k : ℝ)) = Pi.single i 1 by ext k; by_cases e : k = i <;> simp [e]] at h₂
    linarith
  · exact le_add_of_le_of_nonneg (by simpa [l] using β.mean_le_one id _) (by positivity)
  · have pos : 0 ≤ ∫ v, round _ w v ∂gauss (Entry.blur c r) := integral_nonneg β.nonneg
    grw [indicator_of_notMem (by simpa), min_le_right, β.mean_le_one (·)]; linarith

variable (n) in
theorem exists_inPatch : ∃ ε₀ > 0, ∀ {j M : ℕ} {c : Chain n} {b : BlurredBall n j} {ε θ : ℝ}
    {y : Fin n → Fin n → 𝔸f}, (∀ i, y i ∈ lattice (Fin n) 1) → c.IsSmoothedChain b →
    c.mirror.z ≤ 3 / 2 * c.z → 0 < θ → ε ≤ ε₀ → √n * (θ * √b.q'.trace) ≤ ε →
    (∀ i, ∃ t, b.fin t - y i ∈ lattice (Fin n) M ∧ √(b.quad fun a => t a) ≤ θ ∧
      ‖(b.pos fun a => t a) - EuclideanSpace.single i 1‖ ≤ ε) →
    ∃ b', InPatch c ε b' ∧ HasCells b' M y ∧ rho b' ≤ √n * (θ * √b.q'.trace) := by
  obtain ⟨ε₀, p, H⟩ := exists_basis n
  refine ⟨ε₀, p, fun {j M c b ε θ y} hy h hz hθ l sp near => ?_⟩
  choose t cell early near using near
  have (i : Fin n) : ∃ m : Fin j → ℤ, t i = fun a => 1 * (m a : ℚ) := b.fin_mem_lattice.1 <| by
    simpa using add_mem (lattice_nat_le (cell i)) (hy i)
  choose m hm using this
  simp only [hm, one_mul, Rat.cast_intCast] at cell early near
  have tr := b.q'_nonneg.trace_nonneg
  have hn : 1 ≤ √n := one_le_sqrt.2 (mod_cast Nat.pos_of_ne_zero c.dim_ne_zero)
  have sq : (θ / √ε₀) ^ 2 = θ ^ 2 / ε₀ := by rw [div_pow, sq_sqrt p.le]
  replace early (i) := (sqrt_le_left hθ.le).1 (early i)
  obtain ⟨rfl, u⟩ := H (of m)ᵀ (θ := θ / √ε₀) h hz (by positivity) (by
    rw [sq, div_mul_eq_mul_div, div_le_iff₀ p, ← sq_sqrt tr, ← mul_pow, ← _root_.sq]
    gcongr
    exact (le_mul_of_one_le_left (by positivity) hn).trans (sp.trans l))
    fun i => ⟨by rw [sq, div_mul_cancel₀ _ p.ne']; exact early i, (near i).trans l⟩
  obtain ⟨b', h', e₁, e₂, e₃, e₄⟩ := exists_rebase h (γ := (of m)ᵀ) u
  have r : rho b' ≤ √j * (θ * √b.q'.trace) := by
    rw [rho, e₁, ← mul_assoc, ← sqrt_sq hθ.le, ← sqrt_mul j.cast_nonneg, trace_eq]
    gcongr
    refine (Finset.sum_le_card_nsmul _ _ (θ ^ 2) fun i _ => ?_).trans (by simp)
    rw [BallForms.quad, e₃, quad_mul, mulVec_single_one]; exact early i
  refine ⟨b', ⟨h', fun i => ?_, r.trans sp⟩, fun i => ?_, r⟩
  · rw [BallForms.pos_apply, e₂, ← mulVec_mulVec, mulVec_single_one]; exact near i
  · rw [e₄, mulVec_single_one]; exact cell i

theorem HasUnits.size_gap {P : Type} [Divisors P] {c : P → Chain n} (hc : HasUnits c) (f : SchwartzMap (Euc (Fin n)) ℝ) (R : ℝ) :
    ∃ k : ℕ, ∃ A ≥ 0, ∀ (M : ℕ) [NeZero M] (u : Fin n → 𝔸), finite u ∈ lattice (Fin n) ((1 : ℕ) : ℚ)⁻¹ ∧ ‖real u‖ ≤ R →
      SizeLE (fun p => (c p).G (gap f M u)) (A * M ^ k) := by
  obtain ⟨k, A, H⟩ := hc.bound
  have := Schwartz.size_nonneg k f
  let B := |A| * (((1 + |R| + 1) * (1 + 1⁻¹)) ^ k * Schwartz.size k f)
  refine ⟨k, B + B, by positivity, fun M _ u h => ?_⟩
  have key (u : Fin n → 𝔸) (m : finite u ∈ lattice (Fin n) ((1 : ℕ) : ℚ)⁻¹) (l : ‖real u‖ ≤ |R|) :
      SizeLE (fun p => (c p).G (bump f M u)) (B * M ^ k) := fun p => by
    have lev := Nat.le_of_dvd (NeZero.pos M) (level_bump_dvd (f := f) (u := u) (by
      have := nsmul_mem m M
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (NeZero.ne _), Nat.cast_one, inv_one, mul_one] at this) dvd_rfl)
    have e : bump f M u = Test.cell (f.compSubConstCLM ℝ (real u)) (finite u) M := by
      ext v
      rw [bump, Test.translate_apply, Test.cell_apply _ _ (NeZero.ne _), Test.cell_apply _ _ (NeZero.ne _)]
      classical exact if_congr (by simp) (by simp) rfl
    have p₁ := majorant_pos p
    have p₂ := (bump f M u).seminorm_nonneg k
    grw [norm_eq_abs, H, Test.gauge, le_abs_self A, lev, e, Test.seminorm_cell_le,
      size_stretch_le one_pos (f := f) (g := f.compSubConstCLM ℝ (real u)) (a := real u) (by simp), l]
    exact le_of_eq (by simp only [B]; ring)
  exact (((key 0 (by simp) (by simp)).sub (key u h.1 (h.2.trans (le_abs_self R)))).mono (add_mul ..).ge).congr
    fun p => by rw [gap_eq, map_sub]

theorem exists_tent' (n : ℕ) [NeZero n] (hε : 0 < ε) : ∃ δ > 0, ∃ C : ℝ, ∀ {P : Type} [Divisors P] {c : P → Chain n}, HasUnits c →
    ∃ (B : ℝ) (k : ℕ), ∀ (M : ℕ) [NeZero M] (y : Fin n → Fin n → 𝔸f), (∀ i, y i ∈ lattice (Fin n) 1) →
      ∃ D H : P → ℝ, Dominates H D ∧ SizeLE D (B * M ^ k) ∧ SizeLE H (B * M ^ k) ∧
      (∀ p b, InPatch (c p) δ b → HasCells b M y → -((c p).z * log (rho b)) - C * (c p).z ≤ D p) ∧
      ∀ p, 0 < (c p).z → (c p).mirror.z ≤ 3 / 2 * (c p).z → 0 ≤ D p →
        ∃ b, InPatch (c p) ε b ∧ HasCells b M y ∧ D p ≤ -((c p).z * log (rho b)) := by
  obtain ⟨ε₀, p₀, basis⟩ := exists_inPatch n
  obtain ⟨η, pη, l₁, l₂, l₃⟩ : ∃ η > 0, η ≤ ε ∧ η ≤ ε₀ ∧ η ≤ 1 := ⟨min ε (min ε₀ 1), by positivity, by simp, by simp, by simp⟩
  have hn : (1 : ℝ) ≤ n := mod_cast NeZero.one_le
  obtain ⟨w, hw, lw, C₁, stop⟩ := exists_stop' n (R := η / (2 * n)) (by positivity)
  have lR : η / (2 * n) ≤ 2⁻¹ := by rw [div_le_iff₀ (by positivity)]; linarith
  have lw' := lw.trans lR
  rw [le_div_iff₀ (by positivity)] at lw
  obtain ⟨C₂, -, lower⟩ := exists_le_G_round n
  obtain ⟨C₃, upper⟩ := exists_entry_le_patch n
  refine ⟨w, hw, C₁ - log w + C₃ + (C₁ + C₂ + 1), fun {P} _ c hc => ?_⟩
  obtain ⟨T, conv, stop⟩ := stop hc
  obtain ⟨k, A, pA, size⟩ := hc.size_gap (round _ w) (1 + w)
  obtain ⟨A₁, s₁⟩ := conv.exists_size
  obtain ⟨A₂, s₂⟩ := hc.convex_z.exists_size
  refine ⟨A₁ + (1 + 2 * n) * A + |C₁ + C₂ + 1| * A₂, k, fun M _ a ha => ?_⟩
  let U (i : Fin n) := {u : Fin n → 𝔸 | finite u - a i ∈ lattice (Fin n) M ∧ ‖real u - EuclideanSpace.single i 1‖ ≤ w}
  let Y (i p) := sInf ((fun u => (c p).G (gap (round _ w) M u)) '' U i)
  have hU (i : Fin n) : ∀ u ∈ U i, finite u ∈ lattice (Fin n) ((1 : ℕ) : ℚ)⁻¹ ∧ ‖real u‖ ≤ 1 + w := fun u h =>
    ⟨by simpa using add_mem (lattice_nat_le h.1) (ha i), (norm_le_norm_add_norm_sub' ..).trans (add_le_add (by simp) h.2)⟩
  have nU (i : Fin n) : (U i).Nonempty := ⟨vec (EuclideanSpace.single i 1) (a i), by simp [U, hw.le]⟩
  have hY (i) := hc.gaps (ι := Unit) 1 1 (round _ w) M 1 (hU i)
  simp only [Finset.univ_unique, Finset.sum_singleton, Pi.one_apply, one_mul, one_smul] at hY
  have sY (i : Fin n) : SizeLE (Y i) (A * M ^ k) := fun p => abs_le.2
    ⟨le_csInf ((nU i).image _) (forall_mem_image.2 fun u m => (size M u (hU i u m)).neg_le p),
      (nU i).elim fun u m => (csInf_le ((hY i).2 p) ⟨u, m, rfl⟩).trans ((size M u (hU i u m)).le p)⟩
  have sM : SizeLE (fun p => Finset.univ.sup' Finset.univ_nonempty (Y · p)) (A * M ^ k) := fun p => by
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Y · p)
    simpa only [e] using sY i p
  have dom := (IsConvex.sum (s := .univ) (f := fun i p => -Y i p) fun i _ => (hY i).1).dominates_of_add
    (w := fun p => Finset.univ.sup' Finset.univ_nonempty (Y · p)) <|
    (IsConvex.sup' Finset.univ_nonempty fun (i : Fin n) _ =>
      IsConvex.sum (s := Finset.univ.erase i) (f := fun i p => -Y i p) fun j _ => (hY j).1).congr fun p => by
        rw [Finset.add_sup']; congr! 1; simp; ring
  have oM : (1 : ℝ) ≤ M ^ k := one_le_pow₀ (mod_cast NeZero.one_le)
  have b₁ := le_mul_of_one_le_right s₁.nonneg oM
  have b₂ := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (C₁ + C₂ + 1)) s₂.nonneg) oM
  have b₃ : 0 ≤ n * A * M ^ k := by positivity
  refine ⟨_, _, (conv.dominates.neg.sub dom).sub (hc.convex_z.dominates.mul (c := C₁ + C₂ + 1) le_rfl),
    ((s₁.neg.sub sM).sub (s₂.mul_left _)).mono (by rw [norm_eq_abs]; linarith),
    ((s₁.add (sM.add ((SizeLE.sum fun i _ => (sY i).neg).const_mul two_pos.le))).add (s₂.const_mul (abs_nonneg _))).mono
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linarith),
    fun p b h cells => ?_, fun p z hz pos => ?_⟩
  · have z := h.1.z_pos
    have l : n * w ≤ 2⁻¹ := by linarith
    have r := rho_pos h.1
    obtain ⟨τ, e⟩ : ∃ τ, exp (τ / (c p).z) = √b.q.trace :=
      ⟨(c p).z * log _, by rw [mul_div_cancel_left₀ _ z.ne', exp_log (sqrt_pos.2 (trace_pos h.1))]⟩
    have sp : spread (c p) τ = rho b := by rw [spread_of h.1, e, rho]
    have h₁ := (stop p _ (exists_free h.1)).1 (τ + (c p).z * log (w / rho b))
      ⟨by rw [spread_add z (by positivity), sp, div_mul_cancel₀ _ r.ne'], (h.free l _).mono le_rfl lR⟩
    have h₂ : Finset.univ.sup' Finset.univ_nonempty (Y · p) ≤ τ + C₃ * (c p).z := Finset.sup'_le _ _ fun i _ =>
      (csInf_le ((hY i).2 p) ⟨_, ⟨cells i, by rw [real_atom, cast_single]; exact h.near i⟩, rfl⟩).trans
        (upper h l hw lw' (sp.trans_le h.small) e i)
    rw [log_div hw.ne' r.ne'] at h₁
    linarith
  obtain ⟨j, b, h⟩ := (c p).exists_isBlurred z
  obtain ⟨y, hy⟩ : ∃ y, Finset.univ.sup' Finset.univ_nonempty (Y · p) = y := ⟨_, rfl⟩
  have le (i) := (Finset.le_sup' (Y · p) (Finset.mem_univ i)).trans hy.le
  rw [hy] at pos
  have runs := (stop p _ (exists_free h)).2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = y + (C₂ + 1) * (c p).z := ⟨_, rfl⟩
  have runs' := runs.mono (r := τ) (by linarith)
  have sn : √n * w ≤ η := by nlinarith [sqrt_le_self_iff.2 (.inr hn)]
  obtain ⟨b', k, cells, r⟩ := basis (M := M) ha h hz (exp_pos (τ / (c p).z)) l₂ (by grw [← spread_of h, runs'.1, sn]) fun i => by
    obtain ⟨_, ⟨u, hu, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ((nU i).image _)
      ((le i).trans_lt (lt_add_of_pos_right _ z))
    have := mt (lower (toBlurred h) (u := u) hw runs'.1 (runs'.2.apart M)) (not_le.2 (by linarith))
    simp only [Blurred.Far, not_forall, not_or, not_le] at this
    obtain ⟨t, m, h₁, h₂⟩ := this
    rw [Blurred.size, norm_root, neg_div, Real.exp_neg, inv_mul_lt_one₀ (exp_pos _)] at h₁
    refine ⟨t, sub_add_sub_cancel (b.fin t) .. ▸ add_mem m hu.1, h₁.le, (norm_sub_le_norm_sub_add_norm_sub _ (real u) _).trans ?_⟩
    rw [real_atom] at h₂
    nlinarith [hu.2]
  refine ⟨b', k.mono l₁, cells, ?_⟩
  grw [← spread_of h, spread_eq _ τ (T p - C₁ * (c p).z), runs.1, mul_left_comm, sn, l₃, mul_one,
    ← log_le_iff_le_exp (rho_pos k.1), le_div_iff₀ z] at r
  linarith

theorem exists_divisor_detecting_patch {P : Type} [Divisors P] {c : P → Chain n} (hc : HasUnits c) (hε : 0 < ε) :
    ∃ δ > 0, ∃ (C B : ℝ) (k : ℕ), ∀ (M : ℕ) [NeZero M] (y : Fin n → Fin n → 𝔸f), (∀ i, y i ∈ lattice (Fin n) 1) →
      ∃ D H : P → ℝ, Dominates H D ∧ SizeLE D (B * M ^ k) ∧ SizeLE H (B * M ^ k) ∧
      (∀ p b, InPatch (c p) δ b → HasCells b M y → -((c p).z * log (rho b)) - C * (c p).z ≤ D p) ∧
      ∀ p, 0 < (c p).z → (c p).mirror.z ≤ 3 / 2 * (c p).z → 0 ≤ D p →
        ∃ b, InPatch (c p) ε b ∧ HasCells b M y ∧ D p ≤ -((c p).z * log (rho b)) :=
  have : NeZero n := ⟨(c (Divisors.nonempty P).some).dim_ne_zero⟩
  have ⟨δ, a, C, h⟩ := exists_tent' n hε
  ⟨δ, a, C, h hc⟩

end FormsAsCovers.Infinity.Patch
