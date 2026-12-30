import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Zeros
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.CauchyFormula
open Disc Div
variable {p : ℕ} [Fact p.Prime] {X V : Type} {D : Disc p Unit X} {ρ C ε : ℝ} {c : ℚ → ℂ_[p]} {f g : X → ℂ_[p]}

omit [Fact p.Prime] in
theorem deg_eq (b : Unit → PInvertedNaturals p) : deg b = ((b () : ℚ) : ℝ) := by simp [deg]
theorem mon_eq (b : Unit → PInvertedNaturals p) (x : X) : D.mon b x = D.T x () (b ()) := by simp [mon]
theorem rad_eq (x : X) : D.rad x = ‖D.T x () 1‖ :=
  le_antisymm (ReciprocityFractions.rad_le.2 ⟨norm_nonneg _, fun _ => le_rfl⟩) (ReciprocityFractions.le_rad x ())
theorem mem_ideal {f : Unit → X → ℂ_[p]} (h : g ∈ D.ideal f) : ∃ q ∈ D.hol, g = q * f () := by
  obtain ⟨q, hq, e⟩ := Div.mem_ideal.1 h
  exact ⟨q (), hq _, by simpa using e⟩

def part (c : ℚ → ℂ_[p]) (N : ℕ) : M p Unit := .ofFun fun a => c (N - a.e ())

def pole {N : ℕ} (h : 0 < N) : Pole p Unit := ⟨fun _ => N, fun _ => by exact_mod_cast h⟩

variable (D) in
def tt (x : X) : ℂ_[p] := D.T x () 1
theorem tt_mem {R} : tt D ∈ D.holIn R := T_mem _ _
theorem tt_pow (N : ℕ) (x : X) : tt D x ^ N = D.T x () N := by rw [tt, ← AddChar.map_nsmul_eq_pow]; simp

variable (D) in
structure Inv (ρ C : ℝ) (f : X → ℂ_[p]) (c : ℚ → ℂ_[p]) : Prop where
  pos : 0 < ρ
  lt : ρ < 1
  mem : f ∈ D.hol
  null : Tendsto (fun e : ℚ => ‖c e‖ * ρ ^ (e : ℝ)) cofinite (𝓝 0)
  le : ∀ e : ℚ, ‖c e‖ * ρ ^ (e : ℝ) ≤ C
  eq : ∀ e : ℚ, ∑' b, D.coeff f b * c (e - b ()) = if e = 0 then 1 else 0

namespace Inv
variable (h : Inv D ρ C f c)
include h

theorem nonneg : 0 ≤ C := le_trans (by simp) (h.le 0)

theorem aux (N : ℕ) (a : PInvertedNaturals p) (b : ℚ) : ρ ^ N ≤ ρ ^ (b : ℝ) * ρ ^ ((N - (a + b) : ℚ) : ℝ) := by
  rw [← Real.rpow_add h.pos, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge h.pos h.lt.le ?_
  push_cast; linarith [Ser.exponent_nonneg₂ a]

theorem part_apply (N : ℕ) (a : Pole p Unit) : part c N a = c (N - a.e ()) := by
  rw [part, M.ofFun_apply]
  have i : Function.Injective fun a : Pole p Unit => (N - a.e () : ℚ) := fun a b e =>
    Pole.ext (funext fun _ => Subtype.ext (sub_right_injective e))
  refine squeeze_zero_norm (fun a => ?_) (zero_div (ρ ^ N) ▸ (h.null.comp i.tendsto_cofinite).div_const (ρ ^ N))
  rw [le_div_iff₀ (pow_pos h.pos _)]
  exact mul_le_mul_of_nonneg_left (by simpa using h.aux N (a.e ()) 0) (norm_nonneg _)

theorem part_le (N : ℕ) (a : Pole p Unit) (b) : ‖part c N (a.add b)‖ ≤ ρ ^ deg b * (C / ρ ^ N) := by
  rw [h.part_apply, ← mul_div_assoc, le_div_iff₀ (pow_pos h.pos _), deg_eq]
  refine (mul_le_mul_of_nonneg_left (h.aux N (a.e ()) (b ())) (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.le _) (Real.rpow_nonneg h.pos.le _)

theorem dec (N : ℕ) : Dec D (part c N) :=
  ⟨ρ, h.pos, h.lt, C / ρ ^ N, div_nonneg h.nonneg (pow_pos h.pos _).le, fun b =>
    M.norm_le_iff.2 fun a => by rw [Div.mul_mon]; exact h.part_le N a b⟩

theorem norm_mul (hg : g ∈ D.hol) (k : ∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ ε) (N : ℕ) : ‖D.mul g (part c N)‖ ≤ ε * (C / ρ ^ N) := by
  rw [norm_le_iff_on hg h.pos h.lt] at k
  have h0 := h.pos
  have hC := h.nonneg
  have : 0 ≤ ε := le_trans (by positivity) (k 0)
  refine M.norm_le_iff.2 fun a => Ser.hasSum_norm_le ((h.dec N).hasSum hg a) (by positivity) fun b => ?_
  grw [_root_.norm_mul, h.part_le, ← mul_assoc, k]

theorem pow_part (N : ℕ) : D.mul (tt D ^ N) (part c N) = part c 0 := by
  rw [show tt D ^ N = D.mon fun _ => N from funext fun x => by rw [mon_eq, ← tt_pow]; rfl]
  ext a
  rw [Div.mul_mon, h.part_apply, h.part_apply]
  simp [Pole.add, Ser.coe_nat]

theorem mul_apply (N : ℕ) (a : Pole p Unit) : D.mul f (part c N) a = if (N - a.e () : ℚ) = 0 then 1 else 0 := by
  rw [← ((h.dec N).hasSum h.mem a).tsum_eq, ← h.eq]
  simp [h.part_apply, Pole.add, sub_sub]

theorem kill : D.mul f (part c 0) = 0 := by
  ext a
  simp [h.mul_apply, (a.pos ()).ne']

theorem mul_part {N : ℕ} (hN : 0 < N) : D.mul f (part c N) = .single (pole hN) := by
  ext a
  rw [h.mul_apply, M.single_apply]
  congr 1
  exact propext ⟨fun e => Pole.ext (funext fun _ => Subtype.ext (sub_eq_zero.1 e).symm), fun e => e ▸ sub_self _⟩

theorem congr {g' : X → ℂ_[p]} (hg' : g' ∈ D.hol) (e : g - g' ∈ D.ideal fun _ : Unit => f) :
    D.mul g (part c 0) = D.mul g' (part c 0) := (h.dec 0).congr (fun _ => h.mem) (fun _ => h.kill) hg' e

theorem rad_ne {x : X} (hx : f x = 0) : D.rad x ≠ ρ := fun hr => by
  have : NonarchimedeanRing ℂ_[p] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  set t := D.T x ()
  have nt (a) : ‖t a‖ = ρ ^ ((a : ℚ) : ℝ) := by rw [norm_addChar, ← rad_eq, hr]
  have t0 (a) : t a ≠ 0 := norm_pos_iff.1 (nt a ▸ Real.rpow_pos_of_pos h.pos _)
  obtain ⟨τ, h1, h2⟩ : ∃ τ : ℚ → ℂ_[p], (∀ a b : PInvertedNaturals p, τ (a - b) = t a / t b) ∧
      ∀ e, (¬ ∃ a : PInvertedNaturals p × PInvertedNaturals p, (a.1 - a.2 : ℚ) = e) → τ e = 0 := by
    have F : Function.FactorsThrough (fun a : PInvertedNaturals p × PInvertedNaturals p => t a.1 / t a.2) fun a => (a.1 - a.2 : ℚ) := fun a b e => by
      simp only [div_eq_div_iff (t0 _) (t0 _), ← AddChar.map_add_eq_mul]
      exact congrArg t (Subtype.ext (sub_eq_sub_iff_add_eq_add.1 e))
    exact ⟨_, fun a b => F.extend_apply 0 (a, b), fun e k => Function.extend_apply' _ _ _ k⟩
  have H (e : ℚ) : ‖τ e‖ ≤ ρ ^ (e : ℝ) ∧ ∀ b : PInvertedNaturals p, t b * τ (e - b) = τ e := by
    by_cases k : ∃ a : PInvertedNaturals p × PInvertedNaturals p, (a.1 - a.2 : ℚ) = e
    · obtain ⟨a, rfl⟩ := k
      refine ⟨by rw [h1, norm_div, nt, nt, Rat.cast_sub, Real.rpow_sub h.pos], fun b => ?_⟩
      rw [sub_sub, ← Subsemiring.coe_add, h1, h1, AddChar.map_add_eq_mul]
      field_simp [t0 b]
    · rw [h2 e k]
      refine ⟨by simpa using Real.rpow_nonneg h.pos.le _, fun b => ?_⟩
      rw [h2 _ fun ⟨a, ha⟩ => k ⟨(a.1 + b, a.2), by push_cast; linarith⟩, mul_zero]
  have S : Summable fun e => c e * τ e := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun e => by grw [_root_.norm_mul, (H e).1]) h.null)
  have S2 := ((isSeries_coeff h.mem).sum x).mul_of_nonarchimedean S.hasSum
  let E : ℚ × (Unit → PInvertedNaturals p) ≃ (Unit → PInvertedNaturals p) × ℚ :=
    ⟨fun a => (a.2, a.1 - a.2 ()), fun a => (a.2 + a.1 (), a.1), fun a => by simp, fun a => by simp⟩
  rw [hx, zero_mul, ← E.hasSum_iff] at S2
  have S3 : HasSum (fun a : ℚ × (Unit → PInvertedNaturals p) => τ a.1 * (D.coeff f a.2 * c (a.1 - a.2 ()))) 0 :=
    S2.congr_fun fun a => by rw [← (H a.1).2 (a.2 ())]; simp [E, mon_eq, t]; ring
  have := S3.summable.tsum_prod.symm.trans S3.tsum_eq
  have τ0 : τ 0 = 1 := by simpa using h1 0 0
  simp [tsum_mul_left, h.eq, τ0] at this

end Inv

theorem near_geom {n : ℕ} (hn : 0 < n) {w : X → ℂ_[p]} (hw : w ∈ D.int) (hε : ∀ x, ‖w x‖ ≤ ε) {k : ℕ} (hk : 0 < k) :
    ∃ B ∈ D.int, B * (tt D ^ n - w) + w ^ k = tt D ^ (n * k) ∧
      D.Near (fun _ => tt D ^ n - w) (ε ^ k) (pole (Nat.mul_pos hn hk)) (.of fun _ _ => B) := by
  obtain ⟨B, hB, e⟩ : ∃ B ∈ D.int, B * (tt D ^ n - w) + w ^ k = tt D ^ (n * k) :=
    ⟨∑ i ∈ Finset.range k, (tt D ^ n) ^ i * w ^ (k - 1 - i),
      sum_mem fun i _ => mul_mem (pow_mem (pow_mem tt_mem _) _) (pow_mem hw _), by rw [geom_sum₂_mul]; ring⟩
  refine ⟨B, hB, e, pow_nonneg ((norm_nonneg _).trans (hε D.nonempty.some)) _, fun _ _ => hB, fun _ x => ?_⟩
  rw [pows, pole, ← tt_pow, ← Pi.pow_apply, ← e]
  simpa [Matrix.mulVec, dotProduct] using pow_le_pow_left₀ (norm_nonneg _) (hε x) k

theorem Inv.key (h : Inv D ρ C f c) {n : ℕ} (hn : 0 < n) {w r : X → ℂ_[p]} (hw : w ∈ D.int) (hε : ∀ x, ‖w x‖ ≤ ε)
    (lt : ε < ρ ^ n) (hP : D.IsSys fun _ => tt D ^ n - w) (hr : r ∈ D.int) (hg : g ∈ D.hol) (e : r * f = g * (tt D ^ n - w)) :
    D.mul r (D.inv fun _ => tt D ^ n - w) = D.mul g (part c 0) := by
  obtain ⟨G, hG⟩ := exists_bound hg h.lt
  have e0 := (norm_nonneg _).trans (hε D.nonempty.some)
  have r0 := pow_pos h.pos n
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one e0 (lt.trans_le (pow_le_one₀ h.pos.le h.lt.le))).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg e0 r0.le) ((div_lt_one r0).2 lt)).const_mul (G * C))
  rw [mul_zero, add_zero] at l
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto l ((eventually_gt_atTop 0).mono fun k hk => ?_)))
  obtain ⟨B, hB, eB, nB⟩ := near_geom hn hw hε hk
  have d := h.dec (n * k)
  have m := mul_mem hg (pow_mem (mem_hol hw) k)
  have m' := mul_mem (mem_hol hB) h.mem
  rw [← h.pow_part (n * k), ← d.mul_mul hg (pow_mem tt_mem _),
    show g * tt D ^ (n * k) = r * (B * f) + g * w ^ k by linear_combination -g * eB - B * e,
    d.add_mul (mul_mem (mem_hol hr) m') m, d.mul_mul (mem_hol hr) m', d.mul_mul (mem_hol hB) h.mem,
    h.mul_part (Nat.mul_pos hn hk), ← sub_sub]
  refine norm_sub_le_of_le (Symb.norm_mul_sub hr (by simpa using hP.norm_inv_sub nB))
    ((h.norm_mul (ε := G * ε ^ k) m (fun x hx => ?_) _).trans_eq (by rw [div_pow, pow_mul]; ring))
  exact norm_mul_le_of_le (hG x hx) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hε x) k)

theorem inv_mul {P Q : X → ℂ_[p]} (hP : D.IsSys fun _ => P) (hQ : D.IsSys fun _ => Q) :
    (D.IsSys fun _ => Q * P) ∧ (D.inv fun _ => P) = D.mul Q (D.inv fun _ => Q * P) := by
  have s : D.IsSys fun _ => Q * P := by
    obtain ⟨P, rfl⟩ : ∃ P' : D.int, P'.1 = P := ⟨⟨P, hP.1 ()⟩, rfl⟩
    obtain ⟨Q, rfl⟩ : ∃ Q' : D.int, Q'.1 = Q := ⟨⟨Q, hQ.1 ()⟩, rfl⟩
    rw [← Subring.coe_mul]
    rw [isSys_iff] at hP hQ ⊢
    refine (le_inf hQ hP).trans ?_
    rw [← Ideal.radical_mul]
    refine Ideal.radical_mono ?_
    simp only [Set.range_const, Ideal.span_pair_mul_span_pair, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl rfl)), Ideal.mul_mem_right _ _ (Ideal.subset_span (.inl rfl)),
      Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl rfl)), Ideal.subset_span (.inr rfl)⟩
  have e : (Matrix.diagonal fun _ : Unit => Q).mulVec (fun _ => P) = fun _ => Q * P := funext (Matrix.mulVec_diagonal _ _)
  have := inv_eq_mul_det hP.1 (Symb.diag_mem hQ.1) (e ▸ s)
  rw [e] at this
  exact ⟨s, by simpa using this⟩

theorem Inv.res_eq (h : Inv D ρ C f c) {n : ℕ} (hn : 0 < n) {w : X → ℂ_[p]} (hw : w ∈ D.hol) (hε : ∀ x, ‖w x‖ ≤ ε)
    (lt : ε < ρ ^ n) (e : g * (tt D ^ n - w) ∈ D.ideal fun _ : Unit => f) {β : M p Unit} (hβ : D.IsRes (fun _ => f) g β) :
    β = D.mul g (part c 0) := by
  have e1 := lt.trans_le (pow_le_one₀ h.pos.le h.lt.le)
  replace hw : w ∈ D.int := mem_int.2 ⟨hw, fun x => (hε x).trans e1.le⟩
  have hP : D.IsSys fun _ => tt D ^ n - w := by
    obtain ⟨B, -, -, k⟩ := near_geom hn hw hε one_pos
    exact ⟨fun _ => sub_mem (pow_mem tt_mem _) hw, _, by simpa, _, _, k⟩
  have key := fun {r g} => h.key (r := r) (g := g) hn hw hε lt hP
  generalize tt D ^ n - w = P at *
  obtain ⟨-, hg, Q, u, A, hQ, hA, hu, eA, eQ, rfl⟩ := hβ
  obtain ⟨Q, rfl⟩ : ∃ Q', Q = fun _ => Q' := ⟨Q (), rfl⟩
  obtain ⟨B, hB, eB⟩ := mem_ideal e
  have mu : u ∈ D.hol := by simpa using add_mem (ReciprocityFractions.toHol hu (sys_hol hQ)) (one_mem _)
  replace eA : u * Q = A () () * f := by simpa [Matrix.mulVec, dotProduct] using eA ()
  have m := mul_mem hB mu
  have : D.mul (g * A.det) (D.inv fun _ => Q) = D.mul (B * u) (D.inv fun _ => P) := by
    have d := dec_inv (inv_mul hP hQ).1
    rw [(inv_mul hQ hP).2, (inv_mul hP hQ).2, mul_comm P Q, ← d.mul_mul m (sys_hol hQ ()),
      ← d.mul_mul (mul_mem hg (ReciprocityFractions.det_hol hA)) (sys_hol hP ()), Matrix.det_unique]
    congr 1
    show g * A () () * P = _
    linear_combination A () () * eB - B * eA
  obtain ⟨j, r, hr, k⟩ := hP.exists_rem hP.1 m fun _ => exists_pow_mul_mem_integers₂ _
  obtain ⟨q, hq, eq⟩ := mem_ideal k
  refine smul_right_injective _ (pow_ne_zero j (Div.p_ne (p := p))) ?_
  dsimp only
  rw [this, ← (dec_inv hP).smul_mul _ m, inv_congr hP (mem_hol hr) k, ← (h.dec 0).smul_mul _ hg,
    key (g := (p : ℂ_[p]) ^ j • (g * u) - q * f) hr (sub_mem (smul_hol _ (mul_mem hg mu)) (mul_mem hq h.mem))]
  · refine h.congr (smul_hol _ hg) (ReciprocityFractions.ofEq (sub_mem (ideal_smul ((p : ℂ_[p]) ^ j) (ReciprocityFractions.kills hu eQ)) (ideal_mul hq (ideal_gen ()))) ?_)
    simp only [Algebra.smul_def]; ring
  · simp only [Algebra.smul_def] at eq ⊢
    linear_combination -f * eq - algebraMap ℂ_[p] (X → ℂ_[p]) (p ^ j) * u * eB

theorem idem_pow {N : Submodule D.hol (X → ℂ_[p])} (hg : g ∈ D.hol) (h : g * g - g ∈ N) (n : ℕ) : g ^ (n + 1) - g ∈ N := by
  induction n with
  | zero => simp
  | succ n ih => exact ReciprocityFractions.ofEq (add_mem (ReciprocityFractions.lmul hg ih) h) (by ring)

variable [TopologicalSpace V] {v : V → X}

theorem cont_rad {f} (hv : D.IsZeros f v) : Continuous fun a => D.rad (v a) := by
  simpa only [rad_eq] using (hv.cont () 1).norm

theorem Inv.gap (h : Inv D ρ C f c) (hv : D.IsZeros (fun _ => f) v) : ∀ᶠ r in 𝓝 ρ, ∀ a, D.rad (v a) ≠ r := by
  obtain ⟨R, h1, h2⟩ := exists_between h.lt
  filter_upwards [gt_mem_nhds h1, ((hv.proper R h2).image (cont_rad hv)).isClosed.compl_mem_nhds (x := ρ)
    fun ⟨a, _, e⟩ => h.rad_ne (hv.zero () a) e] with r k k' a e
  exact k' ⟨a, e.le.trans k.le, e⟩

theorem Inv.fractionHypotheses_indicator_of_isZeros (h : Inv D ρ C f c) (hv : D.IsZeros (fun _ => f) v) :
    D.FractionHypotheses (fun _ => f) v (Set.indicator {a | D.rad (v a) < ρ} 1) 1 1 := by
  have e : {a | D.rad (v a) < ρ} = {a | D.rad (v a) ≤ ρ} := Set.ext fun a => (h.rad_ne (hv.zero () a)).le_iff_lt.symm
  have k : IsClopen {a | D.rad (v a) < ρ} := ⟨e ▸ isClosed_le (cont_rad hv) continuous_const, isOpen_lt (cont_rad hv) continuous_const⟩
  exact ⟨hv, (LocallyConstant.charFn ℂ_[p] k).2,
    .intro' (e ▸ hv.proper ρ h.lt) k.1 fun a ha => Set.indicator_of_notMem ha _, one_mem _, one_mem _, by simp⟩

theorem Inv.frac_eq (h : Inv D ρ C f c) (hv : D.IsZeros (fun _ => f) v) :
    D.frac (fun _ => f) v (Set.indicator {a | D.rad (v a) < ρ} 1) 1 1 = part c 0 := by
  obtain ⟨e, g, -, he, ev, eg, res⟩ := (h.fractionHypotheses_indicator_of_isZeros hv).isFrac
  replace res := res.congr (g' := e) (ReciprocityFractions.ofEq (neg_mem eg) (by ring))
  replace ev (a) : e (v a) = if D.rad (v a) < ρ then 1 else 0 := by simpa [Set.indicator_apply] using congrFun ev a
  have ee := hv.step_unique (hv.step_mul he he) he (funext fun a => by simp +contextual [ev])
  obtain ⟨δ, hδ, G⟩ := (nhds_basis_Icc_pos ρ).eventually_iff.1 ((h.gap hv).and (Ioo_mem_nhds h.pos h.lt))
  have δ2 : ρ - δ ≤ ρ + δ := by linarith
  have gap (a) (k : D.rad (v a) ≤ ρ + δ) : D.rad (v a) < ρ - δ := not_le.1 fun k' => (G ⟨k', k⟩).1 a rfl
  trans D.mul e (part c 0)
  · obtain ⟨l, l1, l2⟩ := Ser.exists_norm_btwn p (G ⟨le_rfl, δ2⟩).2.1 (sub_lt_self ρ hδ)
    have l0 := (G ⟨le_rfl, δ2⟩).2.1.trans l1
    obtain ⟨P, hP, eP⟩ := he.fin
    obtain ⟨n, r, hr, k⟩ := ReciprocityFractions.pow_mem_pos hv hP (smul_hol l⁻¹ (mul_mem he.mem tt_mem)) fun a _ => by
      by_cases k : D.rad (v a) < ρ
      · simpa [ev, k, tt, ← rad_eq, inv_mul_lt_one₀ l0] using (gap a (by linarith)).trans l1
      · simp [ev, k]
    obtain ⟨y, hy, z, hz, k⟩ := Submodule.mem_sup.1 k
    refine h.res_eq n.succ_pos (smul_hol (l ^ (n + 1) * (p : ℂ_[p])) (mem_hol hr)) (fun x => ?_)
      (pow_lt_pow_left₀ l2 l0.le n.succ_ne_zero) (ReciprocityFractions.ofEq (sub_mem
        (ideal_smul (l ^ (n + 1)) (add_mem (ideal_mul he.mem hy) (ReciprocityFractions.kills hz eP)))
        (ideal_mul (pow_mem tt_mem (n + 1)) (idem_pow he.mem ee (n + 1)))) ?_) res
    · simpa using norm_mul_le_of_le (norm_mul_le_of_le (norm_pow l (n + 1)).le Div.p_lt.le) (le_one hr x)
    · have := norm_pos_iff.1 l0
      rw [← mul_add, k]; ext x; simp [mul_pow]; field_simp; ring
  have m := sub_mem (one_mem _) he.mem
  suffices D.mul (1 - e) (part c 0) = 0 by simpa [this] using ((h.dec 0).add_mul m he.mem).symm
  obtain ⟨B, hB⟩ := exists_bound m h.lt
  refine norm_le_zero_iff.1 (ge_of_tendsto (f := fun ε => B * ε * (C / ρ ^ 0)) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε hε => ?_))
  obtain ⟨n, u, hu, mu, k⟩ := ReciprocityFractions.pow_near hv hv.mem m (lt_add_of_pos_right ρ hδ) (G ⟨δ2, le_rfl⟩).2.2 hε fun a k _ => by
    simp [ev, (gap a k).trans (sub_lt_self ρ hδ)]
  have m' := mul_mem m (sub_mem (pow_mem m n) mu)
  rw [sup_idem] at hu
  rw [h.congr m' (ReciprocityFractions.ofEq (sub_mem (ideal_mul m hu) (idem_pow m (ReciprocityFractions.ofEq ee (by ring)) n)) (by ring))]
  exact h.norm_mul m' (fun x hx => norm_mul_le_of_le (hB x hx) (k x hx)) 0

end ArtinSoluble.C.Rec.CauchyFormula
