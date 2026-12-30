import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Minkowski

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Poles
open Carrier Model Index Set

variable {I : Index} {X : Primes} {R : Carrier I} {L : MarkedPrimeParameters I X} (T : Theory I X) {a : I.K}

theorem logConductor_le (D : Poles L) (ha : 0 < a) (g : R.Hom D.Res) (w) (few : D.Q.card.val * L.P ≤ L.w) {p : I.P}
    (hp : p.log ≤ L.P + 1) : (D.total ha g w).logConductor p ≤ (8 * L.ℓ * L.w).log := by
  have hP := L.large_P.ofNat_le 2; have pℓ := L.ℓ_pos; have pw := L.w_pos
  have window q (h : q ∈ PrimeSet.window L.P) : q.log < 2 * L.P := by linarith [PrimeSet.log_le L.large_P h]
  have small b : ∀ q ∈ (D.sub ha).primes b, q.log < 2 * L.P := by
    rcases b with _ | _ | _
    exacts [fun q h => window q (D.subset q h), fun q h => by rw [PrimeSet.mem_single.1 h]; linarith [D.small],
      fun q h => window q (L.subset q h)]
  have sum b : ∀ᶠ i in I.𝒰, ∑ q ∈ ((D.sub ha).primes b).set i, Real.log q ≤ (((D.sub ha).primes b).set i).card * (2 * L.P).out i :=
    ((PrimeSet.eventually_forall _ (R := fun i k => Real.log k < (2 * L.P).out i)).2 fun q h =>
      q.is_log.eventually_lt (K.is_out _) (small b q h)).mono fun i h =>
        (Finset.sum_le_card_nsmul _ _ _ fun k m => (h k m).le).trans (nsmul_eq_mul ..).le
  have card b := (((D.sub ha).primes b).is_card ((D.ext ha g).few b)).mul (2 * L.P).is_out
  have l₁ : L.primes.card.val * L.P ≤ L.ℓ * L.w := (le_div_iff₀ L.P_pos).1 <|
    (K.log_le_log_iff (N.val_pos.2 (L.primes.card_pos L.few)) (by positivity)).1 (L.primes.logCard_eq L.few ▸ L.logCard_le)
  have l₂ := (div_lt_one L.P_pos).1 L.slight_logU_div.lt_one
  have l₃ : 5 * L.P ≤ L.w := by simpa using L.pow_le_w 5 1
  have := ((I.isTameRepresentative_logU.add p.is_log).add ((card none).add ((card true).add (card false)))).eventually_lt (8 * L.ℓ * L.w).is_out <| by
    have : (PrimeSet.single D.p₁).card.val ≤ 1 := (K.log_le_log_iff (N.val_pos.2 (PrimeSet.card_pos _ (by simp))) one_pos).1 <| by
      rw [← PrimeSet.logCard_eq _ (by simp)]; simp
    simp only [sub_primes, Option.elim, base_primes, cond]
    nlinarith [L.large_ℓ.one_le]
  replace : ∀ᶠ i in I.𝒰, Real.log (Real.log (I.U i) + Real.log (p.out i) + ∑ b, ∑ q ∈ ((D.sub ha).primes b).set i, Real.log q) ∈
      Icc 0 (Real.log ((8 * L.ℓ * L.w).out i)) := by
    filter_upwards [this, sum none, sum true, sum false, I.is_one.eventually_lt I.isTameRepresentative_logU (by linarith [I.large_logU.ofNat_le 2])]
      with i lt s₁ s₂ s₃ one
    have : 0 ≤ Real.log (p.out i) + ∑ b, ∑ q ∈ ((D.sub ha).primes b).set i, Real.log q := by positivity
    exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) (by rw [Fintype.sum_option, Fintype.sum_bool]; linarith)⟩
  exact ((K.is_log _).tame.of_le (this.mono fun _ h => (abs_of_nonneg h.1).trans_le h.2)).is.le (K.is_log _) (this.mono fun _ h => h.2)

theorem exists_flat {F : I.K → I.K} (hF : Internal F) (pos : ∀ δ, 0 ≤ F δ) {Δ₀ Δ₁ r C : I.K} (p₀ : 0 < Δ₀) (p₁ : 0 < Δ₁) (hr : 1 ≤ r)
    {J : I.N} (hJ : 0 < J) (room : Δ₀.log + J.val * r.log ≤ Δ₁.log) (le : ∀ Δ ∈ Ioc 0 Δ₁, Δ * F Δ.log ≤ C) :
    ∃ Δ, Δ₀ ≤ Δ ∧ r * Δ ≤ Δ₁ ∧ J.val * (r * Δ * F (r * Δ).log - Δ * F Δ.log) ≤ C := by
  have pr := K.log_nonneg hr
  let δ (j : I.N) := min (Δ₀.log + j.val * r.log) Δ₁.log
  have key j (h : j ≤ J) : ∃ Δ, 0 < Δ ∧ Δ₀ ≤ Δ ∧ Δ ≤ Δ₁ ∧ Δ.log = Δ₀.log + j.val * r.log ∧ (δ j).exp * F (δ j) = Δ * F Δ.log := by
    have l₁ : Δ₀.log + j.val * r.log ≤ Δ₁.log := le_trans (by gcongr) room
    have l₂ := mul_nonneg j.val_nonneg pr
    obtain ⟨c, pc, e⟩ := K.exists_log_eq (a := j.val * r.log) (b := Δ₁ / Δ₀) (by rw [abs_of_nonneg l₂, K.log_div p₁ p₀]; linarith)
    have p := mul_pos p₀ pc
    replace e : (Δ₀ * c).log = Δ₀.log + j.val * r.log := by rw [K.log_mul p₀ pc, e]
    exact ⟨_, p, (K.log_le_log_iff p₀ p).1 (by linarith), (K.log_le_log_iff p p₁).1 (by linarith), e,
      by simp only [δ, min_eq_left l₁]; rw [← e, K.exp_log p]⟩
  have : Internal fun j => (δ j).exp := Internal.exp (by fun_prop) fun j n =>
    le_trans (by gcongr; exact (min_le_right ..).trans (le_abs_self _)) (Δ₁.mul_log_le_logU n)
  obtain ⟨j, lt, h⟩ := J.exists_small_rise (fun j => (δ j).exp * F (δ j)) hJ (this.mul (by fun_prop))
  obtain ⟨Δ, p, l, -, e, E⟩ := key j lt.le
  obtain ⟨Δ', p', -, l', e', E'⟩ := key (j + 1) (N.add_one_le_iff.2 lt)
  obtain ⟨A, pA, -, -, -, EA⟩ := key 0 hJ.le
  obtain ⟨B, pB, -, lB, -, EB⟩ := key J le_rfl
  have e : Δ'.log = (r * Δ).log := by rw [e', K.log_mul (by linarith) p, e]; push_cast; ring
  obtain rfl : Δ' = r * Δ := by rw [← K.exp_log p', e, K.exp_log (by positivity)]
  exact ⟨Δ, l, l', by simp only [E, E', EA, EB] at h; linarith [le B ⟨pB, lB⟩, mul_nonneg pA.le (pos A.log)]⟩

theorem Bounds.mono {D : Poles L} {ha : 0 < a} {μ μ'} (h : D.Bounds T ha μ) (le : μ ≤ μ') : D.Bounds T ha μ' := by
  have this {w w'} (k : w ≤ w') : μ * ((w' - w) / L.w) ≤ μ' * ((w' - w) / L.w) :=
    mul_le_mul_of_nonneg_right le (div_nonneg (sub_nonneg.2 k) L.w_pos.le)
  exact ⟨h.pos.trans_le le, fun k => (h.h1_le k).trans le, fun ξ k l => (h.corank_le ξ k l).trans le,
    fun ξ k => (h.corank_neg ξ k).imp fun _ l => ⟨l.1, by linarith [l.2]⟩, fun a b c d => (h.h1_sub a b c d).trans (this b),
    fun ξ a b c d => (h.gap_le ξ a b c d).trans (this b)⟩

set_option maxHeartbeats 600000 in
theorem exists_ready (E : L.Efficient T) (D₀ : Poles L) {a₀ Δ₀ Δ₁ e : I.K} {J : I.N} (one : 1 ≤ a₀) (hP : 200 * a₀ ^ 2 ≤ L.P)
    (p₀ : 0 < Δ₀) (p₁ : 0 < Δ₁) (small : Δ₁ ≤ (800 * a₀)⁻¹) (hJ : 0 < J) (room : Δ₀.log + J.val * (2 * a₀ ^ 2).log ≤ Δ₁.log)
    (many : D₀.Q.card.val * (L.ℓ * L.m / L.w * (2 * a₀)) ≤ J.val * e) :
    ∃ (D : Poles L) (K : _), D.Q = D₀.Q ∧ D.p₁ = D₀.p₁ ∧ 2 * Δ₀ ≤ D.step 1 ∧
      ∀ {a} (ha : 0 < a), a ∈ Icc 1 a₀ → D.step a ≤ Δ₁ ∧ D.Ready T ha K e (200 * a₀ ^ 2 * L.ℓ) := by
  have pa : 0 < a₀ := by linarith
  have pc := D₀.card_pos; have pℓ := L.ℓ_pos; have pm := L.m_pos; have pw := L.w_pos
  let Z := T.piece L.B (L.w + L.m) a₀.log (200 * a₀ ^ 2)⁻¹
  let f δ (q : I.P) := (T.marking₂ q none δ).gap (T.loc.β (L.w + L.m)) (q.ofSize L.m • T.loc.β L.w ⊔ T.hat Z)
  have box (q : I.P) : q.ofSize L.m • T.loc.β L.w ⊔ T.hat Z ≤ T.hat (T.gen.β (L.w + L.m)) :=
    sup_le (by rw [T.hat_beta]; exact smul_β_le (by simp)) (T.hat_mono ((T.piece_le ..).trans (by simp)))
  obtain ⟨Δ, l₀, l₁, flat⟩ := exists_flat (F := fun δ => D₀.Q.family.mean (f δ)) (C := L.ℓ * L.m / L.w * (2 * a₀)) (by fun_prop)
    (fun _ => Family.mean_nonneg _ fun _ _ => Rank.gap_nonneg ..) p₀ p₁ (by nlinarith) hJ room fun Δ ⟨pΔ, le⟩ => by
      refine (le_div_iff₀' pΔ).1 (Family.mean_le _ fun q hq => ?_)
      have := E.bezout_at (w := L.w) (w' := L.w + L.m) a₀.log (q.ofSize_ne_zero L.m) (by linarith) (by simp)
        (by linarith [show L.m ≤ L.w by simpa [MarkedPrimeParameters.m] using L.pow_le_w 2 3]) (inv_anti₀ (by positivity) hP)
        (D₀.notMem q (D₀.Q.mem_family.1 hq)) (div_pos pΔ pa)
      rw [K.log_div pΔ pa, add_sub_cancel, add_sub_cancel_left] at this
      refine this.trans ?_
      replace le := le.trans small
      field_simp at le ⊢; linarith
  have pΔ := p₀.trans_le l₀
  let D : Poles L := { D₀ with Λ := D₀.Q.card.val * (a₀ * Δ), Λ_pos := by positivity }
  have hs a : D.step a = (a + a⁻¹) * (a₀ * Δ) := by simp only [step, depth, D]; field_simp
  refine ⟨D, Z, rfl, rfl, by rw [hs]; nlinarith, fun {a} ha ⟨a₁, a₂⟩ => ?_⟩
  have top : D.step a ≤ 2 * a₀ ^ 2 * Δ := by
    grw [hs, inv_le_one_of_one_le₀ a₁]; nlinarith [mul_pos pa pΔ]
  have B := D.block_sub ha; have ps := D.step_pos ha
  refine ⟨top.trans l₁, (D.bounds T ha E a₁ (le_trans (by gcongr) hP)).mono T (by gcongr), a₁, ?_, -(400 * a₀)⁻¹, ?_, ?_⟩
  · have low : Δ ≤ share a * D.step a := by rw [hs, share]; field_simp; nlinarith
    have this q : D.step a * D.miss T Z a none q ≤ 2 * a₀ ^ 2 * Δ * f (2 * a₀ ^ 2 * Δ).log q - Δ * f Δ.log q := by
      have m₁ := T.length_mono q none 0 _ (box q) pΔ low
      have m₂ := T.length_mono q none 0 _ (box q) ps top
      have e₁ := T.coker_deep q none (D.step a).log _ (box q) B.nonneg B.lt.le
      have e₂ := (T.marking₂ q none (D.step a).log).gap_sup (T.loc.β (L.w + L.m)) (T.deep (T.loc.β (L.w + L.m)) (share a))
        (q.ofSize L.m • T.loc.β L.w ⊔ T.hat Z)
      rw [sup_eq_left.2 T.deep_le, sup_comm (T.deep ..)] at e₂
      rw [add_comm (D.step a).log, ← K.log_mul (by unfold share; positivity) ps] at e₁
      simp only [T.hat_beta, zero_add] at m₁ m₂ e₁
      simp only [miss, f]
      linear_combination m₁ + m₂ - D.step a * (e₁ + e₂)
    replace := D₀.Q.family.mean_mono fun q _ => this q
    simp (disch := fun_prop) only [D₀.Q.family.mean_linear] at this
    refine le_of_mul_le_mul_left (le_trans ?_ many) (N.val_pos.2 hJ)
    have pJ := J.val_nonneg
    grw [← flat, ← this, step]
    exact le_of_eq (by simp only [D]; field_simp)
  · simp only [mul_inv] at small ⊢; linarith [inv_pos.2 pa]
  · have := T.map_piece_le (Marking.maps_dvd L.primes L.good 1 1 (div_pos ha pa) ((div_le_one pa).2 a₂)) a₀.log (t := L.w + L.m)
      (t' := L.w + L.m) (u := (200 * a₀ ^ 2)⁻¹) (u' := (150 * a * a₀)⁻¹) (by simp [Noise.map_le_iff]) (by field_simp; norm_num)
    rw [← Noise.smul_def, one_smul, K.log_div ha pa, add_sub_cancel, ← zero_add a.log] at this
    exact this.trans (D.leg_le_line T ha _ 0 (by field_simp; linarith))

end FiniteCoverTheory.DivisibilityMarkings.Poles
