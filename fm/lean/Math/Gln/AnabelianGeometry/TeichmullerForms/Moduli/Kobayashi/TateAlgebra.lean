import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi.Padic
open PowerSeries Filter Topology
open scoped NNReal

theorem exists_last_max {a : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝 0)) {i : ℕ} (hi : 0 < a i) :
    ∃ d, (∀ n, a n ≤ a d) ∧ ∀ n > d, a n < a d := by
  have hs : {n | a i ≤ a n}.Finite := by
    simpa [← Nat.cofinite_eq_atTop] using ha.eventually_lt_const hi
  obtain ⟨d, hd, h⟩ := Set.exists_max_image _ (fun n => toLex (a n, n)) hs ⟨i, le_refl (a i)⟩
  simp only [Set.mem_ofPred_eq, Prod.Lex.toLex_le_toLex] at hd h
  exact ⟨d, fun n => by grind, fun n hn => by grind⟩

theorem exists_forall_le_mul {a : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝 0)) {d : ℕ} (hd : ∀ n > d, a n < a d) :
    ∃ θ ∈ Set.Ioo (0 : ℝ≥0) 1, ∀ n > d, a n ≤ θ * a d := by
  have h0 : 0 < a d := (hd _ d.lt_succ_self).pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually_le_const (half_pos h0))
  refine ⟨max (a d / 2) ((Finset.Ioo d N).sup a) / a d, ⟨by positivity, (div_lt_one h0).2 <|
    max_lt (half_lt_self h0) <| (Finset.sup_lt_iff h0).2 fun n hn => hd n (Finset.mem_Ioo.1 hn).1⟩, fun n hn => ?_⟩
  rw [div_mul_cancel₀ _ h0.ne', le_max_iff]
  exact (le_or_gt N n).imp (hN n) fun h => Finset.le_sup (Finset.mem_Ioo.2 ⟨hn, h⟩)

variable {𝕜 : Type} [NormedField 𝕜] {r : ℝ≥0} {f g : 𝕜⟦X⟧}

def term (r : ℝ≥0) (f : 𝕜⟦X⟧) (n : ℕ) : ℝ≥0 := ‖coeff n f‖₊ * r ^ n

def gauss (r : ℝ≥0) (f : 𝕜⟦X⟧) : ℝ≥0 := ⨆ n, term r f n

structure HasDegree (r : ℝ≥0) (f : 𝕜⟦X⟧) (d : ℕ) : Prop where
  le : ∀ n, term r f n ≤ term r f d
  lt : ∀ n > d, term r f n < term r f d

theorem HasDegree.pos {d : ℕ} (h : HasDegree r f d) : 0 < term r f d := (h.lt _ d.lt_succ_self).pos

theorem gauss_eq {d : ℕ} (h : ∀ n, term r f n ≤ term r f d) : gauss r f = term r f d :=
  le_antisymm (ciSup_le h) (le_ciSup ⟨_, Set.forall_mem_range.2 h⟩ d)

theorem gauss_C (c : 𝕜) : gauss r (C c) = ‖c‖₊ :=
  (gauss_eq (d := 0) fun n => by cases n <;> simp [term]).trans (by simp [term])

theorem term_mul_term (i j : ℕ) : term r f i * term r g j = ‖coeff i f * coeff j g‖₊ * r ^ (i + j) := by
  simp only [term, nnnorm_mul]; ring

variable [IsUltrametricDist 𝕜]

variable (𝕜 r) in
def tate : Subring 𝕜⟦X⟧ := IsRestricted.subring r

theorem mem_tate : f ∈ tate 𝕜 r ↔ Tendsto (term r f) atTop (𝓝 0) :=
  (isRestricted_iff' _ f).trans (NNReal.tendsto_coe (m := term r f) (x := 0))

theorem C_mem (c : 𝕜) : C c ∈ tate 𝕜 r := isRestricted_C _ c

theorem term_le_gauss (hf : f ∈ tate 𝕜 r) (n : ℕ) : term r f n ≤ gauss r f :=
  le_ciSup (mem_tate.1 hf).bddAbove_range n

theorem term_add_le (n : ℕ) : term r (f + g) n ≤ max (term r f n) (term r g n) := by
  simp only [term, map_add, ← max_mul]
  gcongr ?_ * _
  exact IsUltrametricDist.nnnorm_add_le_max ..

theorem term_sub_le (n : ℕ) : term r (f - g) n ≤ max (term r f n) (term r g n) := by
  simpa [term, sub_eq_add_neg] using term_add_le (r := r) (f := f) (g := -g) n

theorem term_derivative_le (n : ℕ) : term r (derivative f) n * r ≤ term r f (n + 1) := by
  rw [term, term, coeff_derivative, mul_assoc, ← pow_succ, nnnorm_mul, ← Nat.cast_succ]
  gcongr ?_ * _
  exact mul_le_of_le_one_right' (IsUltrametricDist.nnnorm_natCast_le_one ..)

theorem gauss_derivative_le (hf : f ∈ tate 𝕜 r) : gauss r (derivative f) * r ≤ gauss r f :=
  NNReal.iSup_mul_le fun n => (term_derivative_le n).trans (term_le_gauss hf _)

variable (hr : 0 < r)
include hr

theorem derivative_mem (hf : f ∈ tate 𝕜 r) : derivative f ∈ tate 𝕜 r := by
  have := ((mem_tate.1 hf).comp (tendsto_add_atTop_nat 1)).div_const r
  rw [zero_div] at this
  exact mem_tate.2 <| tendsto_nhds_bot_mono' this fun n => (le_div_iff₀ hr).2 (term_derivative_le n)

theorem exists_hasDegree (hf : f ∈ tate 𝕜 r) (h0 : f ≠ 0) : ∃ d, HasDegree r f d := by
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero_iff_ne_zero.2 h0
  obtain ⟨d, h, h'⟩ := exists_last_max (mem_tate.1 hf) (i := i) (mul_pos (nnnorm_pos.2 hi) (pow_pos hr i))
  exact ⟨d, h, h'⟩

theorem gauss_pos (hf : f ∈ tate 𝕜 r) (h0 : f ≠ 0) : 0 < gauss r f :=
  (exists_hasDegree hr hf h0).elim fun d hd => hd.pos.trans_le (term_le_gauss hf d)

theorem gauss_mul (hf : f ∈ tate 𝕜 r) (hg : g ∈ tate 𝕜 r) : gauss r (f * g) = gauss r f * gauss r g := by
  rcases eq_or_ne f 0 with rfl | f0
  · simp [gauss, term]
  rcases eq_or_ne g 0 with rfl | g0
  · simp [gauss, term]
  obtain ⟨d, hd⟩ := exists_hasDegree hr hf f0
  obtain ⟨e, he⟩ := exists_hasDegree hr hg g0
  have h : term r (f * g) (d + e) = term r f d * term r g e := by
    rw [term_mul_term, term, coeff_mul]
    congr 1
    refine (NormedField.valuation (K := 𝕜)).map_sum_eq_of_lt (j := (d, e)) (by simp) fun ⟨i, j⟩ h => ?_
    simp only [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq] at h
    have : term r f i * term r g j < term r f d * term r g e := by
      rcases (by omega : d < i ∨ e < j) with h | h
      · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hd.lt i h) (he.le j) bot_le he.pos
      · exact mul_lt_mul' (hd.le i) (he.lt j h) bot_le hd.pos
    rw [term_mul_term, term_mul_term, h.1] at this
    exact lt_of_mul_lt_mul_right' this
  rw [gauss_eq hd.le, gauss_eq he.le, ← h]
  refine gauss_eq fun n => ?_
  rw [h, term, ← le_div_iff₀ (pow_pos hr n), coeff_mul]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun p hp => ?_
  rw [le_div_iff₀ (pow_pos hr n), ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, ← term_mul_term]
  exact mul_le_mul' (hd.le _) (he.le _)

def gaussValuation : Valuation (tate 𝕜 r) ℝ≥0 where
  toFun f := gauss r f.1
  map_zero' := by simp [gauss, term]
  map_one' := by simpa using gauss_C (r := r) (1 : 𝕜)
  map_mul' f g := gauss_mul hr f.2 g.2
  map_add_le_max' f g := ciSup_le fun n =>
    (term_add_le n).trans (max_le_max (term_le_gauss f.2 n) (term_le_gauss g.2 n))

theorem exists_contraction {I : Ideal (tate 𝕜 r)} {g : tate 𝕜 r} (hg : g ∈ I) {d : ℕ} (hd : HasDegree r g.1 d)
    (hI : ∀ f ∈ I, ∀ e, HasDegree r f.1 e → d ≤ e) {θ B : ℝ≥0} (hθ : ∀ n > d, term r g.1 n ≤ θ * term r g.1 d)
    (N : ℕ) {f : tate 𝕜 r} (hf : f ∈ I) (hB : ∀ n, term r f.1 n ≤ B) (hN : ∀ n ≥ d + N, term r f.1 n ≤ θ * B) :
    ∃ q, ∀ n, term r (f - q * g).1 n ≤ θ * B := by
  induction N generalizing f with
  | zero =>
    refine ⟨0, fun n => ?_⟩
    rw [zero_mul, sub_zero]
    by_cases h0 : f.1 = 0
    · simp [term, h0]
    obtain ⟨e, he⟩ := exists_hasDegree hr f.2 h0
    exact (he.le n).trans (hN e (hI f hf e he))
  | succ N ih =>
    have h0 : coeff d g.1 ≠ 0 := fun h => by simpa [term, h] using hd.pos
    let c := coeff (d + N) f.1 / coeff d g.1
    let q : tate 𝕜 r := ⟨monomial N c, isRestricted_monomial _ N c⟩
    have hq (n) : coeff n (q * g).1 = if N ≤ n then c * coeff (n - N) g.1 else 0 := by
      simp [q, monomial_eq_C_mul_X_pow, mul_assoc, coeff_X_pow_mul']
    have key (n) (η : ℝ≥0) (h : term r g.1 (n - N) ≤ η * term r g.1 d) : term r (q * g).1 n ≤ η * B := by
      rw [term, hq]
      split_ifs with hn
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_sub_cancel] at h ⊢
        calc _ = ‖c‖₊ * r ^ N * term r g.1 n := by rw [term, nnnorm_mul]; ring
          _ ≤ ‖c‖₊ * r ^ N * (η * term r g.1 d) := by gcongr
          _ = η * (‖c * coeff d g.1‖₊ * r ^ (d + N)) := by rw [term, nnnorm_mul]; ring
          _ ≤ η * B := by rw [div_mul_cancel₀ _ h0]; gcongr; exact hB _
      · simp
    obtain ⟨q', h⟩ := ih (I.sub_mem hf (I.mul_mem_left q hg))
      (fun n => (term_sub_le n).trans (max_le (hB n) (by simpa using key n 1 (by simpa using hd.le _))))
      fun n hn => by
        rcases hn.eq_or_lt with rfl | hn
        · rw [term, AddSubgroupClass.coe_sub, map_sub, hq]; simp [c, h0]
        · exact (term_sub_le n).trans (max_le (hN n hn) (key n θ (hθ _ (by omega))))
    exact ⟨q + q', by rwa [add_mul, ← sub_sub]⟩

variable [CompleteSpace 𝕜]

theorem exists_limit (q : ℕ → tate 𝕜 r) {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ i j, i ≤ j → gaussValuation hr (q i - q j) ≤ ε i) : ∃ p, ∀ i, gaussValuation hr (q i - p) ≤ ε i := by
  replace h (n i j) (hij : i ≤ j) : ‖coeff n (q i).1 - coeff n (q j).1‖₊ * r ^ n ≤ ε i :=
    (term_le_gauss (q i - q j).2 n).trans (h i j hij)
  have (n : ℕ) : CauchySeq fun i => coeff n (q i).1 :=
    cauchySeq_of_le_tendsto_0' (fun i => (ε i / r ^ n : ℝ≥0))
      (fun i j hij => by rw [dist_eq_norm]; exact (le_div_iff₀ (pow_pos hr n)).2 (h n i j hij))
      (by simpa using NNReal.tendsto_coe.2 (hε.div_const (r ^ n)))
  choose a ha using fun n => cauchySeq_tendsto_of_complete (this n)
  have key (i n) : term r ((q i).1 - PowerSeries.mk a) n ≤ ε i := by
    rw [term, map_sub, coeff_mk]
    exact le_of_tendsto (((ha n).const_sub _).nnnorm.mul_const _) (eventually_atTop.2 ⟨i, h n i⟩)
  refine ⟨⟨PowerSeries.mk a, mem_tate.2 <| tendsto_order.2 ⟨by simp, fun η hη => ?_⟩⟩, fun i => ciSup_le (key i)⟩
  obtain ⟨i, hi⟩ := (hε.eventually_lt_const hη).exists
  filter_upwards [(mem_tate.1 (q i).2).eventually_lt_const hη] with n hn
  rw [← sub_sub_cancel (q i).1 (PowerSeries.mk a)]
  exact (term_sub_le n).trans_lt (max_lt hn ((key i n).trans_lt hi))

theorem dvd_of_tendsto {f g : tate 𝕜 r} (hg : 0 < gaussValuation hr g) {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε' : Antitone ε) (h : ∀ i, ∃ q, gaussValuation hr (f - q * g) ≤ ε i) : g ∣ f := by
  choose q hq using h
  obtain ⟨p, hp⟩ := exists_limit hr q (ε := fun i => ε i / gaussValuation hr g)
    (by simpa using hε.div_const _) fun i j hij => by
      rw [le_div_iff₀ hg, ← map_mul, show (q i - q j) * g = f - q j * g - (f - q i * g) by ring]
      exact Valuation.map_sub_le _ ((hq j).trans (hε' hij)) (hq i)
  refine ⟨p, sub_eq_zero.1 <| Subtype.ext <| by_contra fun h0 =>
    (gauss_pos hr (f - g * p).2 h0).not_ge <| ge_of_tendsto' hε fun i => ?_⟩
  rw [show f - g * p = f - q i * g + (q i - p) * g by ring]
  exact (gaussValuation hr).map_add_le (hq i) (by rw [map_mul, ← le_div_iff₀ hg]; exact hp i)

theorem isPrincipalIdealRing_tate : IsPrincipalIdealRing (tate 𝕜 r) := by
  classical
  refine ⟨fun I => ?_⟩
  rcases eq_or_ne I ⊥ with rfl | h0
  · exact bot_isPrincipal
  have H : ∃ d, ∃ g ∈ I, HasDegree r g.1 d := by
    obtain ⟨g, hg, h0⟩ := I.ne_bot_iff.1 h0
    exact (exists_hasDegree hr g.2 (by simpa)).imp fun d hd => ⟨g, hg, hd⟩
  obtain ⟨g, hg, hd⟩ := Nat.find_spec H
  obtain ⟨θ, ⟨θ0, θ1⟩, hθ⟩ := exists_forall_le_mul (mem_tate.1 g.2) hd.lt
  refine ⟨g, le_antisymm (fun f hf => Ideal.mem_span_singleton.2 ?_) (by simpa)⟩
  refine dvd_of_tendsto hr (hd.pos.trans_le (term_le_gauss g.2 _)) (ε := fun i => θ ^ i * (gaussValuation hr f + 1))
    (by simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one θ1).mul_const _)
    ((pow_right_anti₀ θ0.le θ1.le).mul_const' _) fun i => ?_
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨N, hN⟩ := eventually_atTop.1 <| (mem_tate.1 (f - q * g).2).eventually_le_const
      (show 0 < θ * (θ ^ i * (gaussValuation hr f + 1)) by positivity)
    obtain ⟨q', h⟩ := exists_contraction hr hg hd (fun f hf e he => Nat.find_min' H ⟨f, hf, he⟩) hθ N
      (I.sub_mem hf (I.mul_mem_left q hg)) (fun n => (term_le_gauss (f - q * g).2 n).trans hq)
      fun n hn => hN n (by omega)
    refine ⟨q + q', ?_⟩
    rw [add_mul, ← sub_sub, pow_succ', mul_assoc]
    exact ciSup_le h

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi.Padic
