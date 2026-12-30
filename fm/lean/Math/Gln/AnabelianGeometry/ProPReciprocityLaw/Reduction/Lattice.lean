import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Filter Topology

section
variable (p : ℕ) [Fact p.Prime] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] (ν : V → ℝ)

noncomputable def partialHeight (k : ℕ) (v : V) : ℝ := (p ^ k) ^ 2 * ν (((p : ℚ_[p]) ^ k)⁻¹ • v)

def HeightLE (v : V) (B : ℝ) : Prop := ∀ k, partialHeight p ν k v ≤ B

def IsPeriod (v : V) : Prop := ∃ B, HeightLE p ν v B

structure IsPadicFlat : Prop where
  nonneg : ∀ v, 0 ≤ ν v
  eq_of_norm_sub_le : ∀ v w, ‖v - w‖ ≤ 1 → ν v = ν w
  add_le : ∀ v w, ν (v + w) ≤ 2 * (ν v + ν w)
  zsmul_le : ∀ (n : ℤ) v, ν (n • v) ≤ n ^ 2 * ν v
  exists_forall_nsmul_eq : ∃ δ > 0, ∀ (n : ℕ) v, n ^ 2 * ν v < δ → ν (n • v) = n ^ 2 * ν v
  exists_partialHeight_eq : ∀ v k, ∃ w, ‖w - v‖ ≤ 1 ∧ partialHeight p ν k w = ν v

end

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
  {ν : V → ℝ} {v w : V} {B B' : ℝ}

theorem tendsto_prime_pow_smul (v : V) : Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k • v) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).zero_smul_const v

theorem exists_padicInt_div_pow {ι : Type*} [Fintype ι] (c : ι → ℚ_[p]) :
    ∃ (k : ℕ) (z : ι → ℤ_[p]), c = fun i => (z i : ℚ_[p]) / p ^ k := by
  obtain ⟨k, hk⟩ :=
    ((tendsto_prime_pow_smul (p := p) c).eventually (Metric.closedBall_mem_nhds 0 one_pos)).exists
  refine ⟨k, fun i => ⟨_, (norm_le_pi_norm _ i).trans (mem_closedBall_zero_iff.1 hk)⟩, ?_⟩
  simp [hp.out.ne_zero]

theorem HeightLE.mono (hv : HeightLE p ν v B) (hB : B ≤ B') : HeightLE p ν v B' :=
  fun k => (hv k).trans hB

theorem HeightLE.inv_pow_smul (hv : HeightLE p ν v B) (m : ℕ) :
    HeightLE p ν (((p : ℚ_[p]) ^ m)⁻¹ • v) (B / (p ^ m) ^ 2) := fun k => by
  have := hp.out.pos
  rw [le_div_iff₀ (by positivity)]
  refine (hv (k + m)).trans_eq' ?_
  rw [partialHeight, partialHeight, smul_smul, ← mul_inv, ← pow_add]
  ring

theorem HeightLE.map (hv : HeightLE p ν v B) {f : V →ₗ[ℚ_[p]] V} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ v, ν (f v) ≤ C * ν v) : HeightLE p ν (f v) (C * B) := fun k => by
  refine (mul_le_mul_of_nonneg_left (hv k) hC).trans' ?_
  rw [partialHeight, partialHeight, ← map_smul, mul_left_comm]
  gcongr
  exact hf _

namespace IsPadicFlat
variable (h : IsPadicFlat p ν)
include h

theorem map_zero : ν 0 = 0 := le_antisymm (by simpa using h.zsmul_le 0 0) (h.nonneg 0)

theorem nsmul_le (n : ℕ) (v : V) : ν (n • v) ≤ n ^ 2 * ν v := by
  simpa using h.zsmul_le n v

theorem continuous : Continuous ν :=
  Metric.continuous_iff.2 fun v ε hε => ⟨1, one_pos, fun w hw => by
    rwa [h.eq_of_norm_sub_le w v (dist_eq_norm w v ▸ hw.le), dist_self]⟩

def nullSpace : Submodule ℚ_[p] V where
  carrier := {v | ∀ c : ℚ_[p], ν (c • v) = 0}
  zero_mem' c := by rw [smul_zero, h.map_zero]
  add_mem' {v w} hv hw c :=
    le_antisymm (by simpa [hv c, hw c] using h.add_le (c • v) (c • w)) (h.nonneg _)
  smul_mem' a v hv c := by rw [smul_smul, hv]

theorem map_mem_nullSpace (hv : v ∈ h.nullSpace) {f : V →ₗ[ℚ_[p]] V} {C : ℝ}
    (hf : ∀ v, ν (f v) ≤ C * ν v) : f v ∈ h.nullSpace :=
  fun c => le_antisymm (by simpa [hv c] using hf (c • v)) (h.nonneg _)

theorem heightLE_zero (hv : v ∈ h.nullSpace) : HeightLE p ν v 0 := fun k => by
  rw [partialHeight, hv, mul_zero]

theorem nonneg_of_heightLE (hv : HeightLE p ν v B) : 0 ≤ B :=
  (mul_nonneg (sq_nonneg _) (h.nonneg _)).trans (hv 0)

theorem heightLE_add (hv : HeightLE p ν v B) (hw : HeightLE p ν w B') :
    HeightLE p ν (v + w) (2 * (B + B')) := fun k => by
  have h₁ := hv k
  have h₂ := hw k
  simp only [partialHeight, smul_add] at h₁ h₂ ⊢
  exact (mul_le_mul_of_nonneg_left (h.add_le _ _) (sq_nonneg _)).trans (by linarith)

theorem heightLE_sub (hv : HeightLE p ν v B) (hw : HeightLE p ν w B') :
    HeightLE p ν (v - w) (2 * (B + B')) := by
  simpa [sub_eq_add_neg] using
    h.heightLE_add hv (hw.map (f := (-1 : ℤ) • .id) (sq_nonneg _) (h.zsmul_le (-1)))

theorem heightLE_nsmul (hv : HeightLE p ν v B) (n : ℕ) : HeightLE p ν (n • v) (n ^ 2 * B) :=
  hv.map (f := n • .id) (sq_nonneg _) (h.nsmul_le n)

theorem exists_heightLE_sum {ι : Type*} {b : ι → V} (hb : ∀ i, IsPeriod p ν (b i)) (s : Finset ι) :
    ∃ B, ∀ (n : ℕ) (a : ι → ℕ), (∀ i, a i ≤ n) → HeightLE p ν (∑ i ∈ s, a i • b i) (n ^ 2 * B) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, fun n a _ => by simpa using h.heightLE_zero (zero_mem _)⟩
  | cons i s _ ih =>
    obtain ⟨B, hB⟩ := hb i
    obtain ⟨B', hB'⟩ := ih
    refine ⟨2 * (B + B'), fun n a ha => ?_⟩
    rw [Finset.sum_cons]
    refine (h.heightLE_add (h.heightLE_nsmul hB _) (hB' n a ha)).mono ?_
    have := h.nonneg_of_heightLE hB
    have : (a i : ℝ) ^ 2 * B ≤ n ^ 2 * B := by gcongr; exact ha i
    linarith

theorem mem_nullSpace_of_forall (hv : ∀ k : ℕ, ν (((p : ℚ_[p]) ^ k)⁻¹ • v) = 0) :
    v ∈ h.nullSpace := fun c => by
  obtain ⟨k, z, hz⟩ := exists_padicInt_div_pow fun _ : Unit => c
  rw [congr_fun hz (), div_eq_mul_inv, mul_smul]
  refine PadicInt.denseRange_natCast.induction_on (z ())
    (isClosed_eq (h.continuous.comp (continuous_subtype_val.smul continuous_const))
      continuous_const) fun n => le_antisymm ?_ (h.nonneg _)
  rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
  exact (h.nsmul_le _ _).trans_eq (by rw [hv, mul_zero])

theorem eventually_mem_nullSpace (B : ℝ) : ∀ᶠ v in 𝓝 0, HeightLE p ν v B → v ∈ h.nullSpace := by
  obtain ⟨δ, hδ, H⟩ := h.exists_forall_nsmul_eq
  have := hp.out.pos
  have ne (k : ℕ) : (p : ℚ_[p]) ^ k ≠ 0 := by simp [hp.out.ne_zero]
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B / δ)
    (one_lt_pow₀ (Nat.one_lt_cast.2 hp.out.one_lt) two_ne_zero : (1 : ℝ) < p ^ 2)
  rw [pow_right_comm, div_lt_comm₀ hδ (by positivity)] at hm
  filter_upwards [((continuous_const_smul ((p : ℚ_[p]) ^ m)⁻¹).tendsto' (0 : V) 0
    (smul_zero _)).eventually (Metric.closedBall_mem_nhds 0 one_pos)] with v small hv
  refine (Submodule.smul_mem_iff _ (inv_ne_zero (ne m))).1 (h.mem_nullSpace_of_forall fun k => ?_)
  have eq := H (p ^ k) _ (by rw [Nat.cast_pow]; exact (hv.inv_pow_smul m k).trans_lt hm)
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow, smul_inv_smul₀ (ne k),
    h.eq_of_norm_sub_le _ 0 (by rwa [← dist_eq_norm]), h.map_zero] at eq
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero (by positivity) eq.symm

theorem partialHeight_le_succ (k : ℕ) (v : V) :
    partialHeight p ν k v ≤ partialHeight p ν (k + 1) v := by
  rw [partialHeight, partialHeight, pow_succ (p : ℝ) k, mul_pow, mul_assoc]
  gcongr
  refine (h.nsmul_le _ _).trans_eq' ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], pow_succ', mul_inv, mul_smul,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 hp.out.ne_zero)]

theorem exists_isPeriod [FiniteDimensional ℚ_[p] V] (v : V) :
    ∃ w ∈ Metric.closedBall v 1, IsPeriod p ν w := by
  have := FiniteDimensional.proper ℚ_[p] V
  have closed (k : ℕ) : IsClosed {w | partialHeight p ν k w ≤ ν v} :=
    isClosed_le (continuous_const.mul (h.continuous.comp (continuous_const_smul _))) continuous_const
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => Metric.closedBall v 1 ∩ {w | partialHeight p ν k w ≤ ν v})
    (fun k w hw => ⟨hw.1, (h.partialHeight_le_succ k w).trans hw.2⟩)
    (fun k => (h.exists_partialHeight_eq v k).imp fun w hw =>
      ⟨mem_closedBall_iff_norm.2 hw.1, hw.2.le⟩)
    ((isCompact_closedBall v 1).inter_right (closed 0))
    fun k => Metric.isClosed_closedBall.inter (closed k)
  rw [Set.mem_iInter] at hw
  exact ⟨w, (hw 0).1, ν v, fun k => (hw k).2⟩

theorem span_isPeriod [FiniteDimensional ℚ_[p] V] :
    Submodule.span ℚ_[p] {v | IsPeriod p ν v} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => (Submodule.closed_of_finiteDimensional _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨c, hc, hcε⟩ := NormedField.exists_norm_lt ℚ_[p] hε
  obtain ⟨w, near, hw⟩ := h.exists_isPeriod (c⁻¹ • v)
  refine ⟨c • w, Submodule.smul_mem _ _ (Submodule.subset_span hw), hcε.trans_le' ?_⟩
  rw [← smul_inv_smul₀ (norm_pos_iff.1 hc) v, dist_smul₀, dist_comm]
  exact mul_le_of_le_one_right hc.le near

theorem exists_basis [FiniteDimensional ℚ_[p] V] :
    ∃ (r : ℕ) (e : Module.Basis (Fin r) ℚ_[p] (V ⧸ h.nullSpace)),
      ∀ i, ∃ v, IsPeriod p ν v ∧ h.nullSpace.mkQ v = e i := by
  obtain ⟨e, mem, span, indep⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ_[p] (h.nullSpace.mkQ '' {v | IsPeriod p ν v})
  refine ⟨_, .mk indep ?_, fun i => by rw [Module.Basis.mk_apply]; exact mem i⟩
  rw [span, Submodule.span_image, h.span_isPeriod, Submodule.map_top, Submodule.range_mkQ]

variable {ι : Type*} [Fintype ι] {b : ι → V}

theorem exists_ratCast_eq_coe (hb : ∀ i, IsPeriod p ν (b i))
    (indep : LinearIndependent ℚ_[p] fun i => h.nullSpace.mkQ (b i)) {c : ι → ℤ_[p]}
    (hc : IsPeriod p ν (∑ i, (c i : ℚ_[p]) • b i)) (i : ι) : ∃ q : ℚ, (q : ℚ_[p]) = c i := by
  obtain ⟨B, hB⟩ := hc
  obtain ⟨B', hB'⟩ := h.exists_heightLE_sum hb .univ
  have divide (k : ℕ) (i : ι) : ∃ t : ℤ_[p], (c i : ℚ_[p]) - (c i).appr k = p ^ k * t := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k (c i))
    exact ⟨t, by simpa using congr(($ht : ℚ_[p]))⟩
  choose t ht using divide
  let F (z : ι → ℤ_[p]) : V := ∑ i, (z i : ℚ_[p]) • b i
  have bounded (k : ℕ) : HeightLE p ν (F (t k)) (2 * (B + B')) := by
    have e : F (t k) = ((p : ℚ_[p]) ^ k)⁻¹ • (F c - ∑ i, (c i).appr k • b i) := by
      rw [eq_inv_smul_iff₀ (by simp [hp.out.ne_zero])]
      simp only [F, Finset.smul_sum, smul_smul, ← ht, sub_smul, Finset.sum_sub_distrib,
        Nat.cast_smul_eq_nsmul]
    rw [e]
    refine ((h.heightLE_sub hB (hB' _ _ fun i => ((c i).appr_lt k).le)).inv_pow_smul k).mono ?_
    have : (1 : ℝ) ≤ (p ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (Nat.one_le_cast.2 hp.out.pos))
    rw [div_le_iff₀ (by linarith), Nat.cast_pow]
    nlinarith [h.nonneg_of_heightLE hB]
  obtain ⟨j, k, hjk, null⟩ : ∃ j k, j ≠ k ∧ F (t j) - F (t k) ∈ h.nullSpace := by
    obtain ⟨z, s, hs, hz⟩ := CompactSpace.tendsto_subseq t
    have hF : Continuous F := continuous_finsetSum _ fun i _ =>
      (continuous_subtype_val.comp (continuous_apply i)).smul continuous_const
    have lim := (hF.tendsto z).comp hz
    replace lim := lim.sub (lim.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at lim
    obtain ⟨n, hn⟩ :=
      (lim.eventually (h.eventually_mem_nullSpace (2 * (2 * (B + B') + 2 * (B + B'))))).exists
    exact ⟨s n, s (n + 1), (hs n.lt_succ_self).ne, hn (h.heightLE_sub (bounded _) (bounded _))⟩
  have eq : (t j i : ℚ_[p]) = t k i := by
    have : h.nullSpace.mkQ (F (t j)) = h.nullSpace.mkQ (F (t k)) := (Submodule.Quotient.eq _).2 null
    simp only [F, map_sum, map_smul] at this
    exact Fintype.linearIndependent_iffₛ.1 indep _ _ this i
  have ne : (p : ℚ_[p]) ^ j ≠ p ^ k := by
    exact_mod_cast (Nat.pow_right_injective hp.out.two_le).ne hjk
  refine ⟨(p ^ j * (c i).appr k - p ^ k * (c i).appr j) / (p ^ j - p ^ k), ?_⟩
  push_cast
  rw [div_eq_iff (sub_ne_zero.2 ne)]
  linear_combination (p : ℚ_[p]) ^ k * ht j i - (p : ℚ_[p]) ^ j * ht k i +
    (p : ℚ_[p]) ^ j * p ^ k * eq

theorem exists_ratCast_eq_equivFun (hb : ∀ i, IsPeriod p ν (b i))
    {e : Module.Basis ι ℚ_[p] (V ⧸ h.nullSpace)} (he : ∀ i, h.nullSpace.mkQ (b i) = e i)
    (hv : IsPeriod p ν v) (i : ι) : ∃ q : ℚ, (q : ℚ_[p]) = e.equivFun (h.nullSpace.mkQ v) i := by
  obtain ⟨k, c, hc⟩ := exists_padicInt_div_pow (e.equivFun (h.nullSpace.mkQ v))
  obtain ⟨B, hB⟩ := hv
  have null : h.nullSpace.mkQ (∑ i, (c i : ℚ_[p]) • b i) = h.nullSpace.mkQ (p ^ k • v) := by
    rw [map_nsmul, ← e.sum_equivFun (h.nullSpace.mkQ v), hc, ← Nat.cast_smul_eq_nsmul ℚ_[p]]
    simp only [map_sum, map_smul, he, Finset.smul_sum, smul_smul, Nat.cast_pow,
      mul_div_cancel₀ _ (by simp [hp.out.ne_zero] : (p : ℚ_[p]) ^ k ≠ 0)]
  have period :=
    h.heightLE_add (h.heightLE_zero ((Submodule.Quotient.eq _).1 null)) (h.heightLE_nsmul hB (p ^ k))
  rw [sub_add_cancel] at period
  obtain ⟨q, hq⟩ :=
    h.exists_ratCast_eq_coe hb (by simpa only [he] using e.linearIndependent) ⟨_, period⟩ i
  exact ⟨q / p ^ k, by simp only [hc, ← hq, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]⟩

end IsPadicFlat
end MainClauses.AnabelianReciprocity.ProP.Reduction
