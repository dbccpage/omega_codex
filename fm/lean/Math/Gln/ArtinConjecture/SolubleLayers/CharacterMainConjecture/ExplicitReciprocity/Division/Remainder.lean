import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.TransformationLaw
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.Div
open Disc
variable {p : ℕ} [hp : Fact p.Prime] {ι σ X : Type} [Fintype ι]
  {R : Subring ℂ_[p]} {D : Disc p ι X} {g g' : X → ℂ_[p]} {P : ι → X → ℂ_[p]} {f : σ → X → ℂ_[p]}

theorem p_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
theorem p_pos : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 p_ne
theorem p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

omit hp in
theorem exists_add {a b : PInvertedNaturals p} (h : a ≤ b) : ∃ c, b = c + a := by
  obtain ⟨n, m, e⟩ := a.2
  obtain ⟨n', m', e'⟩ := b.2
  have h1 : ((b : ℚ) - a) * p ^ (n + n') = (m' * p ^ n : ℕ) - (m * p ^ n' : ℕ) := by push_cast; rw [← e, ← e']; ring
  have h2 : 0 ≤ ((b : ℚ) - a) * p ^ (n + n') := mul_nonneg (sub_nonneg.2 h) (by positivity)
  rw [h1, sub_nonneg, Nat.cast_le] at h2
  exact ⟨⟨b - a, n + n', _, h1.trans (Nat.cast_sub h2).symm⟩, Subtype.ext (by simp)⟩

theorem mon_add (a b : ι → PInvertedNaturals p) : D.mon (a + b) = D.mon a * D.mon b := by
  ext x; simp [mon, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem mon_single [DecidableEq ι] (i : ι) (a : PInvertedNaturals p) : D.mon (Pi.single i a) = fun x => D.T x i a := by
  ext x; rw [mon, Fintype.prod_eq_single i fun j h => by simp [h]]; simp

theorem smul_mem {c : ℂ_[p]} (hc : c ∈ R) (hg : g ∈ D.holIn R) : c • g ∈ D.holIn R := mul_mem (const_mem hc) hg
theorem smul_hol (c : ℂ_[p]) (hg : g ∈ D.hol) : c • g ∈ D.hol := smul_mem (Subring.mem_top c) hg
theorem le_one [IsRingOfIntegersOfClosed R] (hg : g ∈ D.holIn R) (x : X) : ‖g x‖ ≤ 1 := (mem_int.1 (holIn_mono IsRingOfIntegersOfClosed.le hg)).2 x

theorem ideal_gen (i : σ) : f i ∈ D.ideal f := Submodule.subset_span ⟨i, rfl⟩
theorem ideal_mul (hg : g ∈ D.hol) (h : g' ∈ D.ideal f) : g * g' ∈ D.ideal f := (D.ideal f).smul_mem ⟨g, hg⟩ h
theorem ideal_smul (c : ℂ_[p]) (h : g ∈ D.ideal f) : c • g ∈ D.ideal f := ideal_mul (const_mem (Subring.mem_top c)) h
theorem mem_ideal [Fintype σ] : g ∈ D.ideal f ↔ ∃ q : σ → X → ℂ_[p], (∀ i, q i ∈ D.hol) ∧ g = ∑ i, q i * f i := by
  rw [ideal, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, h⟩ => ⟨fun i => c i, fun i => (c i).2, h.symm⟩, fun ⟨q, hq, h⟩ => ⟨fun i => ⟨q i, hq i⟩, h.symm⟩⟩
theorem hol_of_ideal [Fintype σ] (hf : ∀ i, f i ∈ D.hol) (h : g ∈ D.ideal f) : g ∈ D.hol := by
  obtain ⟨q, hq, rfl⟩ := mem_ideal.1 h
  exact sum_mem fun i _ => mul_mem (hq i) (hf i)

theorem exists_sum (hf : ∀ s, f s ∈ D.holIn R)
    (h : ∀ ρ < 1, ∃ u : σ → ℝ, Tendsto u cofinite (𝓝 0) ∧ ∀ s x, D.rad x ≤ ρ → ‖f s x‖ ≤ u s) :
    ∃ F ∈ D.holIn R, ∀ x, HasSum (f · x) (F x) := by
  have hs (x) : Summable (f · x) := by
    obtain ⟨u, hu, h⟩ := h _ (D.rad_lt x)
    exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (h · x le_rfl) hu)
  refine ⟨fun x => ∑' s, f s x, Approx.mem fun ρ hρ ε hε => ?_, fun x => (hs x).hasSum⟩
  obtain ⟨u, hu, h⟩ := h ρ hρ
  have hF := eventually_cofinite.1 (hu.eventually (ge_mem_nhds hε))
  refine ⟨∑ s ∈ hF.toFinset, f s, (D.holIn R).sum_mem fun s _ => hf s, fun x hx => ?_⟩
  rw [Finset.sum_apply, ← (hs x).sum_add_tsum_subtype_compl hF.toFinset, add_sub_cancel_left]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le fun s => (h s x hx).trans (by simpa using s.2)

def Grows (n : (ι → PInvertedNaturals p) → ℕ) : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ b, s ^ n b ≤ ρ ^ deg b / s

theorem Grows.tendsto {n : (ι → PInvertedNaturals p) → ℕ} (h : Grows n) (hg : g ∈ D.hol) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Tendsto (fun b => ‖D.coeff g b‖ * s ^ n b) cofinite (𝓝 0) := by
  obtain ⟨ρ, r0, r1, hρ⟩ := h s h0 h1
  have := ((isSeries_coeff hg).conv ρ r0 r1).div_const s
  rw [zero_div] at this
  exact squeeze_zero (fun _ => by positivity) (fun b => by rw [mul_div_assoc]; gcongr; exact hρ b) this

theorem exists_grows (K : ι → ℕ) : ∃ n : (ι → PInvertedNaturals p) → ℕ, Grows n ∧ ∀ b, n b ≠ 0 → ∃ i, (K i * n b) • 1 ≤ b i := by
  let L : ℝ := ∑ i, (K i : ℝ) + 1
  have hL : 0 < L := by positivity
  refine ⟨fun b => ⌊L⁻¹ * deg b⌋₊, fun s h0 h1 => ⟨s ^ L⁻¹, by positivity, Real.rpow_lt_one h0.le h1 (by positivity),
    fun b => ?_⟩, fun b hb => ?_⟩
  · rw [le_div_iff₀ h0, ← pow_succ, ← Real.rpow_mul h0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by push_cast; exact (Nat.lt_floor_add_one _).le)
  · dsimp only at hb ⊢
    have h1 := (le_inv_mul_iff₀ hL).1 ((Nat.le_floor_iff' hb).1 le_rfl)
    generalize ⌊L⁻¹ * deg b⌋₊ = n at *
    by_contra! h
    have h2 : deg b ≤ (∑ i, (K i : ℝ)) * n := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have : (b i : ℚ) ≤ K i * n := (show (b i : ℚ) ≤ (K i * n) • 1 from (h i).le).trans_eq (by simp)
      exact_mod_cast this
    have : (0 : ℝ) < n := by positivity
    simp only [L] at h1
    linarith

theorem div_mon [IsRingOfIntegersOfClosed R] (h : D.IsSys P) (hP : ∀ i, P i ∈ D.holIn R) : ∃ n : (ι → PInvertedNaturals p) → ℕ, Grows n ∧
    ∀ b, ∃ u ∈ D.holIn R, ∃ q : ι → X → ℂ_[p], (∀ i, q i ∈ D.holIn R) ∧
      (∀ x, D.mon b x = (p : ℂ_[p]) ^ n b * u x + ∑ i, q i x * P i x) ∧
      ∀ i x s, D.rad x ≤ s → ‖(p : ℂ_[p])‖ ≤ s → ‖q i x‖ ≤ s ^ n b / s := by
  classical
  have h1 (i) := (isSys_iff (R := R) fun i => ⟨P i, hP i⟩).1 h
    (show D.var R i 1 ∈ D.defIdeal R from Ideal.subset_span (.inr ⟨i, rfl⟩))
  choose K hK using h1
  obtain ⟨n, hn, hb⟩ := exists_grows (p := p) fun i => K i + 1
  refine ⟨n, hn, fun b => ?_⟩
  specialize hb b
  generalize n b = m at *
  rcases m with _ | m
  · exact ⟨_, mon_mem b, 0, fun _ => zero_mem _, by simp, fun i x s _ hs => by simpa using p_pos.le.trans hs⟩
  obtain ⟨i, hi⟩ := hb m.succ_ne_zero
  obtain ⟨c, rfl⟩ : ∃ c : ι → PInvertedNaturals p, b = c + Pi.single (M := fun _ => PInvertedNaturals p) i (((K i + 1) * (m + 1)) • (1 : PInvertedNaturals p)) := by
    obtain ⟨c, hc⟩ := exists_add hi
    exact ⟨Function.update b i c, funext fun j => by by_cases e : j = i <;> simp [e, hc]⟩
  obtain ⟨u, z, hz, e⟩ := Ideal.mem_span_insert.1 (Ideal.pow_mem_of_pow_mem _ (hK i) (Nat.le_add_right _ 1))
  obtain ⟨A, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  have e' (x) : D.T x i 1 ^ (K i + 1) = u.1 x * p + ∑ j, (A j).1 x * P j x := by
    simpa [var] using congrFun (congrArg Subtype.val e) x
  let G : D.holIn R := ∑ k ∈ .range (m + 1), (D.var R i 1 ^ (K i + 1)) ^ k * (u * p) ^ (m - k)
  have hG (x) : G.1 x = ∑ k ∈ .range (m + 1), (D.T x i 1 ^ (K i + 1)) ^ k * (u.1 x * p) ^ (m - k) := by simp [G, var]
  clear_value G
  refine ⟨D.mon c * u.1 ^ (m + 1), mul_mem (mon_mem c) (pow_mem u.2 _), fun j => D.mon c * G.1 * (A j).1,
    fun j => mul_mem (mul_mem (mon_mem c) G.2) (A j).2, fun x => ?_, fun j x s hx hs => ?_⟩
  · have := geom_sum₂_mul (D.T x i 1 ^ (K i + 1)) (u.1 x * p) (m + 1)
    rw [Nat.add_sub_cancel, ← hG] at this
    simp only [mon_add, mon_single, Pi.mul_apply, Pi.pow_apply, AddChar.map_nsmul_eq_pow, mul_assoc, ← Finset.mul_sum]
    linear_combination -D.mon c x * this + D.mon c x * G.1 x * e' x
  · have s0 : 0 < s := p_pos.trans_le hs
    have h2 : ‖D.T x i 1 ^ (K i + 1)‖ ≤ s := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (D.lt x i).le (by simp)).trans ((norm_le_pi_norm (fun i => D.T x i 1) i).trans hx)
    have h3 : ‖u.1 x * p‖ ≤ s := by simpa using norm_mul_le_of_le (le_one u.2 x) hs
    have h4 : ‖G.1 x‖ ≤ s ^ m := by
      rw [hG]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
      rw [norm_mul, norm_pow _ k, norm_pow _ (m - k), ← pow_mul_pow_sub s (Finset.mem_range_succ_iff.1 hk)]
      gcongr
    rw [pow_succ, mul_div_cancel_right₀ _ s0.ne']
    simpa using norm_mul_le_of_le (norm_mul_le_of_le (le_one (mon_mem (D := D) (R := R) c) x) h4) (le_one (A j).2 x)

theorem div_hol [IsRingOfIntegersOfClosed R] (h : D.IsSys P) (hP : ∀ i, P i ∈ D.holIn R) : ∃ n : (ι → PInvertedNaturals p) → ℕ, Grows n ∧
    ∀ g ∈ D.hol, (∀ b, D.coeff g b * p ^ n b ∈ R) → ∃ r ∈ D.holIn R, g - r ∈ D.ideal P := by
  obtain ⟨n, hn, H⟩ := div_mon h hP
  choose u hu q hq e hb using H
  refine ⟨n, hn, fun g hg hR => ?_⟩
  obtain ⟨r, hr, sr⟩ := exists_sum (fun b => smul_mem (hR b) (hu b)) fun ρ _ =>
    ⟨_, hn.tendsto hg (p_pos (p := p)) p_lt, fun b x _ => by
      simpa using norm_mul_le_of_le (le_refl ‖D.coeff g b * p ^ n b‖) (le_one (hu b) x)⟩
  have H (i) := exists_sum (R := ⊤) (fun b => smul_hol (D.coeff g b) (mem_hol (hq b i))) fun ρ hρ => by
    have := (hn.tendsto hg (lt_max_of_lt_right (p_pos (p := p))) (max_lt hρ p_lt)).div_const (max ρ ‖(p : ℂ_[p])‖)
    rw [zero_div] at this
    refine ⟨_, this, fun b x hx => ?_⟩
    rw [mul_div_assoc]
    exact norm_mul_le_of_le le_rfl (hb b i x _ (le_max_of_le_left hx) (le_max_right _ _))
  choose Q hQ sQ using H
  refine ⟨r, hr, mem_ideal.2 ⟨Q, hQ, funext fun x => (((isSeries_coeff hg).sum x).sub (sr x)).unique ?_⟩⟩
  rw [Finset.sum_apply]
  refine (hasSum_sum fun i _ => (sQ i x).mul_right (P i x)).congr_fun fun b => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, e]
  ring

theorem div_small [IsRingOfIntegersOfClosed R] (h : D.IsSys P) (hP : ∀ i, P i ∈ D.holIn R) :
    ∃ ρ < 1, ∃ ε > 0, ∀ g ∈ D.hol, (∀ a, ‖D.coeff g a‖ ≠ 0 → ∃ n : ℕ, p ^ n * D.coeff g a ∈ R) →
      (∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ ε) → ∃ r ∈ D.holIn R, g - r ∈ D.ideal P := by
  obtain ⟨n, hn, H⟩ := div_hol h hP
  obtain ⟨ρ, r0, r1, hρ⟩ := hn _ (p_pos (p := p)) p_lt
  refine ⟨ρ, r1, _, p_pos (p := p), fun g hg hR hε => H g hg fun b => ?_⟩
  by_cases h0 : D.coeff g b = 0
  · simp [h0]
  obtain ⟨m, hm⟩ := hR b (norm_ne_zero_iff.2 h0)
  have h1 : ‖D.coeff g b * p ^ n b‖ ≤ 1 := by
    refine (norm_mul_le_of_le le_rfl ((norm_pow _ _).trans_le (hρ b))).trans ?_
    rw [← mul_div_assoc, div_le_one p_pos]
    exact (norm_le_iff_on hg r0 r1).1 hε b
  have := IsRingOfIntegersOfClosed.div _ (mul_mem hm (pow_mem (natCast_mem R p) (n b))) _ (pow_mem (natCast_mem R p) m)
    (by rw [mul_assoc, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h1)
  rwa [mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ p_ne)] at this

theorem exists_pow_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ‖(p : ℂ_[p]) ^ n‖ * B ≤ ε := by
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (p_lt (p := p))).norm.mul_const B
  rw [norm_zero, MulZeroClass.zero_mul] at this
  exact (this.eventually (ge_mem_nhds hε)).exists

theorem exists_pow_mul_mem_integers₂ (c : ℂ_[p]) : ∃ n : ℕ, p ^ n * c ∈ padicComplexIntegers₄ p := by simpa using exists_pow_le (p := p) ‖c‖ one_pos

theorem exists_rem [IsRingOfIntegersOfClosed R] (h : D.IsSys P) (hP : ∀ i, P i ∈ D.holIn R) (hg : g ∈ D.hol)
    (hR : ∀ a, ∃ n : ℕ, p ^ n * D.coeff g a ∈ R) :
    ∃ (n : ℕ), ∃ r ∈ D.holIn R, (p : ℂ_[p]) ^ n • g - r ∈ D.ideal P := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := div_small h hP
  obtain ⟨B, hB⟩ := exists_bound hg hρ
  obtain ⟨n, hn⟩ := exists_pow_le (p := p) B hε
  refine ⟨n, H _ (smul_hol _ hg) (fun a _ => (hR a).imp fun m hm => ?_) fun x hx =>
    (norm_mul_le_of_le le_rfl (hB x hx)).trans hn⟩
  rw [coeff_smul _ hg, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_mem (pow_mem (natCast_mem R p) n) hm

theorem exists_rem_int (h : D.IsSys P) :
    ∃ ρ < 1, ∃ ε > 0, ∀ g ∈ D.hol, (∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ ε) → ∃ r ∈ D.int, g - r ∈ D.ideal P := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := div_small (R := padicComplexIntegers₄ p) h h.1
  exact ⟨ρ, hρ, ε, hε, fun g hg => H g hg fun _ _ => exists_pow_mul_mem_integers₂ _⟩

end ArtinSoluble.C.Rec.Div
