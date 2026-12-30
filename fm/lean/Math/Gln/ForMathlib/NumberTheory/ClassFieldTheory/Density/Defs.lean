import Gln.ForMathlib.NumberTheory.NumberField.Primes

noncomputable section
namespace ClassFieldTheory
open Filter Topology Asymptotics AlgebraicNumberTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def primeSum (f : NonzeroPrime K → ℂ) (s : ℝ) : ℂ := ∑' v : NonzeroPrime K, f v * ((primeNorm v ^ (-s) : ℝ) : ℂ)

def logPole (s : ℝ) : ℝ := Real.log (1 / (s - 1))

example : logPole (3 / 2) = Real.log 2 := by norm_num [logPole]

def BoundedNearOne (f : ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖f s‖ ≤ C

def primeIndicator (p : NonzeroPrime K → Prop) (v : NonzeroPrime K) : ℂ := {v | p v}.indicator 1 v

theorem primeIndicator_apply (p : NonzeroPrime K → Prop) (v : NonzeroPrime K) :
    primeIndicator p v = if p v then 1 else 0 := rfl

def HasBoundedErrorDensity (p : NonzeroPrime K → Prop) (δ : ℝ) : Prop := BoundedNearOne fun s => primeSum (primeIndicator p) s - ((δ * logPole s : ℝ) : ℂ)

theorem boundedNearOne_iff_isBigO {f : ℝ → ℂ} : BoundedNearOne f ↔ f =O[𝓝[>] 1] fun _ => (1 : ℝ) :=
  ⟨fun ⟨c, h⟩ => isBigO_iff.2 ⟨c, by simpa using h⟩, fun h => (isBigO_iff.1 h).imp fun _ h => by simpa using h⟩

theorem BoundedNearOne.add {f g : ℝ → ℂ} (hf : BoundedNearOne f) (hg : BoundedNearOne g) : BoundedNearOne fun s => f s + g s :=
  boundedNearOne_iff_isBigO.2 ((boundedNearOne_iff_isBigO.1 hf).add (boundedNearOne_iff_isBigO.1 hg))

theorem BoundedNearOne.const_mul (a : ℂ) {f : ℝ → ℂ} (hf : BoundedNearOne f) : BoundedNearOne fun s => a * f s :=
  boundedNearOne_iff_isBigO.2 ((boundedNearOne_iff_isBigO.1 hf).const_mul_left a)

theorem BoundedNearOne.sub {f g : ℝ → ℂ} (hf : BoundedNearOne f) (hg : BoundedNearOne g) : BoundedNearOne fun s => f s - g s :=
  boundedNearOne_iff_isBigO.2 ((boundedNearOne_iff_isBigO.1 hf).sub (boundedNearOne_iff_isBigO.1 hg))

theorem BoundedNearOne.congr {f g : ℝ → ℂ} (hf : BoundedNearOne f) (h : ∀ s, 1 < s → f s = g s) : BoundedNearOne g := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, (hA.and eventually_mem_nhdsWithin).mono fun s hs => by rw [← h s hs.2]; exact hs.1⟩

theorem boundedNearOne_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ S, BoundedNearOne (f i)) :
    BoundedNearOne fun s => ∑ i ∈ S, f i s :=
  boundedNearOne_iff_isBigO.2 (IsBigO.fun_sum fun i hi => boundedNearOne_iff_isBigO.1 (hf i hi))

theorem BoundedNearOne.exists_abs_re_le {f : ℝ → ℂ} (hf : BoundedNearOne f) : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |(f s).re| ≤ C := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, hC.mono fun s h => (Complex.abs_re_le_norm _).trans h⟩

theorem boundedNearOne_of_exp_tendsto (G Lf : ℝ → ℂ) (hG : ContinuousOn G (Set.Ioi 1)) (h : ∀ s, 1 < s → Complex.exp (G s) = Lf s)
    (l : ℂ) (hl : l ≠ 0) (ht : Tendsto Lf (𝓝[>] 1) (𝓝 l)) : BoundedNearOne G := by
  let k := fun s => G s - Complex.log (Lf s / l)
  have hd : Tendsto (fun s => Lf s / l) (𝓝[>] 1) (𝓝 1) := by simpa [hl] using ht.div_const l
  have hlog : Tendsto (fun s => Complex.log (Lf s / l)) (𝓝[>] 1) (𝓝 0) := by
    simpa [Function.comp_def] using (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hd
  have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ), Lf s / l ∈ Complex.slitPlane :=
    hd.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu' : 1 < u := hu
  have hk : ContinuousOn k (Set.Ioo 1 u) := by
    refine (hG.mono fun x hx => hx.1).sub (ContinuousOn.clog ?_ fun x hx => hsub hx)
    exact ((Complex.continuous_exp.comp_continuousOn (hG.mono fun x hx => hx.1)).div_const l).congr
      fun x hx => by simp [h x hx.1]
  have hval : k '' Set.Ioo 1 u ⊆ Complex.exp ⁻¹' {l} := by
    rintro _ ⟨x, hx, rfl⟩
    have hne : Lf x / l ≠ 0 := Complex.slitPlane_ne_zero (hsub hx)
    have hx0 : Lf x ≠ 0 := fun h0 => hne (by simp [h0])
    show Complex.exp (G x - Complex.log (Lf x / l)) = l
    rw [Complex.exp_sub, Complex.exp_log hne, h x hx.1]
    field_simp
  have hcnt : (Complex.exp ⁻¹' {l}).Countable := Complex.countable_preimage_exp.2 (Set.countable_singleton l)
  have hsing := hcnt.isTotallyDisconnected _ hval (isPreconnected_Ioo.image k hk)
  obtain ⟨x₀, hx₀⟩ : (Set.Ioo 1 u).Nonempty := Set.nonempty_Ioo.2 hu'
  refine ⟨‖k x₀‖ + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu', (by simpa using hlog.norm : Tendsto (fun s => ‖Complex.log (Lf s / l)‖)
    (𝓝[>] 1) (𝓝 0)).eventually (eventually_le_nhds one_pos)] with s hs hs1
  calc ‖G s‖ = ‖k s + Complex.log (Lf s / l)‖ := by simp [k]
    _ ≤ ‖k s‖ + ‖Complex.log (Lf s / l)‖ := norm_add_le _ _
    _ ≤ _ := by rw [hsing (Set.mem_image_of_mem k hs) (Set.mem_image_of_mem k hx₀)]; linarith

theorem tendsto_logPole : Tendsto logPole (𝓝[>] 1) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h0 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun s (hs : 1 < s) => show (0 : ℝ) < s - 1 by linarith)
    exact ((continuous_id.sub continuous_const).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
  simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h0

theorem nonpos_of_mul_logPole_le {a C : ℝ} (h : ∀ᶠ s in 𝓝[>] (1 : ℝ), a * logPole s ≤ C) : a ≤ 0 := by
  by_contra ha
  obtain ⟨s, h1, h2⟩ := (h.and ((tendsto_logPole.const_mul_atTop (not_le.mp ha)).eventually_gt_atTop C)).exists
  linarith

theorem eq_zero_of_boundedNearOne_mul_logPole (c : ℝ) (h : BoundedNearOne fun s => ((c * logPole s : ℝ) : ℂ)) : c = 0 := by
  obtain ⟨C, hC⟩ := h
  by_contra hc
  obtain ⟨s, h1, h2⟩ := (hC.and (tendsto_logPole.eventually_gt_atTop (C / |c|))).exists
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul] at h1
  rw [div_lt_iff₀ (abs_pos.2 hc)] at h2
  nlinarith [le_abs_self (logPole s), abs_pos.2 hc]

theorem norm_primeIndicator_le (p : NonzeroPrime K → Prop) (v : NonzeroPrime K) : ‖primeIndicator p v‖ ≤ 1 := by
  rw [primeIndicator_apply]; split <;> simp

end ClassFieldTheory
