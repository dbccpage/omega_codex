import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Uniqueness
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Estimates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {α : Type*}

structure Converges (l : Filter α) (σ : α → Matrix n n ℂ) (v : α → Matrix (n ⊕ n) (n ⊕ n) ℤ_[p])
    (κ : α → ℂ) (τ : Matrix n n ℂ) : Prop where
  mem : ∀ k, σ k ∈ upperHalfSpace n
  similitude : ∀ k, IsSimilitude 1 (v k)
  limit_mem : τ ∈ upperHalfSpace n
  bounded : ∃ M, ∀ᶠ k in l, mass (σ k) (κ k) ≤ M
  tendsto : ∀ y, Tendsto (fun k => κ k * theta (σ k) (act (v k) y)) l (𝓝 (theta τ y))

structure Approximates (l : Filter α) (σ : α → Matrix n n ℂ) (v : α → Matrix (n ⊕ n) (n ⊕ n) ℤ_[p])
    (m : α → n ⊕ n → ℤ) (z : n ⊕ n → ℤ) : Prop where
  tendsto : Tendsto (fun k => frequency (v k) (m k)) l (𝓝 (Int.cast ∘ z))
  bounded : ∃ R, ∀ᶠ k in l, length (σ k) (m k) ≤ R

variable (p) in
theorem eventually_inv_pow_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ((p : ℝ) ^ j)⁻¹ < ε :=
  (tendsto_pow_prime p).inv_tendsto_atTop.eventually_lt_const hε

namespace Converges
variable {l : Filter α} {σ : α → Matrix n n ℂ} {v : α → Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} {κ : α → ℂ}
  {τ : Matrix n n ℂ} (h : Converges l σ v κ τ) {m m' : α → n ⊕ n → ℤ} {z z' : n ⊕ n → ℤ}
include h

theorem exists_le_length : ∃ δ > 0, ∀ᶠ k in l, ∀ t, frequency (v k) t ∈ Metric.sphere 0 1 →
    δ ≤ length (σ k) t := by
  obtain ⟨M, hM⟩ := h.bounded
  refine (isCompact_sphere (0 : n ⊕ n → ℚ_[p]) 1).induction_on
    (p := fun S => ∃ δ > 0, ∀ᶠ k in l, ∀ t, frequency (v k) t ∈ S → δ ≤ length (σ k) t) ⟨1, by simp⟩
    (fun S T hST ⟨δ, hδ, H⟩ => ⟨δ, hδ, H.mono fun k H t ht => H t (hST ht)⟩)
    (fun S T ⟨δ, hδ, H⟩ ⟨ε, hε, H'⟩ => ⟨min δ ε, lt_min hδ hε, (H.and H').mono fun k H t ht =>
      min_le_iff.2 (ht.imp (H.1 t) (H.2 t))⟩) fun x hx => ?_
  obtain ⟨y, hy, hχ⟩ : ∃ y, theta τ y ≠ 0 ∧ stdChar p (pairing (x + x) y) ≠ 1 := by
    by_contra! H
    obtain rfl : x = 0 := by simpa [funext_iff] using eq_zero_of_support h.limit_mem H
    simp at hx
  have hc : Continuous fun x => pairing (x + x) y := by unfold pairing; fun_prop
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_mul_lt
    (mul_pos (pow_pos (norm_pos_iff.2 hy) 2) (norm_sub_pos_iff.2 hχ)) (4 * |M|)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((hc.tendsto x).eventually (eventually_stdChar_eq _)), δ, hδ, ?_⟩
  filter_upwards [hM, (((h.tendsto y).norm.pow 2).mul_const _).eventually_const_lt hlt] with k hM hk t ht
  have := norm_sq_mul_le (h.mem k) (κ k) t (act (v k) y)
  rw [← pairing_frequency (h.similitude k), map_add, show stdChar p _ = _ from ht] at this
  have h' := mul_le_mul_of_nonneg_left (hM.trans (le_abs_self M)) (length_nonneg (τ := σ k) t)
  exact (lt_of_mul_lt_mul_left (by linarith) (abs_nonneg M)).le

theorem exists_le_length_mul_norm : ∃ δ > 0, ∀ᶠ k in l, ∀ t ≠ 0,
    δ ≤ length (σ k) t * ‖frequency (v k) t‖ := by
  obtain ⟨δ, hδ, H⟩ := h.exists_le_length
  have h₀ : (0 : ℝ) < p := mod_cast hp.out.pos
  refine ⟨δ, hδ, H.mono fun k H t ht => ?_⟩
  simp only [mem_sphere_zero_iff_norm, norm_frequency (h.similitude k)] at H ⊢
  obtain ⟨j, hj⟩ := (eventually_inv_pow_lt p (ε := ‖(Int.cast ∘ t : _ → ℚ_[p])‖)
    (by simpa [funext_iff] using ht)).exists
  clear ht
  induction j generalizing t with
  | zero => exact (hj.not_ge (by simpa using norm_intCast_le t)).elim
  | succ j ih =>
    rcases (norm_intCast_le (p := p) t).eq_or_lt with h₁ | h₁
    · simpa [h₁] using H t h₁
    obtain ⟨t, rfl⟩ := exists_eq_prime_smul h₁
    rw [norm_intCast_prime_smul] at hj ⊢
    rw [length_zsmul, mul_mul_mul_comm]
    simpa [h₀.ne'] using ih t (by simpa [pow_succ, hp.out.pos] using hj)

theorem eventually_unique (R : ℝ) (x : n ⊕ n → ℚ_[p]) : ∀ᶠ j : ℕ in atTop, ∀ᶠ k in l,
    {t | ‖frequency (v k) t - x‖ ≤ ((p : ℝ) ^ j)⁻¹ ∧ length (σ k) t ≤ R}.Subsingleton := by
  obtain ⟨δ, hδ, H⟩ := h.exists_le_length_mul_norm
  obtain ⟨ε, hε, hlt⟩ := exists_pos_mul_lt hδ (R + R)
  refine (eventually_inv_pow_lt p hε).mono fun j hj => H.mono fun k H a ha b hb => ?_
  by_contra hab
  have hl := (length_sub_le (h.mem k) a b).trans (add_le_add ha.2 hb.2)
  refine hlt.not_ge ((H _ (sub_ne_zero.2 hab)).trans
    (mul_le_mul hl ?_ (norm_nonneg _) ((length_nonneg _).trans hl)))
  simpa using (norm_sub_le_of_le ha.1 hb.1).trans hj.le

theorem eventually_dist_lt (z : n ⊕ n → ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ k in l, ∀ S : Finset (n ⊕ n → ℤ),
      (∀ t, t ∈ S ↔ ‖frequency (v k) t - Int.cast ∘ z‖ ≤ ((p : ℝ) ^ j)⁻¹ ∧ length (σ k) t ≤ R) →
      dist (∑ t ∈ S, ‖κ k‖ ^ 2 * meanSquare (σ k) * signedWeight (σ k) t)
        (meanSquare τ * signedWeight τ z) < ε := by
  obtain ⟨M, hM⟩ := h.bounded
  filter_upwards [eventually_gt_atTop 0,
    ((tendsto_const_nhds (x := M)).div_atTop tendsto_id).eventually_le_const (half_pos hε)] with R hR hMR
  have H := tendsto_ballCoeff_apply (hasSum_norm_theta_sq (p := p) h.limit_mem 1) Int.cast_injective.comp_left z
  simp only [norm_one, one_pow, one_mul] at H
  filter_upwards [Metric.tendsto_nhds.1 H _ (half_pos hε)] with j hj
  have : Tendsto (fun k => ballCoeff j (fun y => (‖κ k * theta (σ k) (act (v k) y)‖ ^ 2 : ℝ)) (Int.cast ∘ z)) l
      (𝓝 (ballCoeff (p := p) j (fun y => (‖theta τ y‖ ^ 2 : ℝ)) (Int.cast ∘ z))) :=
    (tendsto_finsetSum _ fun _ _ => ((h.tendsto _).norm.pow 2).ofReal.mul_const _).div_const _
  filter_upwards [hM, (this.dist tendsto_const_nhds).eventually_lt_const hj] with k hM hk S hS
  have := (norm_ballCoeff_sub_le (h.mem k) (h.similitude k) (κ k) j z hR S hS).trans
    ((div_le_div_of_nonneg_right hM hR.le).trans hMR)
  rw [← dist_eq_norm', ← Complex.ofReal_sum] at this
  rw [← Complex.isometry_ofReal.dist_eq, ← add_halves ε]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt this hk)

theorem exists_approximates (z : n ⊕ n → ℤ) : ∃ m, Approximates l σ v m z := by
  obtain ⟨R, H⟩ := (h.eventually_dist_lt z
    (dist_pos.2 (mul_ne_zero (meanSquare_pos h.limit_mem).ne' (signedWeight_ne_zero τ z)).symm)).exists
  have H : ∀ᶠ j : ℕ in atTop, ∀ᶠ k in l,
      ∃ t, ‖frequency (v k) t - Int.cast ∘ z‖ ≤ ((p : ℝ) ^ j)⁻¹ ∧ length (σ k) t ≤ R :=
    H.mono fun j H => H.mono fun k H => by_contra fun hk => (H ∅ (by simpa using hk)).false
  obtain ⟨j, hj, hu⟩ := (H.and (h.eventually_unique R (Int.cast ∘ z))).exists
  obtain ⟨m, hm⟩ := Filter.skolem.1 hj
  refine ⟨m, Metric.tendsto_nhds.2 fun ε hε => ?_, R, hm.mono fun _ => And.right⟩
  obtain ⟨i, hi, hε, hij⟩ := (H.and ((eventually_inv_pow_lt p hε).and
    (eventually_inv_pow_lt p (ε := ((p : ℝ) ^ j)⁻¹) (by simp [hp.out.pos])))).exists
  filter_upwards [hi, hu, hm] with k ⟨t, ht⟩ hu hm
  rw [hu hm ⟨ht.1.trans hij.le, ht.2⟩, dist_eq_norm]
  exact ht.1.trans_lt hε

theorem tendsto_coeff (hm : Approximates l σ v m z) :
    Tendsto (fun k => ‖κ k‖ ^ 2 * meanSquare (σ k) * signedWeight (σ k) (m k)) l
      (𝓝 (meanSquare τ * signedWeight τ z)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R₀, h₀⟩ := hm.bounded
  obtain ⟨R, H, hR⟩ := ((h.eventually_dist_lt z hε).and (eventually_ge_atTop R₀)).exists
  obtain ⟨j, hj, hu⟩ := (H.and (h.eventually_unique R (Int.cast ∘ z))).exists
  filter_upwards [hj, hu, h₀, (tendsto_iff_norm_sub_tendsto_zero.1 hm.tendsto).eventually_le_const
    (show 0 < ((p : ℝ) ^ j)⁻¹ by simp [hp.out.pos])] with k hj hu h₀ hk
  simpa using hj {m k} fun t => Finset.mem_singleton.trans
    ⟨fun ht => ht ▸ ⟨hk, h₀.trans hR⟩, fun ht => hu ht ⟨hk, h₀.trans hR⟩⟩

omit h in
theorem approximates_zero : Approximates l σ v (fun _ => 0) 0 :=
  ⟨by simp [tendsto_const_nhds], 0, by simp [length, lengthSq]⟩

theorem tendsto_signedWeight (hm : Approximates l σ v m z) :
    Tendsto (fun k => signedWeight (σ k) (m k)) l (𝓝 (signedWeight τ z)) := by
  have h₀ := h.tendsto_coeff approximates_zero
  simp only [signedWeight_zero, mul_one] at h₀
  have hτ := (meanSquare_pos h.limit_mem).ne'
  have := (h.tendsto_coeff hm).div h₀ hτ
  rw [mul_div_cancel_left₀ _ hτ] at this
  exact this.congr' ((h₀.eventually_ne hτ).mono fun k hk => mul_div_cancel_left₀ _ hk)

theorem eventually_pairing_eq (hm : Approximates l σ v m z) (hm' : Approximates l σ v m' z') :
    ∀ᶠ k in l, pairing (m k) (m' k) = pairing z z' := by
  obtain ⟨⟨R, hR⟩, R', hR'⟩ := And.intro hm.bounded hm'.bounded
  have hcast (K : Type) [CommRing K] (a b : n ⊕ n → ℤ) :
      pairing (Int.cast ∘ a) (Int.cast ∘ b) = ((pairing a b : ℤ) : K) := by simp [pairing]
  have hc : Continuous fun x : (n ⊕ n → ℚ_[p]) × _ => pairing x.1 x.2 := by unfold pairing; fun_prop
  have ht : Tendsto (fun k => ((pairing (m k) (m' k) : ℤ) : ℚ_[p])) l (𝓝 (pairing z z' : ℤ)) :=
    ((hc.tendsto' _ _ (hcast _ z z')).comp (hm.tendsto.prodMk_nhds hm'.tendsto)).congr fun k => by
      simp only [Function.comp_apply, pairing_frequency (h.similitude k), act_frequency (h.similitude k), hcast]
  obtain ⟨N, hN⟩ := exists_int_gt ((R ^ 2 + R' ^ 2) / 2)
  filter_upwards [hR, hR', (eventually_all_finset ((Finset.Icc (-N) N).erase (pairing z z'))).2 fun b hb =>
    ht.eventually_ne (Int.cast_injective.ne (Finset.ne_of_mem_erase hb).symm)] with k hR hR' hk
  by_contra hne
  have h₁ := two_mul_pairing_le (h.mem k) (Int.cast ∘ m k) (Int.cast ∘ m' k)
  have h₂ := two_mul_pairing_le (h.mem k) (Int.cast ∘ m' k) (Int.cast ∘ m k)
  rw [pairing_swap] at h₂
  simp only [hcast, ← sq_length (h.mem k)] at h₁ h₂
  refine hk _ (Finset.mem_erase.2 ⟨hne, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩) rfl <;> rify <;>
    linarith [pow_le_pow_left₀ (length_nonneg _) hR 2, pow_le_pow_left₀ (length_nonneg _) hR' 2]

theorem exists_matrix : ∃ γ : α → Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ z, Approximates l σ v (γ · *ᵥ z) z := by
  choose m hm using fun j => h.exists_approximates (Pi.single j 1)
  refine ⟨fun k => of fun i j => m j k i, fun z => ?_⟩
  induction z using Pi.single_induction with
  | zero => simpa only [mulVec_zero] using approximates_zero
  | add a b ha hb =>
    obtain ⟨⟨R, hR⟩, R', hR'⟩ := And.intro ha.bounded hb.bounded
    simp only [mulVec_add]
    refine ⟨?_, R + R', (hR.and hR').mono fun k H => (length_add_le (h.mem k) _ _).trans (add_le_add H.1 H.2)⟩
    simp only [map_add]
    convert ha.tendsto.add hb.tendsto using 2
    ext; simp
  | single j c =>
    obtain ⟨R, hR⟩ := (hm j).bounded
    have (k : α) : (of fun i j => m j k i) *ᵥ Pi.single j c = c • m j k := by ext; simp [mul_comm]
    simp only [this]
    refine ⟨?_, |(c : ℝ)| * R, hR.mono fun k H => by rw [length_zsmul]; gcongr⟩
    simp only [map_zsmul]
    convert (hm j).tendsto.zsmul c using 2
    ext; simp [Pi.single_apply]

theorem eventually_isSimilitude {γ : α → Matrix (n ⊕ n) (n ⊕ n) ℤ}
    (hγ : ∀ z, Approximates l σ v (γ · *ᵥ z) z) : ∀ᶠ k in l, IsSimilitude 1 (γ k) := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
    h.eventually_pairing_eq (hγ (Pi.single j 1)) (hγ (Pi.single i 1)), eventually_all.2 fun i =>
    ((h.tendsto_signedWeight (hγ (Pi.single i 1))).div_const _).eventually_const_lt
      (one_pos.trans_eq (div_self (signedWeight_ne_zero _ _)).symm)] with k h₁ h₂
  refine isSimilitude_iff.2 ⟨((isUnit_iff_isUnit_det _).2 (isUnit_det_J n ℤ)).mul_left_cancel ?_,
    fun i => by simpa using two_dvd_of_signedWeight (h₂ i)⟩
  ext i j
  have := h₁ i j
  rw [← pairing_adjoint] at this
  simp only [pairing_eq_dotProduct, mulVec_mulVec] at this
  simpa using this

theorem exists_tendsto : ∃ γ : α → Matrix (n ⊕ n) (n ⊕ n) ℤ, (∀ᶠ k in l, IsSimilitude 1 (γ k)) ∧
    Tendsto (fun k => moebius (γ k) (σ k)) l (𝓝 τ) ∧
    Tendsto (fun k => (γ k).map (Int.cast : ℤ → ℤ_[p]) * v k) l (𝓝 1) := by
  obtain ⟨γ, hγ⟩ := h.exists_matrix
  have hs := h.eventually_isSimilitude hγ
  refine ⟨fun k => adjoint (γ k), hs.mono fun _ => isSimilitude_adjoint,
    tendsto_of_lengthSq (hs.mono fun k hk => moebius_mem (mem_symplecticGroup (isSimilitude_adjoint hk)) (h.mem k))
      h.limit_mem fun z => ?_, ?_⟩
  · have := ((h.tendsto_signedWeight (hγ z)).log (signedWeight_ne_zero _ _)).const_mul (-2 / Real.pi)
    simp only [← lengthSq_eq_log] at this
    refine this.congr' (hs.mono fun k hk => ?_)
    dsimp only
    rw [← lengthSq_moebius (mem_symplecticGroup (isSimilitude_adjoint hk)) (h.mem k), ← intCast_comp_mulVec,
      mulVec_mulVec, adjoint_mul_self hk, one_mulVec]
  have : Tendsto (fun k => adjoint (v k) * (γ k).map (Int.castRingHom ℤ_[p])) l (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      PadicInt.isOpenEmbedding_coe.tendsto_nhds_iff.2 ?_
    convert tendsto_pi_nhds.1 (hγ (Pi.single j 1)).tendsto i using 2
    · rw [mulVec_single_one]
      exact map_sum (PadicInt.Coe.ringHom (p := p)) _ _
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
  have hc : Continuous (adjoint (n := n) (R := ℤ_[p])) := by unfold adjoint; fun_prop
  refine ((hc.tendsto' 1 1 (by simp [adjoint, J_squared])).comp this).congr fun k => ?_
  rw [Function.comp_apply, adjoint_mul, adjoint_adjoint, adjoint_map]
  rfl

end Converges

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
