import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.TraceLowerBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.FirstDerivativeBound
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

theorem det_bd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ n.factorial * c ^ n := by
  rw [Matrix.det_apply]
  calc ‖∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, A (τ i) i‖
      ≤ ∑ τ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign τ • ∏ i, A (τ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _τ : Equiv.Perm (Fin n), c ^ n := Finset.sum_le_sum fun τ _ => by
        rw [Units.smul_def, zsmul_eq_mul, norm_mul]
        have h1 : ‖((Equiv.Perm.sign τ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        rw [h1, one_mul, norm_prod]
        calc ∏ i, ‖A (τ i) i‖ ≤ ∏ _i : Fin n, c := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
          _ = c ^ n := by simp
    _ = n.factorial * c ^ n := by simp [Fintype.card_perm]

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem one_le_sz (x : X.H) : 1 ≤ X.sz x := by
  unfold Setup.sz
  have : 0 ≤ ∑ σ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ := by positivity
  linarith [norm_nonneg x]

theorem le_sz (x : X.H) : 1 + ‖x‖ ≤ X.sz x := by
  unfold Setup.sz
  have : 0 ≤ ∑ σ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ := by positivity
  linarith

theorem inv_entry_le_sz (x : X.H) (σ : X.Φ) (i j : Fin N) : ‖(hm (x σ))⁻¹ i j‖ ≤ X.sz x := by
  unfold Setup.sz
  have h1 : ‖(hm (x σ))⁻¹ i j‖ ≤ ∑ j, ‖(hm (x σ))⁻¹ i j‖ :=
    Finset.single_le_sum (f := fun j => ‖(hm (x σ))⁻¹ i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, ‖(hm (x σ))⁻¹ i j‖ ≤ ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖(hm (x σ))⁻¹ i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h3 : ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ ≤ ∑ σ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ :=
    Finset.single_le_sum (f := fun σ => ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖) (fun _ _ => by positivity) (Finset.mem_univ σ)
  linarith [norm_nonneg x]

theorem inv_det_bd (x : X.H) :
    ‖(∏ σ : X.Φ, (hm (x σ)).det)⁻¹‖ ≤ (N.factorial : ℝ) ^ Fintype.card X.Φ * X.sz x ^ (N * Fintype.card X.Φ) := by
  have h1 : ∀ σ : X.Φ, ‖((hm (x σ)).det)⁻¹‖ ≤ N.factorial * X.sz x ^ N := fun σ => by
    have e : ((hm (x σ)).det)⁻¹ = ((hm (x σ))⁻¹).det := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [e]
    exact det_bd _ _ (zero_le_one.trans (one_le_sz X x)) (fun i j => inv_entry_le_sz X x σ i j)
  rw [← Finset.prod_inv_distrib, norm_prod]
  calc ∏ σ, ‖((hm (x σ)).det)⁻¹‖ ≤ ∏ _σ : X.Φ, ((N.factorial : ℝ) * X.sz x ^ N) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => h1 σ
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, mul_pow, ← pow_mul, mul_comm N]

theorem nbhd {x₀ : X.H} (h : x₀ ∈ X.cone) : ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ X.cone := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) x₀ h
  exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hb⟩

theorem wt_one (x : X.H) : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)

theorem cl_U {B : Set X.H} (hB : IsCompact B) (hBc : B ⊆ X.cone) (σ : X.Φ) (i j : Fin N) :
    IsWeightedSmooth X.cone B X.cone (fun x' : X.H => 1 + ‖x'‖)
      (fun y x' => ∑ l, hm (x' σ) i l * (hm (y σ))⁻¹ l j) := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have h0 : ∀ x' ∈ X.cone, (0 : ℝ) ≤ 1 + ‖x'‖ := fun x' _ => zero_le_one.trans (wt_one X x')
  refine cl_sum hU hBc h0 _ fun l _ => ?_
  have ha : IsWeightedSmooth X.cone B X.cone (fun x' : X.H => 1 + ‖x'‖) (fun _ x' => hm (x' σ) i l) :=
    cl_par h0 (fun x' => hm (x' σ) i l) 2 (fun x' _ => norm_hm_apply_le X x' σ i l)
  have hb : IsWeightedSmooth X.cone B X.cone (fun _ : X.H => (1 : ℝ)) (fun y _ => (hm (y σ))⁻¹ l j) :=
    cl_smooth hU hB hBc (contDiffOn_hm_inv_apply X σ l j)
  exact cl_mono (cl_mul hU hBc h0 ha hb) (fun x' _ => by rw [mul_one])

theorem cl_phi (s : ℂ) {B : Set X.H} (hB : IsCompact B) (hBc : B ⊆ X.cone) :
    IsWeightedSmooth X.cone B X.cone (fun x' : X.H => 1 + ‖x'‖) (fun y x' => phi X s y x') := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have h0 : ∀ x' ∈ X.cone, (0 : ℝ) ≤ 1 + ‖x'‖ := fun x' _ => zero_le_one.trans (wt_one X x')
  have hL : IsWeightedSmooth X.cone B X.cone (fun x' : X.H => 1 + ‖x'‖)
      (fun y _ => -(s * ((Real.log (X.detProduct₂ y) : ℝ) : ℂ))) :=
    cl_mono (cl_smooth hU hB hBc ((contDiffOn_const.mul (contDiffOn_log_dete X)).neg)) (fun x' _ => wt_one X x')
  have hT : IsWeightedSmooth X.cone B X.cone (fun x' : X.H => 1 + ‖x'‖)
      (fun y x' => ∑ σ, ∑ i, ∑ l, hm (x' σ) i l * (hm (y σ))⁻¹ l i) :=
    cl_sum hU hBc h0 _ fun σ _ => cl_sum hU hBc h0 _ fun i _ => cl_U X hB hBc σ i i
  exact cl_sub hU hBc hL hT

theorem norm_iteratedFDeriv_kc_left_le (s : ℂ) {B : Set X.H} (hB : IsCompact B) (hBc : B ⊆ X.cone) : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ B, ∀ x' ∈ X.cone,
      ‖iteratedFDeriv ℝ k (fun y => ArtinGalois.ConeSegmentHomotopy.kc X s y x') y‖ ≤
        C * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ k := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  obtain ⟨c, hc, hl⟩ := tr_lower X hB hBc
  have hcont : ContinuousOn (fun y : X.H => Real.exp (-(s.re * Real.log (X.detProduct₂ y)))) B := by
    refine (Real.continuous_exp.comp_continuousOn ?_)
    exact ((continuousOn_const.mul ((ArtinGaloisProofs.z6quo.continuous_dete₂ X).continuousOn.log
      fun y hy => (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (hBc hy)).ne')).neg)
  obtain ⟨M0, hM0⟩ := hB.exists_bound_of_continuousOn hcont
  have hphi := cl_phi X s hB hBc
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨C, hC0, hCb⟩ := cl_exp hU hBc (fun x' _ => wt_one X x') hphi k
  refine ⟨C * max M0 0, by positivity, fun y hy x' hx' => ?_⟩
  have hyc := hBc hy
  have heq : (fun y => ArtinGalois.ConeSegmentHomotopy.kc X s y x') =ᶠ[𝓝 y]
      (fun y => cexp (s * ((Real.log (X.detProduct₂ x') : ℝ) : ℂ)) * cexp (phi X s y x')) :=
    Filter.eventually_of_mem (hU.mem_nhds hyc) (fun y hy => kc_eq_exp_mul_exp_phi X s hy hx')
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  have hcd : ContDiffAt ℝ k (fun y => cexp (phi X s y x')) y :=
    (((hphi.1 x' hx').cexp).contDiffAt (hU.mem_nhds hyc)).of_le (le_inf k)
  have e : (fun y => cexp (s * ((Real.log (X.detProduct₂ x') : ℝ) : ℂ)) * cexp (phi X s y x')) =
      cexp (s * ((Real.log (X.detProduct₂ x') : ℝ) : ℂ)) • (fun y => cexp (phi X s y x')) := rfl
  rw [e, iteratedFDeriv_const_smul_apply hcd, norm_smul]
  have hn1 : ‖cexp (s * ((Real.log (X.detProduct₂ x') : ℝ) : ℂ))‖ = X.detProduct₂ x' ^ s.re := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx')]
    congr 1; simp [Complex.mul_re]; ring
  have hn2 : ‖cexp (phi X s y x')‖ ≤ max M0 0 * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) := by
    rw [Complex.norm_exp]
    have hre : (phi X s y x').re = -(s.re * Real.log (X.detProduct₂ y)) -
        (∑ σ, ∑ i, ∑ l, hm (x' σ) i l * (hm (y σ))⁻¹ l i).re := by
      simp [phi, Complex.mul_re]
    have h1 := hl y hy x' hx'
    have h2 : Real.exp (-(s.re * Real.log (X.detProduct₂ y))) ≤ max M0 0 := by
      have := hM0 y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      exact this.trans (le_max_left _ _)
    rw [hre, sub_eq_add_neg, Real.exp_add]
    refine mul_le_mul h2 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (le_max_right _ _)
  have h3 := hCb y hy x' hx'
  have h4 : ‖iteratedFDeriv ℝ k (fun y => cexp (phi X s y x')) y‖ ≤
      C * (max M0 0 * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * (1 + ‖x'‖) ^ k :=
    h3.trans (by gcongr)
  rw [hn1]
  calc X.detProduct₂ x' ^ s.re * ‖iteratedFDeriv ℝ k (fun y => cexp (phi X s y x')) y‖
      ≤ X.detProduct₂ x' ^ s.re * (C * (max M0 0 * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * (1 + ‖x'‖) ^ k) :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx').le _)
    _ = C * max M0 0 * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ k := by ring

end ArtinGaloisProofs.z6ker
