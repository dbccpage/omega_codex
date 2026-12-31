import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.RightDerivativeBound
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem continuous_hm_component (σ : X.Φ) : Continuous (fun x : X.H => hm (x σ)) :=
  (ArtinGaloisProofs.z6quo.continuous_hermitianMatrix₂).comp (continuous_apply σ)

def Psi (x : X.H) : ℝ := (1 + ‖x‖) * ∏ τ : X.Φ, ‖(hm (x τ)).det‖ +
  ∑ σ : X.Φ, ∑ i, ∑ j, ‖(hm (x σ)).adjugate i j‖ * ∏ τ ∈ Finset.univ.erase σ, ‖(hm (x τ)).det‖

theorem Psi_cont : Continuous (Psi X) := by
  unfold Psi
  refine ((continuous_const.add continuous_norm).mul (continuous_finsetProd _ fun τ _ =>
    ((continuous_hm_component X τ).matrix_det).norm)).add (continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)
  exact (((continuous_hm_component X σ).matrix_adjugate).matrix_elem i j).norm.mul
    (continuous_finsetProd _ fun τ _ => ((continuous_hm_component X τ).matrix_det).norm)

theorem Psi_nonneg (x : X.H) : 0 ≤ Psi X x := by
  unfold Psi; positivity

theorem dete_eq_prod_norm_det {x : X.H} (hx : x ∈ X.cone) : X.detProduct₂ x = ∏ τ : X.Φ, ‖(hm (x τ)).det‖ := by
  rw [dete_eq_prod_det_re]; exact Finset.prod_congr rfl fun τ _ => (norm_det_hm_eq_re X hx τ).symm

theorem sz_mul_dete {x : X.H} (hx : x ∈ X.cone) : X.sz x * X.detProduct₂ x = Psi X x := by
  rw [dete_eq_prod_norm_det X hx]
  unfold Setup.sz Psi
  rw [add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : ‖(hm (x σ)).det‖ ≠ 0 := norm_ne_zero_iff.2 (det_ne X hx σ)
  rw [← Finset.mul_prod_erase Finset.univ (fun τ => ‖(hm (x τ)).det‖) (Finset.mem_univ σ)]
  have e : (hm (x σ))⁻¹ i j = ((hm (x σ)).det)⁻¹ * (hm (x σ)).adjugate i j := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; simp
  rw [e, norm_mul, norm_inv]
  field_simp

theorem posSemidef_of_mem_closure_cone {p : X.H} (hp : p ∈ closure X.cone) (σ : X.Φ) : (hm (p σ)).PosSemidef := by
  set S : Set X.H := {x | ∀ v : Fin N → ℂ, 0 ≤ (star v ⬝ᵥ hm (x σ) *ᵥ v).re ∧ (star v ⬝ᵥ hm (x σ) *ᵥ v).im = 0}
  have hcl : IsClosed S := by
    simp only [S, ofPred_forall]
    refine isClosed_iInter fun v => ?_
    have hc : Continuous fun x : X.H => star v ⬝ᵥ hm (x σ) *ᵥ v :=
      continuous_const.dotProduct ((continuous_hm_component X σ).matrix_mulVec continuous_const)
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
      (isClosed_eq (Complex.continuous_im.comp hc) continuous_const)
  have hsub : X.cone ⊆ S := fun x hx v => by
    have h := (posSemidef_iff_dotProduct_mulVec.1 (hx σ).posSemidef).2 v
    exact ⟨(Complex.le_def.1 h).1, ((Complex.le_def.1 h).2).symm⟩
  have hpS := hcl.closure_subset_iff.2 hsub hp
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨ArtinGaloisProofs.StabilizerFiniteness.hm_isHermitian _, fun v => ?_⟩
  exact Complex.le_def.2 ⟨(hpS v).1, (hpS v).2.symm⟩

theorem dete_eq_zero_of_mem_closure_of_notMem_cone {p : X.H} (hp : p ∈ closure X.cone) (hn : p ∉ X.cone) : X.detProduct₂ p = 0 := by
  by_contra h
  apply hn
  intro σ
  have hd : (hm (p σ)).det ≠ 0 := by
    intro h0
    apply h
    rw [dete_eq_prod_det_re]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by rw [h0]; simp)
  exact (posSemidef_of_mem_closure_cone X hp σ).posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))

theorem ext_cont {E : Type} [NormedAddCommGroup E] {G : X.H → E} (hG : ContinuousOn G X.cone) {P : ℕ} {t C : ℝ}
    (ht : (P : ℝ) < t) (hb : ∀ x ∈ X.cone, ‖G x‖ ≤ C * X.sz x ^ P * X.detProduct₂ x ^ t) :
    Continuous (X.cone.indicator G) := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ X.cone
  · have : X.cone.indicator G =ᶠ[𝓝 p] G :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun x hx => indicator_of_mem hx G
    exact ((hG.continuousAt (hU.mem_nhds hp)).congr this.symm)
  by_cases hc : p ∈ closure X.cone
  · have h0 : X.cone.indicator G p = 0 := indicator_of_notMem hp G
    rw [ContinuousAt, h0]
    set h : X.H → ℝ := fun x => max C 0 * (Psi X x ^ P * |X.detProduct₂ x| ^ (t - P))
    have htp : 0 < t - P := by linarith
    have hlim : Tendsto h (𝓝 p) (𝓝 0) := by
      have h1 : ContinuousAt h p :=
        continuousAt_const.mul (((Psi_cont X).continuousAt.pow P).mul
          ((Real.continuousAt_rpow_const _ _ (Or.inr htp.le)).comp (ArtinGaloisProofs.z6quo.continuous_dete₂ X).abs.continuousAt))
      have h2 : h p = 0 := by
        simp only [h, dete_eq_zero_of_mem_closure_of_notMem_cone X hc hp, abs_zero, Real.zero_rpow htp.ne', mul_zero]
      rw [← h2]; exact h1
    refine squeeze_zero_norm (fun x => ?_) hlim
    by_cases hx : x ∈ X.cone
    · rw [indicator_of_mem hx]
      have hd := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx
      have e : X.sz x ^ P * X.detProduct₂ x ^ t = Psi X x ^ P * |X.detProduct₂ x| ^ (t - P) := by
        rw [abs_of_pos hd, ← sz_mul_dete X hx, mul_pow, mul_assoc, ← Real.rpow_natCast (X.detProduct₂ x) P,
          ← Real.rpow_add hd]
        congr 2; ring
      calc ‖G x‖ ≤ C * X.sz x ^ P * X.detProduct₂ x ^ t := hb x hx
        _ ≤ max C 0 * X.sz x ^ P * X.detProduct₂ x ^ t := by
          have hp1 := Real.rpow_nonneg hd.le t
          have hp2 := pow_nonneg (zero_le_one.trans (one_le_sz X x)) P
          have hp3 := le_max_left C 0
          gcongr
        _ = h x := by simp only [h]; rw [mul_assoc, e]
    · rw [indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg (pow_nonneg (Psi_nonneg X x) P)
        (Real.rpow_nonneg (abs_nonneg _) _))
  · have : X.cone.indicator G =ᶠ[𝓝 p] fun _ => 0 := by
      have ho : IsOpen (closure X.cone)ᶜ := isClosed_closure.isOpen_compl
      exact Filter.eventually_of_mem (ho.mem_nhds hc) fun x hx =>
        indicator_of_notMem (fun h => hx (subset_closure h)) G
    exact (continuousAt_const.congr this.symm)

end ArtinGaloisProofs.z6ker
