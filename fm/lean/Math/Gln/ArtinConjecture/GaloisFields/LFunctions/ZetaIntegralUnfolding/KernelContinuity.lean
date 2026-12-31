import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.TermMeasurable
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma xi_formula (X : Setup K N) (σ : K →+* ℂ) : ∃ (m : ℕ) (P : Fin (X.d σ) → Fin (X.d σ) → MvPolynomial (Fin N × Fin N) ℂ),
    ∀ (M : Matrix (Fin N) (Fin N) ℂ) (h : M.det ≠ 0) (a b : Fin (X.d σ)),
      X.ξ σ (GeneralLinearGroup.mkOfDetNeZero M h) a b =
        MvPolynomial.eval (fun x => M⁻¹ x.1 x.2) (P b a) / (M⁻¹.det) ^ m := by
  obtain ⟨ξ', hξ', hHW⟩ := X.hw σ
  obtain ⟨⟨m, P, hP⟩, -, -⟩ := hHW
  refine ⟨m, P, fun M h a b => ?_⟩
  set g := GeneralLinearGroup.mkOfDetNeZero M h with hg
  have h1 : ξ' g⁻¹ = (X.ξ σ g)ᵀ := by rw [hξ', inv_inv]
  have hgv : (g⁻¹ : GL (Fin N) ℂ).val = M⁻¹ := by
    rw [Matrix.coe_units_inv]; rfl
  have h2 := hP g⁻¹ b a
  rw [hgv, h1] at h2
  have h3 : (M⁻¹).det ^ m ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact pow_ne_zero _ (inv_ne_zero h)
  rw [eq_div_iff h3, ← h2]
  rfl

lemma det_ne_inv (M : Matrix (Fin N) (Fin N) ℂ) (h : M.det ≠ 0) : (M⁻¹).det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero h

lemma inv_cont (M0 : Matrix (Fin N) (Fin N) ℂ) (h0 : M0.det ≠ 0) :
    ContinuousAt (fun M : Matrix (Fin N) (Fin N) ℂ => M⁻¹) M0 := by
  refine continuousAt_matrix_inv M0 ?_
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ h0

lemma xi_cont (X : Setup K N) (σ : K →+* ℂ) (M0 : Matrix (Fin N) (Fin N) ℂ) (h0 : M0.det ≠ 0) (a b : Fin (X.d σ)) :
    ContinuousAt (fun M : Matrix (Fin N) (Fin N) ℂ =>
      if h : M.det ≠ 0 then X.ξ σ (GeneralLinearGroup.mkOfDetNeZero M h) a b else 0) M0 := by
  obtain ⟨m, P, hf⟩ := xi_formula X σ
  have hne : ∀ᶠ M in 𝓝 M0, M.det ≠ 0 := (continuous_id.matrix_det.continuousAt).eventually_ne h0
  have hev : (fun M : Matrix (Fin N) (Fin N) ℂ => MvPolynomial.eval (fun x => M⁻¹ x.1 x.2) (P b a) / (M⁻¹.det) ^ m)
      =ᶠ[𝓝 M0] (fun M : Matrix (Fin N) (Fin N) ℂ =>
        if h : M.det ≠ 0 then X.ξ σ (GeneralLinearGroup.mkOfDetNeZero M h) a b else 0) := by
    filter_upwards [hne] with M hM
    rw [dif_pos hM, hf M hM]
  refine ContinuousAt.congr ?_ hev
  have hinv := inv_cont M0 h0
  refine ContinuousAt.div ?_ ?_ (pow_ne_zero _ (det_ne_inv M0 h0))
  · refine (MvPolynomial.continuous_eval _).continuousAt.comp ?_
    refine continuousAt_pi.mpr fun x => ?_
    have hc : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M x.1 x.2 :=
      (continuous_apply x.2).comp (continuous_apply x.1)
    exact hc.continuousAt.comp hinv
  · exact (continuous_id.matrix_det.continuousAt.comp hinv).pow m

lemma cone_open (X : Setup K N) : IsOpen X.cone := by
  have h : X.cone = ⋂ σ : X.Φ, (fun x : X.H => hm (x σ)) ⁻¹'
      {M : Matrix (Fin N) (Fin N) ℂ | ∀ v ∈ Metric.sphere (0 : Fin N → ℂ) 1, 0 < (star v ⬝ᵥ M *ᵥ v).re} := by
    ext x
    simp only [Setup.cone, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    exact forall_congr' fun σ => posDef_iff_sphere _ (isHermitian_hm_coords _)
  rw [h]
  exact isOpen_iInter_of_finite fun σ => open_pos.preimage (continuous_hm_coords.comp (continuous_apply σ))

lemma continuousAt_ten (X : Setup K N) {α : Type} [TopologicalSpace α] (y : α → (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (p : α) (hy : ∀ σ, ContinuousAt (fun p => y p σ) p) (hd : ∀ σ, (y p σ).det ≠ 0) :
    ContinuousAt (fun p => X.tensorRepMatrix (y p)) p := by
  unfold Setup.tensorRepMatrix
  refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => ?_
  show ContinuousAt (fun p => ∏ σ, if h : (y p σ).det ≠ 0 then
    X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ h) (a σ) (b σ) else 0) p
  exact tendsto_finset_prod _ fun σ _ =>
    ContinuousAt.comp (f := fun p => y p σ) (xi_cont X σ (y p σ) (hd σ) (a σ) (b σ)) (hy σ)

lemma det_hm_ne_zero_of_mem_cone (X : Setup K N) (x : X.H) (hx : x ∈ X.cone) (σ : X.Φ) : (hm (x σ)).det ≠ 0 :=
  ((hx σ).det_pos).ne'

lemma u_det_ne (X : Setup K N) (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (l : GL (Fin N) K) (σ : X.Φ) :
    (X.u x x' l σ).det ≠ 0 := by
  unfold Setup.u
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, det_map]
  refine mul_ne_zero (mul_ne_zero (det_hm_ne_zero_of_mem_cone X x' hx' σ) ?_) (det_ne_inv _ (det_hm_ne_zero_of_mem_cone X x hx σ))
  exact star_ne_zero.mpr ((map_ne_zero σ.1).mpr (l.isUnit.map Matrix.detMonoidHom).ne_zero)

lemma kerAt (X : Setup K N) (l : GL (Fin N) K) (A : X.H × X.H → X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (B : X.H × X.H → X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (p : X.H × X.H) (hp : p ∈ X.cone ×ˢ X.cone)
    (hA : ContinuousAt A p) (hB : ContinuousAt B p) :
    ContinuousAt (fun p : X.H × X.H => X.ker p.1 p.2 l (A p) (B p)) p := by
  have hinv : ∀ σ : X.Φ, ContinuousAt (fun p : X.H × X.H => (hm (p.1 σ))⁻¹) p := fun σ =>
    ContinuousAt.comp (f := fun p : X.H × X.H => hm (p.1 σ)) (inv_cont _ (det_hm_ne_zero_of_mem_cone X p.1 hp.1 σ))
      ((continuous_hm_coords.comp ((continuous_apply σ).comp continuous_fst)).continuousAt)
  have hu : ∀ σ : X.Φ, ContinuousAt (fun p : X.H × X.H => X.u p.1 p.2 l σ) p := by
    intro σ
    unfold Setup.u
    exact ((continuous_hm_coords.comp ((continuous_apply σ).comp continuous_snd)).continuousAt.mul continuousAt_const).mul (hinv σ)
  have hdu : ∀ (w : X.H × X.H) (σ : X.Φ), ContinuousAt (fun p : X.H × X.H => X.du p.1 p.2 l w σ) p := by
    intro w σ
    unfold Setup.du
    exact ((continuousAt_const.mul continuousAt_const).mul (hinv σ)).sub (((hu σ).mul continuousAt_const).mul (hinv σ))
  have hdlog : ∀ w : X.H, ContinuousAt (fun p : X.H × X.H => X.dlog p.1 w) p := by
    intro w
    unfold Setup.dlog
    exact tendsto_finset_sum _ fun σ _ => ContinuousAt.comp (f := fun p : X.H × X.H => (hm (p.1 σ))⁻¹ * hm (w σ))
      (continuous_id.matrix_trace.continuousAt) ((hinv σ).mul continuousAt_const)
  have hdet : ∀ w : X.ι → X.H × X.H, ContinuousAt (fun p : X.H × X.H =>
      (Matrix.of fun i j : X.ι => X.du p.1 p.2 l (w i) j.1 j.2.1 j.2.2).det) p := by
    intro w
    refine ContinuousAt.comp (f := fun p : X.H × X.H => Matrix.of fun i j : X.ι => X.du p.1 p.2 l (w i) j.1 j.2.1 j.2.2)
      (continuous_id.matrix_det.continuousAt) ?_
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    exact continuousAt_pi.mp (continuousAt_pi.mp (hdu (w i) j.1) j.2.1) j.2.2
  have hQ : ContinuousAt (fun p : X.H × X.H => X.Q p.1 p.2 l) p := by
    unfold Setup.Q
    refine ContinuousAt.smul (f := fun p : X.H × X.H => ∏ σ : X.Φ, (X.u p.1 p.2 l σ).det ^ (-(N : ℤ)))
      (g := fun p : X.H × X.H => X.tensorRepMatrix fun σ => if h : σ ∈ X.Φ then (X.u p.1 p.2 l ⟨σ, h⟩)⁻¹ else l.val.map σ) ?_ ?_
    · exact tendsto_finset_prod _ fun σ _ => (ContinuousAt.comp (f := fun p : X.H × X.H => X.u p.1 p.2 l σ)
        (continuous_id.matrix_det.continuousAt) (hu σ)).zpow₀ _ (Or.inl (u_det_ne X p.1 p.2 hp.1 hp.2 l σ))
    · refine continuousAt_ten X _ p (fun σ => ?_) (fun σ => ?_)
      · by_cases h : σ ∈ X.Φ
        · simp only [dif_pos h]
          exact ContinuousAt.comp (f := fun p : X.H × X.H => X.u p.1 p.2 l ⟨σ, h⟩)
            (inv_cont _ (u_det_ne X p.1 p.2 hp.1 hp.2 l ⟨σ, h⟩)) (hu ⟨σ, h⟩)
        · simp only [dif_neg h]
          exact continuousAt_const
      · by_cases h : σ ∈ X.Φ
        · simp only [dif_pos h]
          exact det_ne_inv _ (u_det_ne X p.1 p.2 hp.1 hp.2 l ⟨σ, h⟩)
        · simp only [dif_neg h]
          rw [det_map]
          exact (map_ne_zero σ).mpr (l.isUnit.map Matrix.detMonoidHom).ne_zero
  have hexp : ContinuousAt (fun p : X.H × X.H => cexp (-∑ σ : X.Φ, (X.u p.1 p.2 l σ * l.val.map σ.1).trace)) p := by
    refine ContinuousAt.comp (f := fun p : X.H × X.H => -∑ σ : X.Φ, (X.u p.1 p.2 l σ * l.val.map σ.1).trace)
      Complex.continuous_exp.continuousAt ?_
    exact (tendsto_finset_sum _ fun σ _ => ContinuousAt.comp (f := fun p : X.H × X.H => X.u p.1 p.2 l σ * l.val.map σ.1)
      continuous_id.matrix_trace.continuousAt ((hu σ).mul continuousAt_const)).neg
  have hα : ∀ v, ContinuousAt (fun p => A p v) p := fun v =>
    ContinuousAt.comp (f := A) (continuous_eval_const v).continuousAt hA
  have hβ : ∀ v, ContinuousAt (fun p => B p v) p := fun v =>
    ContinuousAt.comp (f := B) (continuous_eval_const v).continuousAt hB
  have hc : Continuous (fun t : (X.δ → ℂ) × Matrix X.δ X.δ ℂ × (X.δ → ℂ) => t.1 ⬝ᵥ t.2.1 *ᵥ t.2.2) :=
    Continuous.dotProduct continuous_fst (Continuous.matrix_mulVec (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd))
  have hdot : ∀ v v', ContinuousAt (fun p => A p v ⬝ᵥ X.Q p.1 p.2 l *ᵥ B p v') p := fun v v' =>
    ContinuousAt.comp (f := fun p => (A p v, X.Q p.1 p.2 l, B p v')) hc.continuousAt
      ((hα v).prodMk (hQ.prodMk (hβ v')))
  unfold Setup.ker
  refine (continuousAt_const.mul hexp).mul (tendsto_finset_sum _ fun τ _ => ?_)
  exact ((continuousAt_const.mul (hdlog _)).mul (hdet _)).mul (hdot _ _)

theorem kerCont : KerCont := by
  intro K _ _ N X l A B hA hB p hp
  have ho : IsOpen (X.cone ×ˢ X.cone) := (cone_open X).prod (cone_open X)
  refine (kerAt X l (fun p => A p.1) (fun p => B p.2) p hp ?_ ?_).continuousWithinAt
  · exact ContinuousAt.comp (f := Prod.fst) ((hA.continuousAt ((cone_open X).mem_nhds hp.1))) continuous_fst.continuousAt
  · exact ContinuousAt.comp (f := Prod.snd) ((hB.continuousAt ((cone_open X).mem_nhds hp.2))) continuous_snd.continuousAt
end ArtinGaloisProofs.ThetaIntegralUnfolding
