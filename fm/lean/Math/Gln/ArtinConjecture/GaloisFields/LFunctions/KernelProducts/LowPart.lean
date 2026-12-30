import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.MemberSeries
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {n₀ h : ℕ}
  {ψ : Fin h → Option B.Form} {η : Fin h → ℝ → ℂ} {j : ℤ}

theorem one_mem (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hW : W.Ax c) (i : W.Fam) (a : ℂ) : (fun _ : W.Pt i => a) ∈ W.Len i 1 := by
  have h1 : (fun _ : W.K => (1 : ℂ)) ∈ W.LenK i 1 :=
    Submodule.subset_span ⟨0, by simp, by simp [len], by simp [mono]⟩
  have h2 := ((((hP B c W hW.pl hW.a3).2 i).2.2.2.1 _ _ h1).2.2.2.1)
  have := Submodule.smul_mem _ a h2
  convert this using 1
  funext z; simp

theorem flat_member (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hPl : ∀ (B : Places) (l : B.P → W.Pt i → ℂ) μ z,
    MvPowerSeries.coeff μ (QuadraticExpSeries l) z = MvPowerSeries.coeff μ (QuadraticExpSeries fun p => l p z)) {e₂ R : ℝ}
    (M : Mem' W c i e₂ (2 + h * 2 + (2 + h * 2) + (2 + h * 2 + (2 + h * 2))) R h) (P : Choice W c i n₀ ψ η j)
    (vdm : Bool) (e₃ e₄ : ℝ)
    {C Kk : ℝ} (hC : ∀ a b : ℝ, 0 ≤ a + b → TwiceDiffBoundedCut C (-a) b (twoPointCutoff a b))
    (hKk : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → Integrable (fun t : ℝ => kk (σ + t * I)) ∧
      ∫ t : ℝ, ‖kk (σ + t * I)‖ ≤ Kk / σ) (hKk0 : 0 ≤ Kk) {W₀ : ℝ}
    (hWQ : C * ((2 * aa B + 4) * W.N + 2) * (2 * Real.exp (W.N + 1)) * LargeMemberFactorialConstant W.N h *
      (Real.exp e₄ * Kk) ≤ W₀)
    {m : ℝ} (hl : Lin W c i e₂ m) {K₁ Ks Kss : ℝ} (hK₁ : 0 ≤ K₁) (hKs0 : 0 ≤ Ks) (hKss : 0 ≤ Kss)
    (hKs : ∀ (l : B.P → ℂ) (Y : ℝ) (s : Finset (B.P →₀ ℕ)), 1 ≤ Y → (∀ p, ‖l p‖ ≤ m * nm p) →
      (∀ μ ∈ s, (len μ : ℝ) ≤ Y) →
      ∑ μ ∈ s, ‖mono (fun _ : B.P => (K₁ : ℂ)) μ‖ * ‖MvPowerSeries.coeff μ (QuadraticExpSeries l)‖ ≤ Ks * Y ^ (3 : ℕ))
    (hb : ∀ a, ArtinGalois.A6.Tame W c i (2 + h * 2 + (2 + h * 2) + (2 + h * 2 + (2 + h * 2))) a → ∀ p, ‖a p‖ ≤ K₁)
    (hss : ‖ss W.S vdm h ψ η j‖ ≤ Kss * Real.exp (2 * h * (j + 2 * h)))
    {u u' : ℂ} (hu : u.re = ArtinGalois.A9.σ W) (hu' : u'.re = ArtinGalois.A9.σ W) :
    ArtinGalois.A9.Flat W c i vdm ψ η j e₂ e₃ e₄ u u' ∈ W.Len i (Real.exp (2 * Λ W i h j)) ∧
      ∀ z, ‖ArtinGalois.A9.Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z‖ ≤
        ((W₀ * R ^ (h + 2) * W.T i ^ (1 / 20 : ℝ) * Ks + C * Kss) ^ 2 +
          2 * W.T i ^ (16 * ((h : ℝ) + 1) ^ 2) * (W₀ * R ^ (h + 2) * W.T i ^ (1 / 20 : ℝ)) ^ 2 * Ks) *
        Real.exp (6 * Λ W i h j) := by
  have E := M.env
  have hM := E.hM
  have hW := E.hW
  obtain ⟨hR, hN1, hι, hι1, hlog, -, -, -, hT, hX0, -, -, hιR, -⟩ := M.big.facts
  obtain ⟨hj0, hjl, hΛ0, -⟩ := lam_le M.big P.hh' M.hlX P.hj1 P.hj2
  have hlX0 : 0 ≤ ArtinGalois.A9.lX W i := by linarith
  set q := W₀ * R ^ (h + 2) * W.T i ^ (1 / 20 : ℝ) with hq
  set L := Real.exp (Λ W i h j) with hL
  have hL1 : 1 ≤ L := Real.one_le_exp hΛ0
  have hTe : (W.T i ^ e₄) ^ W.ι i ≤ Real.exp e₄ := by
    rw [← Real.rpow_mul hT.le, Real.rpow_def_of_pos hT,
      show Real.log (W.T i) * (e₄ * W.ι i) = e₄ by
        rw [TowerWithFamilies.ι, TowerWithFamilies.𝓛]
        have : Real.log (W.T i) ≠ 0 := ne_of_gt (Real.log_pos (by linarith [M.big.T2]))
        field_simp]
  obtain ⟨hk1, hk2⟩ := hKk _ hι hι1
  have hc := hC ((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1) (ArtinGalois.A9.lX W i / 20 + 1) (by positivity)
  rw [← ηlo_eq] at hc
  have hd' : 2 + h * 2 ≤ 2 + h * 2 + (2 + h * 2) + (2 + h * 2 + (2 + h * 2)) := by omega
  have one : ∀ v : ℂ, v.re = ArtinGalois.A9.σ W →
      ArtinGalois.A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ArtinGalois.A9.ηlo W i) v ∈ W.Len i L ∧
      ∀ z, ‖ArtinGalois.A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ArtinGalois.A9.ηlo W i) v z‖ ≤ (q * Ks + C * Kss) * L ^ (3 : ℕ) := by
    intro v hv
    obtain ⟨q1, q2, -⟩ := tail_member M P vdm e₃ e₄ hC hKk hKk0 hWQ hv hv
    have hv0 := integral_weight_mul_monomial_eq_zero E hd' (fun a ha => (M.hS a ha).1) vdm ψ η j P.hη P.hd e₄ hT hTe ⟨hk1, hk2⟩ hc v
    obtain ⟨i1, i2⟩ := int_member hM hP hPl hW hl hK₁ hKs (n := _) hb hι.le q1
      (fun t => isShiftedTame_mono (isShiftedTame_theta_add ψ E P.hd v t) hd') hL1 fun μ hμ => hv0 μ (by simpa [hL, Λ] using hμ)
    refine ⟨Submodule.sub_mem _ i1 (((hP B c W hW.pl hW.a3).2 i).2.1 hL1 (one_mem hP hW i _)), fun z => ?_⟩
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((i2 z).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right q2 (by positivity)) (by ring))) ?_
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hc.bd 0).1 (hss.trans (mul_le_mul_of_nonneg_left ?_ hKss)) (norm_nonneg _)
      ((norm_nonneg _).trans (hc.bd 0).1)
    refine le_trans ?_ (le_self_pow₀ hL1 three_ne_zero)
    rw [hL]
    refine Real.exp_le_exp.2 ?_
    unfold Λ; linarith
  obtain ⟨a1, a2⟩ := one u hu
  obtain ⟨b1, b2⟩ := one u' hu'
  obtain ⟨-, -, t1, t2, t3, t4, t5⟩ := tail_member M P vdm e₃ e₄ hC hKk hKk0 hWQ hu hu'
  obtain ⟨c1, c2⟩ := int_member hM hP hPl hW hl hK₁ hKs (n := _) hb hι.le t1
    (fun t => isShiftedTame_mono (t3 t) (by omega)) (L := Real.exp (2 * Λ W i h j)) (Real.one_le_exp (by linarith)) t4
  have hLL : L * L = Real.exp (2 * Λ W i h j) := by rw [hL, ← Real.exp_add]; ring_nf
  constructor
  · have hb' := (((hP B c W hW.pl hW.a3).2 i).2.2.2.2.1 _ _ b1).2.2.1
    have hab := ((((hP B c W hW.pl hW.a3).2 i).2.2.2.2.1 _ _ a1).2.2.2.2.2 _ _ hb').1
    rw [hLL] at hab
    exact Submodule.sub_mem _ hab c1
  · intro z
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ((c2 z).trans ?_)
    · rw [norm_mul, Complex.norm_conj]
      refine (mul_le_mul (a2 z) (b2 z) (norm_nonneg _) ((norm_nonneg _).trans (a2 z))).trans_eq ?_
      rw [show Real.exp (6 * Λ W i h j) = L ^ (3 : ℕ) * L ^ (3 : ℕ) by
        rw [hL, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf]
      ring
    · refine le_of_le_of_eq (mul_le_mul_of_nonneg_right t5 (by positivity)) ?_
      rw [show Real.exp (6 * Λ W i h j) = Real.exp (2 * Λ W i h j) ^ (3 : ℕ) by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf]
      ring

end ArtinGaloisProofs.LowProductMeanSteps
