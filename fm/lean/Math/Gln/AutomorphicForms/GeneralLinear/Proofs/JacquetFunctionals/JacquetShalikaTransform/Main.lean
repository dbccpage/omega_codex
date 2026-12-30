import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetShalikaTransform.ChangeOfVariables

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.CellParametrisation GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.CellBlockCoordinates GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity GeneralLinearForms.Proofs₂.TateConditionalConvergence

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

theorem main : InducedSpaceStability → ArchimedeanWhittaker.St_lam → HaarMeasureImageUnderLinearMap → LastColumnRestrictionBounds → St_tr1 → LastColumnCellSection → CellStableUnderSmallTranslation → ArchimedeanWhittaker.ExistsInducedSectionOfTestFunction := by
  intro k1d lamS lv _ tr1 celp mot 𝕜 _ _ _ μ m c hSD hc x₁ X hX ρ hρ1 hρ2
  obtain ⟨U0, S, hU0, h1U, hS, m1, m2, m3⟩ := mot 𝕜 m (tsupport ρ) hρ2
  have d1 : ∀ x ∈ S, ∀ η ∈ U0, (LowerLeftBlock₅ (GG x η).val).det ≠ 0 := fun x hx η hη => (cel_iff_det_Bk_ne_zero _).1 (m1 x hx η hη).1
  have sub : tsupport ρ ⊆ S := fun x hx => by
    by_contra hn
    obtain ⟨b1, b2, -⟩ := base x
    have dd : (LowerLeftBlock₅ (GG x 1).val).det ≠ 0 := by rw [b1, Matrix.det_one]; exact one_ne_zero
    exact m2 x hn 1 h1U ⟨(cel_iff_det_Bk_ne_zero (GG x 1)).2 dd, by
      show cxp (GG x 1) ∈ _
      rw [cellUnipotentCoordinate_eq _ dd, b2]; exact hx⟩
  have z : ∀ x ∉ S, ∀ η ∈ U0, cf x₁ ρ x η = 0 := fun x hx η hη => by
    unfold cf
    split_ifs with hd
    · have : xk (GG x η).val ∉ tsupport ρ := fun hm => m2 x hx η hη ⟨(cel_iff_det_Bk_ne_zero (GG x η)).2 hd, by
        show cxp (GG x η) ∈ _
        rw [cellUnipotentCoordinate_eq _ hd]; exact hm⟩
      unfold CoefficientKernel₂; rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · rfl
  refine ⟨U0 ∩ (fun η => η⁻¹) ⁻¹' U0, S, cf x₁ ρ, fun x η => lowerLeftBlock₆ (GG x η), hU0.inter (hU0.preimage continuous_inv), ⟨h1U, by simpa using h1U⟩, hS,
    fun x hx η hη => z x hx η hη.1, ?_, ?_, coefficient_apply_one x₁ ρ, mu_one, ?_⟩
  · intro p hp
    by_cases hpS : p.1 ∈ S
    · exact (continuousAt_cf_of_det_ne_zero x₁ ρ hρ1.continuous p (d1 _ hpS _ hp.2.1)).continuousWithinAt
    · have ev : ∀ᶠ q in 𝓝[Set.univ ×ˢ (U0 ∩ (fun η => η⁻¹) ⁻¹' U0)] p, cf x₁ ρ q.1 q.2 = 0 := by
        have o : IsOpen (Sᶜ ×ˢ (Set.univ : Set (GL (Fin (m + 1)) 𝕜))) := hS.isClosed.isOpen_compl.prod isOpen_univ
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (o.mem_nhds (⟨hpS, trivial⟩ : p ∈ Sᶜ ×ˢ Set.univ))] with q q1 q2
        exact z _ q2.1 _ q1.2.1
      exact (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq ev (z _ hpS _ hp.2.1)
  · exact (continuous_fst.comp_continuousOn m3).mono (Set.prod_mono subset_rfl Set.inter_subset_left)
  · intro f' hf'
    obtain ⟨t1, t2, -⟩ := celp 𝕜 m x₁ X f' hf' ρ ⟨hρ1, hρ2⟩
    refine ⟨LastColumnCellFunction x₁ f' ρ, t1, fun h η hη => ?_⟩
    have hF : (fun g => LastColumnCellFunction x₁ f' ρ (g * (up (Nat.le_succ m) h * η))) ∈ NormalisedPrincipalSeries (n := m + 1) (x₁ :: X) :=
      (k1d 𝕜 (m + 1) (x₁ :: X) _ _ t1 t1).2.2.2.2 _
    have dS : ∀ x ∈ tsupport ρ, (LowerLeftBlock₅ (GG x η⁻¹).val).det ≠ 0 := fun x hx => d1 x (sub hx) _ hη.2
    have tr := tr1 𝕜 μ m c hSD hc (lamS 𝕜 μ m c hSD hc) (lamS 𝕜 μ (m + 1) c hSD hc) x₁ X _ hX (isCompact_image_mulVec_xk_GG _ hρ2 h η⁻¹ dS) _ hF
      (car _ _ t2 h η dS)
    show lam μ c (x₁ :: X) (fun g => LastColumnCellFunction x₁ f' ρ (g * (up (Nat.le_succ m) h * η))) = _
    rw [tr, cov μ h (lv 𝕜 μ m hSD.1 h)]
    have pt : ∀ x : Fin m → 𝕜, lam μ c X (lastColumnRestriction (fun g => LastColumnCellFunction x₁ f' ρ (g * (up (Nat.le_succ m) h * η))) (h.val.mulVec x)) *
        ek (-(c * sup 0 (uc (h.val.mulVec x)))) =
        mp h.val.det (-1 / 2) * (cf x₁ ρ x η * Wf μ c X f' (h * lowerLeftBlock₆ (GG x η)) * ek (-(c * ∑ i, ArchimedeanWhittaker.lastRow₃ h i * x i))) := by
      intro x
      have e : lastColumnRestriction (fun g => LastColumnCellFunction x₁ f' ρ (g * (up (Nat.le_succ m) h * η))) (h.val.mulVec x) =
          (cf x₁ ρ x η * mp h.val.det (-1 / 2)) • fun k => f' (k * (h * lowerLeftBlock₆ (GG x η))) := by
        funext k
        show LastColumnCellFunction x₁ f' ρ (dlo k * (sg (m + 1))⁻¹ * uc (h.val.mulVec x) * (up (Nat.le_succ m) h * η)) * mp k.val.det (1 / 2) = _
        rw [ident]
        exact eval x₁ f' ρ k h x η
      rw [e, map_smul, sup_h, smul_eq_mul]
      show _ * Wf μ c X f' (h * lowerLeftBlock₆ (GG x η)) * _ = _
      ring
    simp only [pt]
    rw [integral_const_mul, ← mul_assoc, ← mp_1 (det_val_ne_zero₂ h), ← mp_add, show (1 + -1 / 2 : ℂ) = 1 / 2 by ring]

end GeneralLinearForms.Proofs₂.JacquetShalikaTransform
