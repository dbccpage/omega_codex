import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.BlockIntegrals
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem uRg_cont : Continuous (firstRowUnipotent₂ (x := x) (m := m)) :=
  continuous_unipotentChart.comp (continuous_rightChart.comp (continuous_const.prodMk continuous_id))

theorem part1 (D : Ms x) {F : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K → ℝ≥0∞}
    (hF : Measurable (fun M : Fin (m + 1) → Fin (m + 1) → x.K => F (Matrix.of M)))
    (hN : ∀ v M, (∀ p : ArtinGalois.LocalZetaUnfolding.UnipotentIndex (m + 1), p.1.2.val + 1 = m + 1 → v p = 0) → F (ArtinGalois.LocalZetaUnfolding.unip v * M) = F M)
    {t : x.K} (ht : t ≠ 0) :
    ArtinGalois.LocalZetaUnfolding.iwasawaLintegral D (fun M => ∫⁻ v, F (ArtinGalois.LocalZetaUnfolding.uL (n := m + 1) v * M) ∂Measure.pi fun _ => D.dx) =
    ArtinGalois.LocalZetaUnfolding.iwasawaLintegral D fun M => ∫⁻ r, F ((ArtinGalois.LocalZetaUnfolding.cm (n := m + 1) fun i => if i.val = 0 then t else 0)⁻¹ *
      ArtinGalois.LocalZetaUnfolding.uR (n := m + 1) r * M) ∂Measure.pi fun _ => D.dx := by
  have := D.haar
  obtain ⟨c0, -, hc0⟩ := lintegral_eq_mul_unipotentQuotientIntegral (n := m + 1) D
  rw [hc0, hc0]
  congr 1
  obtain ⟨cn, cn0, hcn⟩ := nu_coord (n := m + 1) D
  let Fg : x.G (m + 1) → ℝ≥0∞ := fun g => F g.val
  have hFg : Measurable Fg := meas_comp hF continuous_id
  have inv : ∀ b X, Fg (eN b * X) = Fg X := fun b X => by
    show F (eN b * X).val = F X.val
    rw [Units.val_mul, unipotent_block_val]; exact hN _ _ (cL_last b)
  let A := BlockCutOff (m := m) D (cn : ℝ≥0∞)
  have hA : Measurable A := blockCutOff_meas D _
  have one : ∀ h, ∫⁻ b, A (eN b * h) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m => D.dx) = 1 := blockCutOff_one D hcn
  have out : ∀ (P : (Fin m → x.K) → x.G (m + 1)), Measurable P →
      ∫⁻ b, ∫⁻ w, Fg (eN b * P w) * A (eN b * P w) ∂(Measure.pi fun _ : Fin m => D.dx)
        ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m => D.dx) = ∫⁻ w, Fg (P w) ∂(Measure.pi fun _ : Fin m => D.dx) := by
    intro P hP
    simp only [inv]
    rw [lintegral_lintegral_swap ((hFg.comp (hP.comp measurable_snd)).mul
      (hA.comp ((continuous_eN.measurable.comp measurable_fst).mul (hP.comp measurable_snd)))).aemeasurable]
    refine lintegral_congr fun w => ?_
    have hm : Measurable fun b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K => A (eN b * P w) := hA.comp (continuous_eN.measurable.mul_const _)
    rw [lintegral_const_mul _ hm, one, mul_one]
  have L : ∀ g : x.G (m + 1), ∫⁻ u, Fg (u.1 * g) * A (u.1 * g) ∂nu x (m + 1) =
      cn * ∫⁻ v, F (ArtinGalois.LocalZetaUnfolding.uL (n := m + 1) v * g.val) ∂Measure.pi fun _ => D.dx := by
    intro g
    have hφ : Measurable fun u : x.G (m + 1) => Fg (u * g) * A (u * g) :=
      (hFg.comp (measurable_mul_const g)).mul (hA.comp (measurable_mul_const g))
    rw [hcn _ hφ, chart_L D _ hφ]
    congr 1
    have e : ∀ b, ∫⁻ v, Fg (lastColumnUnipotent₃ v * eN b * g) * A (lastColumnUnipotent₃ v * eN b * g) ∂(Measure.pi fun _ : Fin m => D.dx) =
        ∫⁻ w, Fg (eN b * (lastColumnUnipotent₃ w * g)) * A (eN b * (lastColumnUnipotent₃ w * g)) ∂(Measure.pi fun _ : Fin m => D.dx) := fun b => by
      refine (slide D (fun u => Fg (u * g) * A (u * g)) hφ b).trans ?_
      simp only [mul_assoc]
    simp only [e]
    rw [out (fun w => lastColumnUnipotent₃ w * g) (uLg_cont.measurable.mul_const g)]
    refine lintegral_congr fun w => ?_
    show F (lastColumnUnipotent₃ w * g).val = _
    rw [Units.val_mul, uLg_val]
  have R : ∀ g : x.G (m + 1), ∫⁻ u, Fg ((CompanionShiftGL ht)⁻¹ * (u.1 * g)) * A ((CompanionShiftGL ht)⁻¹ * (u.1 * g)) ∂nu x (m + 1) =
      cn * ∫⁻ r, F ((ArtinGalois.LocalZetaUnfolding.cm (n := m + 1) fun i => if i.val = 0 then t else 0)⁻¹ *
        ArtinGalois.LocalZetaUnfolding.uR (n := m + 1) r * g.val) ∂Measure.pi fun _ => D.dx := by
    intro g
    have hφ : Measurable fun u : x.G (m + 1) => Fg ((CompanionShiftGL ht)⁻¹ * (u * g)) * A ((CompanionShiftGL ht)⁻¹ * (u * g)) :=
      (hFg.comp ((measurable_mul_const g).const_mul _)).mul (hA.comp ((measurable_mul_const g).const_mul _))
    rw [hcn _ hφ, chart_R D _ hφ]
    congr 1
    have e : ∀ b v, (CompanionShiftGL ht)⁻¹ * (lowerRightUnipotentBlock b * firstRowUnipotent₂ v * g) = eN b * ((CompanionShiftGL ht)⁻¹ * (firstRowUnipotent₂ v * g)) := fun b v => by
      have e0 : lowerRightUnipotentBlock b = CompanionShiftGL ht * eN b * (CompanionShiftGL ht)⁻¹ := by rw [companionShiftGL_mul_unipotent_block, mul_inv_cancel_right]
      rw [e0]; group
    simp only [e]
    rw [out (fun w => (CompanionShiftGL ht)⁻¹ * (firstRowUnipotent₂ w * g)) ((uRg_cont.measurable.mul_const g).const_mul _)]
    refine lintegral_congr fun w => ?_
    show F ((CompanionShiftGL ht)⁻¹ * (firstRowUnipotent₂ w * g)).val = _
    rw [Units.val_mul, Units.val_mul, Cg_inv_val, uRg_val, mul_assoc]
  have e1 : Lam x (m + 1) (fun g => Fg g * A g) =
      cn * UnipotentQuotientIntegral₃ x (m + 1) (fun g => ∫⁻ v, F (ArtinGalois.LocalZetaUnfolding.uL (n := m + 1) v * g.val) ∂Measure.pi fun _ => D.dx) := by
    unfold Lam UnipotentQuotientIntegral₃
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    simp only [mul_assoc, L, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    ring
  have e2 : Lam x (m + 1) (fun g => Fg ((CompanionShiftGL ht)⁻¹ * g) * A ((CompanionShiftGL ht)⁻¹ * g)) =
      cn * UnipotentQuotientIntegral₃ x (m + 1) (fun g => ∫⁻ r, F ((ArtinGalois.LocalZetaUnfolding.cm (n := m + 1) fun i => if i.val = 0 then t else 0)⁻¹ *
        ArtinGalois.LocalZetaUnfolding.uR (n := m + 1) r * g.val) ∂Measure.pi fun _ => D.dx) := by
    unfold Lam UnipotentQuotientIntegral₃
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    simp only [mul_assoc _ (tμ (m + 1) x.v a), R, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    ring
  have e3 := lam_left (φ := fun g => Fg g * A g) (hFg.mul hA) (CompanionShiftGL ht)⁻¹
  rw [e3, e1] at e2
  exact (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.2 cn0) ENNReal.coe_ne_top).1 e2

end ArtinGaloisProofs.z6swap
