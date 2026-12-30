import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.SchwartzSection

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierTriangularInversion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : ArchimedeanRankinSelberg.St_lin → UnipotentCoordinatesHaarInvariant → PiSchwartzFourierInversion → ArchimedeanRankinSelberg.SchwartzPartialIntegral → ArchimedeanRankinSelberg.SchwartzMulCharacter → UnipotentFoldingSelfDual := by
  intro hlin hnh hfi hsint hsek 𝕜 _ _ _ μ hSD n Ψ x
  have := hSD.1
  have hP : ((Measure.pi fun _ : L n => μ).prod (Measure.pi fun _ : Tri n => μ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hTG : ((Measure.pi fun _ : L n => μ).prod (Measure.pi fun _ : Tri n => μ)).HasTemperateGrowth := MeasureTheory.Measure.IsAddHaarMeasure.instHasTemperateGrowth (h := hP)
  obtain ⟨hN, hcN, -, hinv, -⟩ := hnh 𝕜 μ hSD.1 n
  have hm := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main 𝕜 n
  obtain ⟨X0, hX0⟩ := exX hsek Ψ x 0
  obtain ⟨hI0, G, hG⟩ := hsint (L n → 𝕜) (Tri n → 𝕜) (Measure.pi fun _ => μ) X0
  obtain ⟨Φ', h1, h2⟩ := hfi 𝕜 μ hSD (L n) G
  have key : ∀ u, f1 μ Ψ (nN u * x) = Φ' (cN (nN u : GL (Fin n) 𝕜)⁻¹) := by
    intro u
    obtain ⟨g, hg⟩ : ∃ g : GL (Fin n) 𝕜, g = nN u := ⟨_, rfl⟩
    have hU : Uni g := hg ▸ (hN u).1
    rw [← hg]
    have hgi : Uni g⁻¹ := GeneralLinearForms.Proofs₂.LongWeylElement.uni_inv hm g hU
    obtain ⟨v, hv⟩ : ∃ v, v = cN g⁻¹ := ⟨_, rfl⟩
    have hnv : nN v = g⁻¹ := hv ▸ hcN _ hgi
    rw [← hv]
    obtain ⟨X, hX⟩ := exX hsek Ψ x v
    have hF : ∀ c : Mx n 𝕜, X (T c) = Ψ (of.symm (of c * x.val)) * ek (of c * g⁻¹.val).trace := by
      intro c
      rw [hX, ← tr_n (hN v), hnv]
      have : low (T c).1 + tri (T c).2 = of c := congrArg of (S_T c)
      rw [this]
    have hdet : g.val.det = 1 := by
      simpa using congrArg Units.val ((hm.z0 g).2.2.2.2.2.2 hU)
    have hmp : (muM μ n n).map (fun c => of.symm (of c * g.val)) = muM μ n n := by
      rw [(hlin 𝕜 μ hSD.1 n n).2.2.2 g, hdet]
      simp [md]
    have hXT : Continuous fun c : Mx n 𝕜 => X (T c) := X.continuous.comp T_cont
    have hmg : Measurable fun c : Mx n 𝕜 => (of.symm (of c * g.val) : Mx n 𝕜) :=
      ((RightMulLinearEquiv g).toContinuousLinearEquiv.continuous).measurable
    calc f1 μ Ψ (g * x) = ∫ c, X (T (of.symm (of c * g.val))) ∂muM μ n n := by
          unfold f1
          refine integral_congr_ae (.of_forall fun c => ?_)
          simp only
          rw [hF]
          have e1 : of (of.symm (of c * g.val)) = of c * g.val := rfl
          rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = ∫ c, X (T c) ∂muM μ n n := by
          conv_rhs => rw [← hmp]
          rw [integral_map hmg.aemeasurable hXT.aestronglyMeasurable]
      _ = ∫ z, X z ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
          rw [← (T_mp μ).map_eq, integral_map (T_mp μ).measurable.aemeasurable X.continuous.aestronglyMeasurable]
      _ = ∫ w, ∫ b, X (w, b) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) := integral_prod _ X.integrable
      _ = ∫ w, G w * ek (∑ p, w p * v p) ∂(Measure.pi fun _ => μ) := by
          congr 1; funext w
          rw [hG, ← integral_mul_const]
          congr 1; funext b
          rw [hX, hX0, addChar_map_add, addChar_map_add]
          simp [addChar_zero₃, mul_assoc]
      _ = Φ' v := (h1 v).symm
  have hKc : Continuous fun v : L n → 𝕜 => Φ' v * ek (∑ p, v p * (-J') p) :=
    Φ'.continuous.mul (addChar_continuous.comp (by fun_prop))
  have hK : ∀ u, ek (sup 0 (nN u : GL (Fin n) 𝕜)) * f1 μ Ψ (nN u * x) =
      (fun v : L n → 𝕜 => Φ' v * ek (∑ p, v p * (-J') p)) (cN (nN u : GL (Fin n) 𝕜)⁻¹) := by
    intro u
    have hgi := GeneralLinearForms.Proofs₂.LongWeylElement.uni_inv hm _ (hN u).1
    have h3 := sup_n (hN (cN (nN u : GL (Fin n) 𝕜)⁻¹))
    rw [hcN _ hgi, GeneralLinearForms.Proofs₂.LongWeylElement.sup_inv hm _ (hN u).1] at h3
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [key, mul_comm, ← h3, neg_neg]
  have h4 := integral_map (μ := Measure.pi fun _ : L n => μ) hinv.measurable.aemeasurable (f := fun v : L n → 𝕜 => Φ' v * ek (∑ p, v p * (-J') p))
    hKc.aestronglyMeasurable
  rw [hinv.map_eq] at h4
  rw [integral_congr_ae (.of_forall hK), ← h4, h2, neg_neg, hG, f3]
  congr 1; funext b
  rw [hX0, low_J, add_comm (tri b)]
  simp

end GeneralLinearForms.Proofs₂.PartialFourierTriangularInversion
