import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergBase.ProductIntegrand
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.Main

open Matrix MeasureTheory Filter
open scoped Topology ENNReal Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂.ParameterTestIntegral GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
variable {𝕜 : Type} [RCLike 𝕜] {n r N : ℕ}

theorem cont_up (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {m n : ℕ} (h : m ≤ n) :
    Continuous (up (R := R) h) := by
  unfold up
  apply Continuous.units_map
  show Continuous fun g : Matrix (Fin m) (Fin m) R => (1 + inc R n m * (g - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R)
  fun_prop

theorem one_le_size₂ (x : GL (Fin n) 𝕜) : 1 ≤ bn x := by
  unfold bn
  have : 0 ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  linarith

theorem group_integral_mul_const_right [MeasurableSpace 𝕜] (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun g => F g * c) = GeneralLinearIntegral μ F * c := by
  unfold GeneralLinearIntegral
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [extend_zero_eq_ite_isUnit]
  split_ifs <;> ring

def FubiniIntegrand (r : ℕ) (W : GL (Fin (N + 1)) 𝕜 → ℂ) (y₀ : GL (Fin (N + 1)) 𝕜) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) :
    GL (Fin (N + 1)) 𝕜 × GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) → ℂ :=
  fun z => TransposeInverseTranslate r W y₀ (up N.le_succ (lw z.2.1 z.2.2) * z.1) * W' z.2.1 * mp z.2.1.val.det (s - (((N + 1 : ℕ) : ℂ) - r) / 2)

theorem continuous_Pq (h : r ≤ N) (W : GL (Fin (N + 1)) 𝕜 → ℂ) (y₀ : GL (Fin (N + 1)) 𝕜) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ)
    (hV : Continuous (TransposeInverseTranslate r W y₀)) (hW' : Continuous W') : Continuous (FubiniIntegrand r W y₀ W' s) := by
  unfold FubiniIntegrand
  refine ((hV.comp (((cont_up 𝕜 N.le_succ).comp ((continuous_lower_block h).comp continuous_snd)).mul continuous_fst)).mul
    (hW'.comp (continuous_fst.comp continuous_snd))).mul ?_
  unfold mp
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (L_cont.comp (continuous_fst.comp continuous_snd))))

theorem main : AuxiliaryWhittakerModerateGrowth → FarLeftKernelIntegralIdentity := by
  intro hbV 𝕜 _ _ _ μ hμ N r hr ν hν T e W W' σ E hF hW hW' y₀ κ a cV q s G hκ hI ha hker hs hG hmaj
  have hrN : r ≤ N := Nat.lt_succ_iff.1 hr
  obtain ⟨hVc, -, -, -, ⟨C₀, hC1, hBn⟩, hWV⟩ := hbV 𝕜 N r hrN W y₀ hW
  have i1 : μ.IsAddHaarMeasure := hμ.1
  have i2 : IsProbabilityMeasure ν := hν.1
  have j0 : SigmaFinite μ := inferInstance
  have j1 : (Measure.pi fun _ : Fin (N + 1 - r - 1) => μ).IsAddHaarMeasure := inferInstance
  have j2 : SigmaFinite (Measure.pi fun _ : Fin (N + 1 - r - 1) => μ) := inferInstance
  have i3 : (muM μ r (N + 1 - r - 1)).IsAddHaarMeasure := by unfold muM; infer_instance
  have i4 : SigmaFinite (muM μ r (N + 1 - r - 1)) := by unfold muM; infer_instance
  set ρ := (ν.prod (Measure.pi fun _ : Fin r => μ)).prod (muM μ r (N + 1 - r - 1)) with hρ
  have i5 : SFinite ρ := by rw [hρ]; infer_instance
  have hΦ := continuous_Pq hrN W y₀ W' s hVc hW'
  have hJ : ∀ g p, inI (dualZetaInnerIntegrand (fun x => W (x * yg r y₀ g)) (fun x => W' (x * 1)) s p.2) p.1.1 p.1.2 = ParametrisedIntegrand (FubiniIntegrand r W y₀ W' s) g p := by
    intro g p
    unfold ParametrisedIntegrand
    congr 1
    funext x
    unfold dualZetaInnerIntegrand FubiniIntegrand
    simp only [hWV, mul_one]
  have hb : ∀ g p, IsUnitaryGL p.1.1 → ‖ParametrisedIntegrand (FubiniIntegrand r W y₀ W' s) g p‖ ≤ (C₀ * bn g) ^ q * G p := fun g p hp => by
    rw [← hJ]; exact hmaj _ _ (one_le_mul_of_one_le_of_one_le hC1 (one_le_size₂ g)) (hBn g) p hp
  have hae : ∀ᵐ p ∂ρ, IsUnitaryGL p.1.1 := ae_unitary_prod_prod ν _ _ hν.2.1
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hC1
  have hJi := integrable_JJ ρ (FubiniIntegrand r W y₀ W' s) hΦ q C₀ hC0 G hG hae hb
  have hzd : ∀ g, zd μ ν (fun x => W (x * yg r y₀ g)) (fun x => W' (x * 1)) s = ∫ p, ParametrisedIntegrand (FubiniIntegrand r W y₀ W' s) g p ∂ρ := by
    intro g
    rw [hρ, integral_prod _ (hJi g), integral_prod _ (hJi g).integral_prod_left]
    unfold zd UnipotentQuotientIntegral₄
    refine integral_congr_ae (Eventually.of_forall fun o => integral_congr_ae (Eventually.of_forall fun t => ?_))
    simp only [← hJ]
    unfold inI
    by_cases h : ∀ i, t i ≠ 0
    · simp only [dif_pos h]
      unfold archDualZetaIntegrand dualZetaInnerIntegrand
      rw [integral_mul_const, integral_mul_const, integral_mul_const]
    · simp only [dif_neg h, integral_zero]
  have e1 : (fun g => κ g * E (yg r y₀ g) 1 s) = fun g => (κ g * ∫ p, ParametrisedIntegrand (FubiniIntegrand r W y₀ W' s) g p ∂ρ) * (e * GaussianGammaProductRight 𝕜 T s) := by
    funext g
    rw [← hF.eqL _ _ s hs, hzd]; ring
  rw [e1, group_integral_mul_const_right, fubini_product_integrand μ ρ (FubiniIntegrand r W y₀ W' s) hΦ κ hκ q C₀ hC0 G hG hI hae hb]
  have e2 : ∀ p : IntegrationDomain 𝕜 r (N + 1 - r - 1), GeneralLinearIntegral μ (fun g => κ g * ParametrisedIntegrand (FubiniIntegrand r W y₀ W' s) g p) =
      cV * inI (fun x => a (lw x p.2) * W' x * mp x.val.det (s - (((N + 1 : ℕ) : ℂ) - r) / 2)) p.1.1 p.1.2 := by
    intro p
    unfold ParametrisedIntegrand inI
    by_cases h : ∀ i, p.1.2 i ≠ 0
    · simp only [dif_pos h]
      unfold FubiniIntegrand
      simp only []
      set x' := dg (fun i => Units.mk0 _ (h i)) * p.1.1 with hx'
      have : (fun g => κ g * (TransposeInverseTranslate r W y₀ (up N.le_succ (lw x' p.2) * g) * W' x' * mp x'.val.det (s - (((N + 1 : ℕ) : ℂ) - r) / 2) *
          ∏ i : Fin r, mp (p.1.2 i) (2 * i.val - r))) = fun g => (TransposeInverseTranslate r W y₀ (up N.le_succ (lw x' p.2) * g) * κ g) *
          (W' x' * mp x'.val.det (s - (((N + 1 : ℕ) : ℂ) - r) / 2) * ∏ i : Fin r, mp (p.1.2 i) (2 * i.val - r)) := by
        funext g; ring
      rw [this, group_integral_mul_const_right, hker]; ring
    · simp only [dif_neg h]
      rw [group_integral_mul_const_right]; simp
  simp_rw [e2]
  rw [integral_const_mul]
  ring

end GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini
