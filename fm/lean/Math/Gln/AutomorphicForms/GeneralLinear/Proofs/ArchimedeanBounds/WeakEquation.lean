import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.CapelliKernels
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.Uniqueness

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanWeakEquation
open GeneralLinearForms.RankinSelbergDefinitions hiding IsSmoothVector₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.ArchimedeanBounds_res GeneralLinearForms.Proofs₂.CapelliProducts GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasure GeneralLinearForms.Proofs₂.ArchimedeanBounds_der GeneralLinearForms.Proofs₂.ArchimedeanCapelliKernels

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

variable {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H} {φ : H → ℂ} {l : Multiset ℂ} {ν : Measure (GL (Fin n) 𝕜)}

theorem sc : SecondCountableTopology (GL (Fin n) 𝕜) := emb.isEmbedding.secondCountableTopology
theorem lcs : LocallyCompactSpace (GL (Fin n) 𝕜) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact emb.locallyCompactSpace

theorem inf_tr (h : InfAt j φ l) (g : H) : InfAt (J 𝕜 n) (fun x => φ (g * j x)) l :=
  ⟨h.1, InfinitesimalCharacterTransport.smoothAt_translate₂ j φ h.2.1 g, fun u x => by rw [← InfinitesimalCharacterTransport.cap_tr, h.2.2]⟩

theorem infAt_rightTranslate (hK : ArchimedeanModels.CapelliCommutesWithRightTranslation) {w : GL (Fin n) 𝕜 → ℂ} (h : InfAt (J 𝕜 n) w l) (x : GL (Fin n) 𝕜) : InfAt (J 𝕜 n) (fun y => w (y * x)) l :=
  ⟨h.1, smoothGL_mul_right h.2.1 x, fun u y => by rw [hK 𝕜 n w u y x h.2.1, h.2.2]⟩

theorem convolution_translate_eq (α : GL (Fin n) 𝕜 → ℂ) (g : H) : (fun h => AdaptedFunctions.cj ν j α φ (g * j h)) = AdaptedFunctions.cj ν (J 𝕜 n) α fun x => φ (g * j x) := by
  funext h; simp only [AdaptedFunctions.cj, map_mul, mul_assoc, MonoidHom.id_apply]

theorem weakEquation_rightTranslate (hK : ArchimedeanModels.CapelliCommutesWithRightTranslation) (hν : IsBiInvariantHaarMeasure ν) (h : WkI ν j l φ) (x : GL (Fin n) 𝕜) (y : H) (hy : ∀ h, y * j h = j h * y) : WkI ν j l fun g => φ (g * (j x * y)) := by
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have := hν.2.1
  refine ⟨h.1, fun F hF g => ?_⟩
  have := h.2 (fun z => F (z * x⁻¹)) ⟨compactSupport_rightTranslate hF.1 _, fun w hw => by
    rw [← integral_mul_right_eq_self _ x]
    simpa using hF.2 _ (infAt_rightTranslate hK hw x)⟩ (g * y)
  rw [AdaptedFunctions.cj, ← integral_mul_right_eq_self _ x] at this
  rw [← this, AdaptedFunctions.cj]
  congr 1; funext z
  rw [mul_inv_cancel_right, mul_assoc g y, hy, map_mul]
  simp only [mul_assoc]

theorem weakEquation_convolution (hK : ArchimedeanModels.CapelliCommutesWithRightTranslation) (hν : IsBiInvariantHaarMeasure ν) (h : WkI ν j l φ) (hc : ∀ g, Continuous fun x => φ (g * j x)) {α : GL (Fin n) 𝕜 → ℂ} (hα : IsContinuousCompactSupport₅ α) :
    WkI ν j l (AdaptedFunctions.cj ν j α φ) := by
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have := sc (𝕜 := 𝕜) (n := n)
  have := lcs (𝕜 := 𝕜) (n := n)
  have := hν.1
  refine ⟨h.1, fun F hF g => ?_⟩
  have hi : Integrable (Function.uncurry fun z x => F z * (α x * φ (g * j (z * x)))) (ν.prod ν) := by
    refine Continuous.integrable_of_hasCompactSupport ((hF.1.1.comp continuous_fst).mul ((hα.1.comp continuous_snd).mul ((hc g).comp continuous_mul)))
      (HasCompactSupport.intro (hF.1.2.isCompact.prod hα.2.isCompact) fun p hp => ?_)
    rcases not_and_or.1 hp with h | h <;> simp [Function.uncurry, image_eq_zero_of_notMem_tsupport h]
  have e := integral_integral_swap hi
  simp only [AdaptedFunctions.cj, ← integral_const_mul, mul_assoc, ← map_mul]
  rw [e]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have := (weakEquation_rightTranslate hK hν h x 1 (by simp)).2 F hF g
  simp only [AdaptedFunctions.cj, mul_one, mul_assoc, ← map_mul] at this
  simp only [mul_left_comm (F _), integral_const_mul, this, mul_zero, Pi.zero_apply]

theorem infAt_convolution_of_weakEquation (hp : ArchimedeanBounds.TestFunctionConvolutionTransfer) (hd : ArchimedeanBounds.St_der) (hν : IsBiInvariantHaarMeasure ν) (h : WkI ν j l φ) (hc : ∀ g, Continuous fun x => φ (g * j x)) {α : GL (Fin n) 𝕜 → ℂ} (hα : IsTestFunction₂ α) :
    InfAt j (AdaptedFunctions.cj ν j α φ) l := by
  refine ⟨h.1, fun g => ?_, fun u g => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := (hd 𝕜 n ν α hν hα).1 _ (hc g) 1
    exact ⟨Φ, h1, fun x => by rw [← h2 x, one_mul]; exact congrFun (convolution_translate_eq α g) x⟩
  · obtain ⟨α', h1, -, h3, h4⟩ := hp 𝕜 n ν α [u] hν hα
    have e1 := InfinitesimalCharacterTransport.cap_tr j u (AdaptedFunctions.cj ν j α φ) g 1
    rw [map_one, mul_one, convolution_translate_eq] at e1
    have e2 := h.2 _ ⟨cc_lin hα.1 h1.1 (l.map (u + ·)).prod, fun w hw => by
      have := congrFun (h3 w hw.2.1) 1
      simp only [AdaptedFunctions.cj, one_mul, MonoidHom.id_apply, caps, List.foldr_cons, List.foldr_nil, hw.2.2, mul_left_comm (α _), integral_const_mul] at this
      rw [int_lin hν hα.1 h1.1 (continuous_of_smoothGL hw.2.1), this, sub_self]⟩ g
    rw [AdaptedFunctions.cj, int_lin hν hα.1 h1.1 (hc g), sub_eq_zero] at e2
    refine e1.trans ((congrFun (h4 _ (hc g)) 1).trans ?_)
    simp only [AdaptedFunctions.cj, one_mul, MonoidHom.id_apply]
    exact e2

theorem exists_test_convolution_ne_zero (hm : ArchimedeanBounds.HaarMeasureAndTestFunctionsExist) (hν : IsBiInvariantHaarMeasure ν) {g : H} (hg : φ g ≠ 0) (hc : Continuous fun x => φ (g * j x)) : ∃ α, IsTestFunction₂ α ∧ AdaptedFunctions.cj ν j α φ g ≠ 0 := by
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have := hν.1
  have hp : 0 < ‖φ g‖ := norm_pos_iff.2 hg
  obtain ⟨α, h1, h2, h3, h4⟩ := (hm 𝕜 n).2 ν hν {x | ‖φ g - φ (g * j x)‖ < ‖φ g‖ / 2}
    ((isOpen_lt (continuous_const.sub hc).norm continuous_const).mem_nhds (by simpa using hp))
  refine ⟨_, h1, fun h0 => ?_⟩
  have i0 : Integrable (fun x => (α x : ℂ)) ν := h1.1.1.integrable_of_hasCompactSupport h1.1.2
  have i1 : Integrable (fun x => (α x : ℂ) * φ (g * j x)) ν := (h1.1.1.mul hc).integrable_of_hasCompactSupport h1.1.2.mul_right
  have e : ∫ x, (α x : ℂ) * (φ g - φ (g * j x)) ∂ν = φ g := by
    simp only [mul_sub]
    rw [integral_sub (i0.mul_const _) i1, integral_mul_const, integral_complex_ofReal, h4, show ∫ x, (α x : ℂ) * φ (g * j x) ∂ν = 0 from h0]; simp
  have := norm_integral_le_of_norm_le (f := fun x => (α x : ℂ) * (φ g - φ (g * j x))) (g := fun x => α x * (‖φ g‖ / 2))
    ((by simpa using i0.re : Integrable α ν).mul_const _) (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h2 x).1]
      by_cases hx : α x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (h3 (subset_tsupport _ hx))) (h2 x).1)
  rw [e, integral_mul_const, h4] at this
  linarith

def kz (Ψ : Mx n 𝕜 → ℂ) (x : CharacterEntry) (y : GL (Fin n) 𝕜) : ℂ := Ψ y.val * ch x (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ)

theorem compactSupport_kz (hc : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) {Ψ : Mx n 𝕜 → ℂ} (h : Cpt Ψ) (x : CharacterEntry) : IsContinuousCompactSupport₅ (kz Ψ x) := by
  have c1 : Continuous fun y : GL (Fin n) 𝕜 => md (dt y).val :=
    (Continuous.matrix_det (Units.continuous_val : Continuous fun y : GL (Fin n) 𝕜 => y.val)).norm.pow _
  refine ⟨((h.1.comp emb.continuous).mul (continuous_of_smoothGL (hc 𝕜 n x).1)).mul (continuous_ofReal.comp (c1.rpow_const fun y => Or.inl
    (pow_ne_zero _ (norm_ne_zero_iff.2 (dt y).ne_zero)))), HasCompactSupport.intro (emb.isInducing.isCompact_preimage' h.2.1.isCompact fun y hy => ?_) fun y hy => ?_⟩
  · exact ⟨(h.2.2 hy : IsUnit _).unit, rfl⟩
  · rw [kz, show Ψ y.val = 0 from image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]

theorem wAt_of_weakEquation [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hZ : ArchimedeanModels.CapelliZetaIntegralRecursion) (hD : DeterminantOperators.DeterminantOperatorTestFunctions) (hg : ArchimedeanWhittakerIntegrals.St_hg) (hch : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hν : IsBiInvariantHaarMeasure ν) (h : WkI ν j l φ)
    (hc : ∀ g, Continuous fun x => φ (g * j x)) : DeterminantOperators.WAt j φ l := by
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have := sc (𝕜 := 𝕜) (n := n)
  have := lcs (𝕜 := 𝕜) (n := n)
  have := hν.1
  intro μ hμ β x g hβ
  obtain ⟨ν', a1, a2, a3, a4⟩ := hg 𝕜 μ hμ n
  have hβ' := (hD 𝕜 n β hβ).1
  have k1 := compactSupport_kz hch hβ.1 x
  have k2 := compactSupport_kz hch hβ'.1 (x + ArchimedeanModels.e1 𝕜)
  have zl : ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (g : H) Ψ x, ArchimedeanModels.GodementJacquetIntegralLeft μ j φ Ψ x g = ∫ y, kz Ψ x y * φ (g * j y) ∂ν' := by
    intro H _ j φ g Ψ x
    rw [ArchimedeanModels.GodementJacquetIntegralLeft, (a4 _).2]
    congr 1; funext y; rw [kz]; ring
  have e := h.2 _ ⟨cc_lin k1 k2 ((-1) ^ n * (l.map (rA 𝕜 x + ·)).prod), fun w hw => by
    have := (hZ 𝕜 μ n _ (J 𝕜 n) w l β (DeterminantOperators.MatrixDetOperator β) x 1 hμ hβ.1 hβ.2 hβ'.1).1 hw fun y => extendZero_apply_toMatrix _ y
    rw [zl, zl] at this
    simp only [one_mul, MonoidHom.id_apply] at this
    rw [Measure.isMulLeftInvariant_eq_smul ν ν', integral_smul_nnreal_measure, int_lin ⟨a1, a2, a3⟩ k1 k2 (continuous_of_smoothGL hw.2.1), this, sub_self, smul_zero]⟩ g
  rw [zl, zl, ← sub_eq_zero, ← int_lin ⟨a1, a2, a3⟩ k1 k2 (hc g), Measure.isMulLeftInvariant_eq_smul ν' ν, integral_smul_nnreal_measure]
  exact smul_eq_zero_of_right _ e

theorem main : ArchimedeanModels.CapelliCommutesWithRightTranslation → ArchimedeanModels.CapelliZetaIntegralRecursion → ArchimedeanModels.DetCharacterShiftsDiagonalOperators → DeterminantOperators.DeterminantOperatorTestFunctions → ArchimedeanWhittakerIntegrals.St_hg → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.St_der → ArchimedeanBounds.TestFunctionConvolutionTransfer → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates := by
  intro hK hZ hch hD hg hm hd hp 𝕜 _ _ _ n ν H _ j φ l hν
  refine ⟨fun h => ⟨h.1, fun F hF g => hF.2 _ (inf_tr h g)⟩, fun h => ⟨weakEquation_rightTranslate hK hν h, fun hc => ⟨fun α => weakEquation_convolution hK hν h hc, fun α => infAt_convolution_of_weakEquation hp hd hν h hc,
    fun l' h0 h' => ?_, wAt_of_weakEquation hZ hD hg hch hν h hc⟩⟩⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨α, a1, a2⟩ := exists_test_convolution_ne_zero hm hν hg (hc g)
  exact LocalParameterUniqueness₂.inf_uniq j _ g a2 _ _ (infAt_convolution_of_weakEquation hp hd hν h' hc a1) (infAt_convolution_of_weakEquation hp hd hν h hc a1)

end GeneralLinearForms.Proofs₂.ArchimedeanWeakEquation
