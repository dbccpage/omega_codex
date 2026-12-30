import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.Convolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseTestMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

theorem main : ConverseTheoremPreliminaries.St_base → WhittakerRays.St_cut → UnipotentTranslateCombinationExists → RamifiedGroupAndCharacterExist → RamifiedMeanExists → RamifiedOperatorDirectSide → RamifiedOperatorDualSide → St_muZd → ArchimedeanConverse.St_mu := by
  intro hb hcut h0 hX hA hD hW hZd k _ _ _ _ m S u₀ M hm hu hUn hMd
  have hmat := hb.mat
  have hc : AdelicGLComponentProperties k m := hb.cmp k m
  obtain ⟨μ₀, M0, s0, md0, le0, lev0, ne0, z0⟩ := h0 k m S u₀ M hu hMd
  obtain ⟨δ, ϖ₀, X, χ, M₁, hLv, hUf, hn, mx⟩ := hX k m S u₀ M0 hm hu hUn md0
  obtain ⟨μc, M', U, cut⟩ := hcut k (m + 1) 1 S M₁ 0 m one_ne_zero (Nat.zero_le _) (Nat.lt_succ_self _) ⟨u₀, hu⟩ mx.md.1
  have cut' : IsCut S M₁ μc M' U := cut
  obtain ⟨μX, mean⟩ := hA k m S u₀ δ ϖ₀ M0 X χ M₁ μc M' U mx cut'
  have e1 : ∀ φ : G k (m + 1) → ℂ, act (cv (cv μX μc) μ₀) φ = act μX (act μc (act μ₀ φ)) := fun φ => by rw [act_convolution, act_convolution]
  have sX : ∀ y ∈ μX.support, IsTrivialOffPlaces S y ∧ IsUnipotentFromRow m y := by
    intro y hy
    obtain ⟨x, hx, rfl, _⟩ := mean.1 y hy
    exact ⟨supportedOn_blockEmbed hmat (mx.on x hx), qs_uh_of_mat hmat x⟩
  have levF : ∀ φ : G k (m + 1) → ℂ, Lev S M φ → Lev S M' (act μc (act μ₀ φ)) := fun φ hφ => (cut.2.2.2.2 _ (lev_le mx.md.2 (lev0 φ hφ))).1
  refine ⟨cv (cv μX μc) μ₀, δ, ϖ₀, ?_, hLv, hUf, hn, ?_, ?_⟩
  · intro y hy
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := exists_mul_of_mem_support_convolution _ _ y hy
    obtain ⟨y₃, h₃, y₄, h₄, rfl⟩ := exists_mul_of_mem_support_convolution _ _ y₁ h₁
    exact on_mul (on_mul (sX y₃ h₃).1 (cut.2.1 y₄ h₄).1) (on_mono hu (s0 y₂ h₂).1)
  · intro Λ hT hL
    rw [e1]
    have hT0 : IsPartialWhittakerType 1 S 0 (act μ₀ Λ) := whittakerType_act hT μ₀
    have hL0 : Lev S M0 (act μ₀ Λ) := lev0 Λ hL
    obtain ⟨d1, d2⟩ := hD k m S u₀ δ ϖ₀ M0 X χ M₁ μc M' U μX hu mx cut' mean _ hT0 hL0
    refine ⟨d1, fun h => d2 (ne0 Λ hT hL h), hW k m S u₀ δ ϖ₀ M0 X χ M₁ μc M' U μX hu mx cut' mean _ hT0 hL0, ?_, ?_⟩
    · intro e x g hx hdet
      show act μX (act μc (act μ₀ Λ)) (uh (EisensteinSums.cS S (g * finitePlaceEmbedding u₀ x))) = _ * act μX (act μc (act μ₀ Λ)) (uh (EisensteinSums.cS S g))
      rw [cS_j hc hu, map_mul, mean.2.2 _ (levF Λ hL) _ (mx.inj e x hx).1, (mx.inj e x hx).2 hdet]
    · intro e x g hx hdet
      show act μX (act μc (act μ₀ Λ)) (wl (m + 1) * uh (EisensteinSums.cS S (g * finitePlaceEmbedding u₀ x))) = _ * act μX (act μc (act μ₀ Λ)) (wl (m + 1) * uh (EisensteinSums.cS S g))
      rw [cS_j hc hu, map_mul, ← mul_assoc, mean.2.2 _ (levF Λ hL) _ (mx.inj e x hx).1, (mx.inj e x hx).2 hdet]
  · intro Θ hΘ hI hL
    constructor
    · rw [act_convolution]
      refine z0 Θ hΘ hI hL _ fun y hy => ?_
      obtain ⟨y₃, h₃, y₄, h₄, rfl⟩ := exists_mul_of_mem_support_convolution _ _ y hy
      exact qs_localComponent u₀ m (((hmat (Ad k) (m + 1)).qs m).2.1 _ _ (sX y₃ h₃).2 (fun a b _ hab => (cut.2.1 y₄ h₄).2 a b hab))
    · rw [e1, ← act_convolution μc μ₀]
      refine hZd k m S u₀ δ ϖ₀ M0 X χ M₁ μX M' hu mx mean Θ hΘ hI (lev_le le0 hL) _ ?_
      rw [act_convolution]
      exact levF Θ (lev_univ hL)

end GeneralLinearForms.Proofs₂.ConverseTestMeasure
