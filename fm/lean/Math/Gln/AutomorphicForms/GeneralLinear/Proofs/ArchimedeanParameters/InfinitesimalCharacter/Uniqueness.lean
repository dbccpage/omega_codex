import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.VectorWithLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.GammaFactorGrowth GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂

section
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure] (A : UniformInfinitePlaces k 𝕜 ι) (i : ι)

theorem kill' (hK : CapelliCommutesWithRightTranslation) (u : ℂ) {w : G k n → ℂ} (hs : SmoothAt (jA A i) w) (l : ℂ) (he : ∀ g, capelli (jA A i) u w g = l * w g)
    {κ κ' : Mx n 𝕜 → ℂ} (hκ : Cpt κ) (hκ' : Cpt κ')
    (t : ∀ F : GL (Fin n) 𝕜 → ℂ, SmoothAt (MonoidHom.id _) F → GeneralLinearIntegral μ (fun x => κ x.val * capelli (MonoidHom.id _) u F x) = GeneralLinearIntegral μ fun x => κ' x.val * F x)
    (g' g : G k n) : cJ μ A i (fun x => κ' x.val - l * κ x.val) (fun y => w (y * g')) g = 0 := by
  obtain ⟨y, h, rfl, hc⟩ := split A i g'
  set W : GL (Fin n) 𝕜 → ℂ := fun z => w (g * h * jA A i z) with hW
  have hWs : Sm W := sm_of_smoothAt_jA A i hs (g * h)
  have e0 : ∀ x, w (g * jA A i x * (h * jA A i y)) = W (x * y) := fun x => by
    simp only [hW, map_mul]
    congr 1
    rw [mul_assoc g, ← mul_assoc (jA A i x), ← hc x]; simp only [mul_assoc]
  have e1 : ∀ z, capelli (MonoidHom.id _) u W z = l * W z := fun z => by rw [← cap_loc (jA A i) u w (g * h) z, he]
  simp only [cJ, e0]
  rw [IG_sub_mul_mul μ hκ hκ' (continuous_of_smoothGL (smoothGL_mul_right hWs y)), ← t _ (smoothGL_mul_right hWs y)]
  simp only [hK 𝕜 n W u _ y hWs, e1]
  rw [← groupIntegral_const_mul_left, sub_eq_zero]
  congr 1; funext x; ring

theorem convolution_sub_eq_eigenvalue_sub_mul (u : ℂ) {v : G k n → ℂ} (hs : SmoothAt (jA A i) v) (q : ℂ) (he : ∀ g, capelli (jA A i) u v g = q * v g)
    {κ κ' : Mx n 𝕜 → ℂ} (hκ : Cpt κ) (hκ' : Cpt κ')
    (t : ∀ F : GL (Fin n) 𝕜 → ℂ, SmoothAt (MonoidHom.id _) F → GeneralLinearIntegral μ (fun x => κ x.val * capelli (MonoidHom.id _) u F x) = GeneralLinearIntegral μ fun x => κ' x.val * F x)
    (l : ℂ) (g : G k n) : cJ μ A i (fun x => κ' x.val - l * κ x.val) v g = (q - l) * GeneralLinearIntegral μ fun x => κ x.val * v (g * jA A i x) := by
  have hWs : Sm fun z => v (g * jA A i z) := sm_of_smoothAt_jA A i hs g
  simp only [cJ]
  rw [IG_sub_mul_mul μ hκ hκ' (continuous_of_smoothGL hWs), ← t _ hWs]
  have e1 : ∀ z, capelli (MonoidHom.id _) u (fun z => v (g * jA A i z)) z = q * v (g * jA A i z) := fun z => by rw [← cap_loc (jA A i) u v g z, he]
  simp only [e1]
  rw [sub_mul]
  congr 1
  rw [← groupIntegral_const_mul_left]
  congr 1; funext x; ring

theorem bump_ne (V : GL (Fin n) 𝕜 → ℂ) (hV : Continuous V) (hV1 : V 1 ≠ 0) :
    ∃ κ : Mx n 𝕜 → ℂ, Cpt κ ∧ ContDiff ℝ (⊤ : ℕ∞) κ ∧ GeneralLinearIntegral μ (fun x => κ x.val * V x) ≠ 0 := by
  obtain ⟨β₀, h1, h2, h3, h4, h5, h6⟩ := bump μ V hV hV1
  obtain ⟨δ, hδ, hl⟩ := lower μ V hV β₀ h1.continuous h2 h3 h4 h6 (fun x hx => h5 (subset_tsupport _ hx)) hV1 0
  have hs : tsupport (fun x => (β₀ x : ℂ)) ⊆ tsupport β₀ := closure_mono fun x hx hb => hx (by simp [hb])
  refine ⟨fun x => (β₀ x : ℂ), ⟨continuous_ofReal.comp h1.continuous, h2.comp_left (g := fun r : ℝ => (r : ℂ)) rfl, hs.trans h5⟩,
    ofRealCLM.contDiff.comp h1, fun h0 => ?_⟩
  have := hl 0 (by simp)
  simp only [Real.rpow_zero, ofReal_one, mul_one] at this
  rw [h0, norm_zero] at this
  linarith
end

theorem rA_real_apply (x : CharacterEntry) : rA ℝ x = x.2 := by simp [rA, dd]

theorem main : St_lvl → ArchimedeanModels.KernelAnnihilationTransfer → ArchimedeanModels.CapelliOperatorTranspose → ArchimedeanModels.CapelliCommutesWithRightTranslation → GodementJacquet.CapelliCommutesRightTranslation → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerAtOneNonvanishing → RealInfinitesimalCharacterUnique := by
  intro hlvl htrf hW hK _ hmod hcs hnz F _ _ _ _ A μ f L τ l hμ hj hE hL hInf
  have hh : μ.IsAddHaarMeasure := hμ.1
  have hI : InfAt (jA A τ) f.φ l := by
    rw [hj f.n τ (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal _))]
    exact hInf.1 _
  obtain ⟨S, a, hp⟩ := eig_par hE
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs F f S a hp
  obtain ⟨L₁, _, κ₀, ⟨y₀, hy₀, hκ₀⟩, hm⟩ := hmod F ℝ μ _ A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : ℝ)) ≠ 0 := by simp
  choose Ff hF hF1 using fun j => hnz ℝ μ hμ f.n (((1 : ℤ) : ℝ)) (L₁ j) hc0
  obtain ⟨v, hv𝒰, _, hSmA, hco⟩ := hm Ff hF
  have hv0 : v ≠ 0 := by
    intro e
    have t := hco y₀ 1 hy₀
    rw [e] at t
    have z : RankinSelbergDefinitions.co (((1 : ℤ) : F)) 0 (⇑(0 : AdelicBoundedContinuous F f.n)) (y₀ * jE 1) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold RankinSelbergDefinitions.co; rw [fourier_coeff_zero_eq_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ₀ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [map_one]; exact hF1 w
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, v g₀ ≠ 0 := by
    by_contra hc; push Not at hc
    exact hv0 (BoundedContinuousFunction.ext hc)
  have hCl := (hCS.2 v hv𝒰).1.resolve_left hv0
  have hIv := ((hL.2 v hCl τ).2 hSmA).1
  obtain ⟨κ, hκ, hκd, hne0⟩ := bump_ne μ (fun x => v (g₀ * jA A τ x)) (continuous_of_smoothGL (sm_of_smoothAt_jA A τ hIv.2.1 g₀)) (by simpa using hg₀)
  obtain ⟨v₀, hv₀, hlv⟩ := hlvl F ℝ μ _ A f hh hE
  have key : l = (L τ : Multiset CharacterEntry).map (rA ℝ) := by
    refine prod_inj _ _ fun u => ?_
    obtain ⟨κ', hκ', _, t⟩ := hW ℝ μ f.n κ u hh hκ hκd
    have K0 := kill' μ A τ hK u hI.2.1 _ (hI.2.2 u) hκ hκ' t
    have K1 := hlv τ _ (admissibleKernel_of_compactSupport_matrix μ (cpt_lin hκ hκ' _)) K0
    have K2 := htrf F ℝ μ _ A f hh τ _ v₀ (admissibleKernel_of_compactSupport_matrix μ (cpt_lin hκ hκ' _)) hv₀ K1 v hCl g₀
    rw [convolution_sub_eq_eigenvalue_sub_mul μ A τ u hIv.2.1 _ (hIv.2.2 u) hκ hκ' t] at K2
    exact (sub_eq_zero.1 ((mul_eq_zero.1 K2).resolve_right hne0)).symm
  rw [key]
  exact Multiset.map_congr rfl fun x _ => rA_real_apply x

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterUniqueness
