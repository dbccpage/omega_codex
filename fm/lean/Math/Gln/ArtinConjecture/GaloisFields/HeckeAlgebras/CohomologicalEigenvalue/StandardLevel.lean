import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CohomologicalEigenvalue.GammaFactorAtZero
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical Real
noncomputable section
namespace ArtinGaloisProofs.StandardLevelGamma
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.HeckeEigenStandardLevel ArtinSoluble ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)

theorem stdJ_aux : ArtinGalois.HeckeEigenStandardLevel.StandardLevelEigenvalueReduction := by
  unfold ArtinGalois.HeckeEigenStandardLevel.StandardLevelEigenvalueReduction ArtinGalois.HeckeEigenStandardLevel.HasEigenStd
  intro hV hS hDR hPD hSEx hS0 hS1 hP4 hKZ K _ _ N 𝔣 hN hF hL
  intro E _ _ e Φ hΦ
  by_cases hex : ∃ (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)), (∀ σ i, 1 ≤ 𝒱.wt i + k σ ↔ σ ∈ Φ) ∧
      IsNeat U ∧ ∀ u ∈ U, ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N
  swap
  · exact ⟨1, fun 𝒱 k hk U hU hstd => absurd ⟨𝒱, k, U, hk, hU, hstd⟩ hex⟩
  obtain ⟨𝒱₀, k₀, U₀, hk₀, hU₀, hstd₀⟩ := hex
  obtain ⟨X₀, eq₀, hM₀, hc₀⟩ := hSEx K N hN E e Φ hΦ 𝒱₀ k₀ hk₀ U₀ hU₀ hstd₀
  have hcard : Fintype.card X₀.ι = X₀.q + X₀.q' + 1 := by omega
  let o₀ : Fin (Fintype.card X₀.ι) ≃ X₀.ι := (Fintype.equivFin X₀.ι).symm
  let b₀ : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit := Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, hcard]; omega)
  let p₀ : X₀.ι ≃ Fin (X₀.q + X₀.q' + 1) := Fintype.equivOfCardEq (by simp [hcard])
  obtain ⟨εV, hεV⟩ := hV K N X₀ o₀ b₀ p₀ E e Φ
  obtain ⟨ε₀, hε₀⟩ := hL X₀ o₀
  obtain ⟨εP, hεP⟩ := hP4 K N X₀.Φ X₀.q X₀.q' X₀.b₀ X₀.b₂
  refine ⟨εV * ε₀ * εP, ?_⟩
  intro 𝒱 k hk U hU hstd φ hφlc hφcs hφU hφdet c β hc hβ hcc hcrel hcth hβ0 f η hwts hcl ξ hξ
  obtain ⟨X₁, eq, hM₁, hc₁⟩ := hSEx K N hN E e Φ hΦ 𝒱 k hk U hU hstd
  have hΦeq : X₁.Φ = X₀.Φ := by
    ext σ; obtain ⟨τ, rfl⟩ := e.surjective σ; rw [hM₁.2.1 τ, hM₀.2.1 τ]
  obtain ⟨hUU, -, hkk, -, hρ⟩ := hM₁
  subst hUU
  let X : Setup K N := rebase X₁ X₀ hΦeq
  have hMX : Match X e Φ 𝒱 k X.U eq := ⟨rfl, hM₀.2.1, hkk, hM₀.2.2.2.1, hρ⟩
  have hstdX : X.Std := hstd
  have hfix : Fix X X₀ := ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩
  have hcX : X.q + X.q' + 1 = Fintype.card X.ι := hcard.symm
  obtain ⟨c₀, ch, L, hc0, hc0', hIF, hsm, hLab, h𝔣⟩ := hε₀ X o₀ rfl HEq.rfl hstdX
  obtain ⟨⟨D, hD⟩, -⟩ := hS0 K N X
  obtain ⟨ϑ, hϑ, hexa⟩ := hDR K N X E e Φ 𝒱 k eq hMX hstdX f η hwts hcl
  obtain ⟨η', z', hη', hPD', hrep⟩ := hPD K N X E e Φ 𝒱 k eq L hMX hstdX hLab D hD ξ hξ
  have hφT : X.IsTest φ := ⟨hφlc, hφcs, hφU⟩
  obtain ⟨hdiff, r, hr⟩ := hεP X rfl rfl rfl HEq.rfl HEq.rfl D η' ϑ φ hD hη' hϑ hφT
  have hdeg : ∀ s : List (GL (Fin N) K), s.length ≠ X.q + 1 → η s = 0 := fun s hs =>
    hcl.deg s (by rw [show low K N = X.q from hM₀.2.2.2.1.symm]; exact hs)
  have hval := hεV X o₀ hfix HEq.rfl hstdX 𝒱 k eq hMX hcX 𝔣 hF c₀ ch L ε₀ hc0 hc0' hIF hsm hLab h𝔣 φ hφT hφdet
    c β hc hβ hcc hcrel hcth hβ0 η ϑ hϑ hdeg hexa ξ hξ D η' z' hD hη' hPD' hrep
  have hser := hS K N X E e Φ 𝒱 k eq hMX hstdX L hLab φ hφT η ϑ hϑ hexa ξ hξ D η' z' hD hη' hPD' hrep
  have hPP : ((εP : ℤ) : ℂ) * ((εP : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  refine ⟨fun s => ((εP : ℤ) : ℂ) * X.ZetaIntegral D φ η' ϑ s * ginv X s, max r 0, ?_, ?_, ?_⟩
  · exact ((hdiff.const_mul _).mul (differentiable_gammaFactorInv X))
  · intro s hs
    obtain ⟨z, hz, hIz⟩ := hr s (lt_of_le_of_lt (le_max_left _ _) hs)
    have hg : X.gam s ≠ 0 := gam_ne_zero X s (lt_of_le_of_lt (le_max_right _ _) hs)
    have hF : ((εP : ℤ) : ℂ) * X.ZetaIntegral D φ η' ϑ s * ginv X s = z := by
      rw [hIz, gammaFactorInv_eq, show ((εP : ℤ) : ℂ) * (((εP : ℤ) : ℂ) * X.gam s * z) * (X.gam s)⁻¹ = (((εP : ℤ) : ℂ) * ((εP : ℤ) : ℂ)) * z * (X.gam s * (X.gam s)⁻¹) by ring, hPP, mul_inv_cancel₀ hg]; ring
    beta_reduce; rw [hF]
    show HasSum (β := DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) _ z
    refine (iff_of_eq (congrArg (HasSum · z) (funext fun d => ?_))).2 hz
    rw [mul_assoc]; exact congrArg₂ (· * ·) rfl (hser d)
  · have hg0 := gam_zero X e Φ hΦ 𝒱 k hk hM₀.2.1 hkk
    have hgne : X.gam 0 ≠ 0 := by
      rw [hg0]; refine mul_ne_zero (pow_ne_zero _ ?_) ?_
      · have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        simp [this, Complex.I_ne_zero]
      · rw [Nat.cast_ne_zero, Finset.prod_ne_zero_iff]; intro σ _
        unfold ArtinSoluble.L.Loc.Weight.fact; rw [Finset.prod_ne_zero_iff]; intro i _; exact Nat.factorial_ne_zero _
    show ξ (cap (𝔣 X.U) c η) = _
    rw [hval]; beta_reduce; rw [gammaFactorInv_eq, mul_assoc (((εV * ε₀ * εP : ℤˣ) : ℤ) : ℂ), ← hg0]
    simp only [Units.val_mul, Int.cast_mul]
    rw [show ((εV : ℤ) : ℂ) * ((ε₀ : ℤ) : ℂ) * ((εP : ℤ) : ℂ) * X.gam 0 * (((εP : ℤ) : ℂ) * X.ZetaIntegral D φ η' ϑ 0 * (X.gam 0)⁻¹) =
      ((εV : ℤ) : ℂ) * ((ε₀ : ℤ) : ℂ) * X.ZetaIntegral D φ η' ϑ 0 * (((εP : ℤ) : ℂ) * ((εP : ℤ) : ℂ)) * (X.gam 0 * (X.gam 0)⁻¹) by ring,
      hPP, mul_inv_cancel₀ hgne]
    ring

end ArtinGaloisProofs.StandardLevelGamma

theorem ArtinGalois.HeckeEigenStandardLevel.stdJ_holds : ArtinGalois.HeckeEigenStandardLevel.StandardLevelEigenvalueReduction := ArtinGaloisProofs.StandardLevelGamma.stdJ_aux
