import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.FiniteValues
set_option autoImplicit false
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.AnchorFiniteValues
open ArtinGalois.Fam ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.LargeCoefficientRing
open DworkFamily.St (Ql)

variable [CanP]

theorem tt_fin (fi : ArtinGalois.ReciprocityTheoremAssembly.FIn) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊 φ) : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := by
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  exact ((fi.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ 𝓕).2.2.2.2.2.1

theorem tt_noeth (fi : ArtinGalois.ReciprocityTheoremAssembly.FIn) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊 φ) : IsNoetherianRing 𝓕.TT := by
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  exact ((fi.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ 𝓕).2.1.1.1

theorem exists_isAnchorOn_values_mem (fi : ArtinGalois.ReciprocityTheoremAssembly.FIn) {B : Base} {Δ : FamilySystemData B} {D₀ : Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦)
    {i' i : 𝓦.I} (h : 𝓦.le i' i) (n : ℕ) (k₀ : 𝓦.Kf) (Q : Ideal (hW.𝓕 i' k₀).TT) :
    ∃ E : IntermediateField ℚ_[B.p] (Ql B.p), FiniteDimensional ℚ_[B.p] E ∧
      ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.Spl → IsComponentThrough hW h n Y k₀ Q →
        ∃ χ₀ x₀ φ₀, IsAnchorOn hW i' k₀ Q χ₀ x₀ φ₀ ∧ ∀ u, x₀ u ∈ E := by
  by_cases hex : ∃ Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n), Y.L = hW.L h ∧ Y.Spl ∧ IsComponentThrough hW h n Y k₀ Q
  · obtain ⟨Y, hYL, hYs, hQP, hCp, hle⟩ := hex
    have := hQP
    have hBC : ArtinGalois.Fam.IsFamilyBaseChangeMap (hW.𝓕 i' k₀) (hW.𝓕 i k₀) Y.L (bcT hW h k₀) := by rw [hYL]; exact hW.bc h k₀
    obtain ⟨⟨χ, x, φ, hanc, hap, hker⟩, -⟩ := fi.fixedComponentFirstClause B (hW.D i) (hW.D i') (hW.c k₀) (hW.A i) (hW.A i')
      (B.p ^ n) Y (hW.𝔊 i k₀) (hW.φ i) (hW.𝓕 i k₀) (hW.a i k₀) (hW.𝔊 i' k₀) (hW.φ i') (hW.𝓕 i' k₀) (bcT hW h k₀)
      (hW.seed i (hW.c k₀) (hW.big k₀)) (hW.seed i' (hW.c k₀) (hW.big k₀)) ⟨_, (hW.gr i').2.2⟩ hBC hYs Q hCp hle
    have hcl := hap.1
    have := ArtinGaloisProofs.ComplexRankBound.finiteDimensional_characterValueField (hW.c k₀) χ hcl.2.1
    have := tt_fin fi (hW.𝓕 i' k₀)
    obtain ⟨E, hE, hxE⟩ := fin_vals (R := WeightDiamondIwasawaAlgebra (hW.D i') (hW.c k₀)) x (ArtinGaloisProofs.ComplexRankBound.characterValueField₂ (hW.c k₀) χ)
      (fun r => evSr_mem χ hcl.2.1 hcl.2.2 r)
    exact ⟨E, hE, fun _ _ _ _ => ⟨χ, x, φ, ⟨hanc, hap, hker⟩, hxE⟩⟩
  · exact ⟨⊥, inferInstance, fun Y hYL hYs hQ => absurd ⟨Y, hYL, hYs, hQ⟩ hex⟩

end ArtinGaloisProofs.AnchorFiniteValues
