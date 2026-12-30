import Gln.ArtinConjecture.GaloisFields.Families.FamilyComparison.EqualRangeIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.FamilyComparison.GeneratedSubring
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F12_three
open ArtinGalois.Fam ArtinGalois.Fam.F12_three

theorem isomorphism_of_points_eq [CanP] (hUp : Up) (hF : FamilyThroughAnchorTheorems) {B : Base} {D : Datum B} {c c' : Coef B} {H : Type} {C : Cx D c H}
    {ls : bS D c →+* WeightDiamondIwasawaAlgebra D c} {hls : ∀ s x, IsLimS D c s x ↔ ls s = x}
    {𝔊' : Loci D c'} {φ0' : RamanujanSelberg.G D.K D.N → ℂ} (𝓕0 : FamilyThroughAnchor 𝔊' φ0')
    {𝔊2 : Loci D c'} {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓖 : FamilyThroughAnchor 𝔊2 φ)
    {S : Finset (RamanujanSelberg.Pl D.F)} {h : D.S0 ⊆ S} {hq : ∀ i n, D.q i n ∉ S} {nn : Ideal (𝓞 D.F)} {hnn : nn ≠ ⊥}
    {𝔊1 : Loci (D.lev S h hq nn hnn) c'} (𝓕1 : FamilyThroughAnchor 𝔊1 φ) (e1 : 𝓕1.TT ≃+* 𝓖.TT)
    (he1H : ∀ w : ℕ → RamanujanSelberg.Pl D.K, (∀ᶠ n in NatHyperfilter₂, ¬ D.LiesAbovePlaceSet₂ S (w n)) → (𝓕1.FamilyHeckePolynomial w).map e1.toRingHom = 𝓖.FamilyHeckePolynomial w)
    {𝕂 : Type} [Field 𝕂] (ι0 : 𝓕0.TT →+* 𝕂) (ι : 𝓕1.TT →+* 𝕂) (hι0 : Function.Injective ι0)
    (hι : Function.Injective ι) (κ0 : XX C ls hls →+* 𝓕0.TT) (κ1 : XX C ls hls →+* 𝓖.TT)
    (hκ0H : ∀ w, (LimitHeckePolynomial₂ D c w).map (κ0.comp (mkX C ls hls)) = 𝓕0.FamilyHeckePolynomial w)
    (hκ1H : ∀ w, (LimitHeckePolynomial₂ D c w).map (κ1.comp (mkX C ls hls)) = 𝓖.FamilyHeckePolynomial w)
    (hκ0g : ∀ a : 𝓕0.TT, ∃ u ∈ SubringGeneratedByImages (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT) κ0, ∃ v ∈ SubringGeneratedByImages (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT) κ0,
      v ≠ 0 ∧ v * a = u)
    (hκ1g : ∀ a : 𝓖.TT, ∃ u ∈ SubringGeneratedByImages (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT) κ1, ∃ v ∈ SubringGeneratedByImages (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT) κ1,
      v ≠ 0 ∧ v * a = u)
    (hfg : (ι.comp e1.symm.toRingHom).comp κ1 = ι0.comp κ0)
    (hι1c : (ι.comp e1.symm.toRingHom).comp (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT) = ι0.comp (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT)) :
    ∃ e : 𝓕1.TT ≃+* 𝓕0.TT, ι0.comp e.toRingHom = ι ∧
      ∀ w, Off (D.lev S h hq nn hnn) w → (𝓕1.FamilyHeckePolynomial w).map e.toRingHom = 𝓕0.FamilyHeckePolynomial w := by
  obtain ⟨H2, C2, h2, hC2, -⟩ := hUp.spec B D c' 𝔊2 𝓖.ok.1 𝓖.can
  subst h2
  obtain ⟨H0, C0, h0, hC0, -⟩ := hUp.spec B D c' 𝔊' 𝓕0.ok.1 𝓕0.can
  subst h0
  have hA := (hF B D c' H2 C2 𝓖.can hC2).2 φ 𝓖
  have hA0 := (hF B D c' H0 C0 𝓕0.can hC0).2 φ0' 𝓕0
  have : Module.Finite (WeightDiamondIwasawaAlgebra D c') 𝓖.TT := hA.2.2.2.2.2.1
  have : IsIntegrallyClosed 𝓖.TT := hA.2.2.2.2.2.2.1
  have : Module.Finite (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT := hA0.2.2.2.2.2.1
  have : IsIntegrallyClosed 𝓕0.TT := hA0.2.2.2.2.2.2.1
  have : Algebra.IsIntegral (WeightDiamondIwasawaAlgebra D c') 𝓖.TT := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsIntegral (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT := Algebra.IsIntegral.of_finite _ _
  have hι1 : Function.Injective (ι.comp e1.symm.toRingHom) := hι.comp e1.symm.injective
  have hrange : (ι.comp e1.symm.toRingHom).range = ι0.range := by
    ext z
    rw [range_char (S := WeightDiamondIwasawaAlgebra D c') _ hι1 _ hκ1g z, range_char (S := WeightDiamondIwasawaAlgebra D c') _ hι0 _ hκ0g z, map_generatedSubring, map_generatedSubring,
      hι1c, hfg]
  obtain ⟨e, he⟩ := iso_of_range _ _ hι1 hι0 hrange
  refine ⟨e1.trans e, ?_, ?_⟩
  · ext a
    have := RingHom.congr_fun he (e1 a)
    exact this.trans (by simp)
  · intro w hw
    have hw' : ∀ᶠ n in NatHyperfilter₂, ¬ D.LiesAbovePlaceSet₂ S (w n) := hw.mono fun n hn hin => hn (by
      obtain ⟨v, hv, hov⟩ := hin
      exact ⟨v, Set.mem_union_left _ hv, hov⟩)
    have hmm : (e1.trans e).toRingHom = e.toRingHom.comp e1.toRingHom := rfl
    rw [hmm, ← Polynomial.map_map, he1H w hw']
    ext k
    apply hι0
    rw [Polynomial.coeff_map, ← hκ0H w, ← hκ1H w, Polynomial.coeff_map, Polynomial.coeff_map]
    exact (RingHom.congr_fun he _).trans (RingHom.congr_fun hfg _)

end ArtinGaloisProofs.F12_three
