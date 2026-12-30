import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.Statements
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.WeightAlgebraDensity
open ArtinGalois.Fam

theorem facts [CanP] (hUp : Up) (hF : FamilyThroughAnchorTheorems) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    ∃ J : Ideal 𝓕.A, (∀ (L : Type) [Field L] (y : 𝓕.A →+* L), 𝔊.good L (y.comp 𝓕.π) ↔ ∃ a ∈ J, y a ≠ 0) ∧
      ∀ (χ : Arith D) (x : 𝓕.A →+* Ql B.p), 𝔊.good (Ql B.p) (x.comp 𝓕.π) → IsOfFinOrder χ.μ →
        EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)) →
        ∃ Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ, LimOf χ (x.comp 𝓕.π) Fs ∧ ∀ᶠ n in NatHyperfilter₂, IsInv (Fs n) := by
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, -, hJ, -⟩, -, happ, -⟩ := hP
  refine ⟨J, hJ, fun χ x h1 h2 h3 => ?_⟩
  obtain ⟨Fs, hlim, hinv⟩ := (happ χ x ⟨h1, h2, h3⟩).1
  exact ⟨Fs, hlim, hinv.mono fun _ hn => hn.2⟩

end ArtinGaloisProofs.WeightAlgebraDensity
