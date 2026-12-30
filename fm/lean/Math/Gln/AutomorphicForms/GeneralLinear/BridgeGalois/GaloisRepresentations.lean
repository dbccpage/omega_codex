import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.Statement
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.IsobaricSums
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.ExistenceStatement

open NumberField IsDedekindDomain Polynomial Matrix Filter

namespace GeneralLinearForms.InfinitesimalCharacterComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison ReciprocityAllWeights.RankinSelbergTransfers

def Concl {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (w : ℕ)
      (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin f.n) (PadicAlgCl ℓ)) (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
      Continuous ρ ∧
      (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
        ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
          (ρ g⁻¹).val.charpoly = (P 𝔭).map j) ∧
      (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
      (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) ∧
      ∀ 𝔭 ∉ S, RamanujanSelberg.Sat 𝔭 f.φ (((P 𝔭).map (σ.toRingHom.comp j)).roots.map fun α : ℂ => α / ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2) : ℝ))

def St_galTo : Prop := ∀ (E T C Ω : Type) [Field E] [NumberField E] [CommRing T] [CommRing C] [CommRing Ω] [TopologicalSpace T] [TopologicalSpace C]
  (ι : E → T) (ε : T) (Φ : T ≃+* RamanujanSelberg.Ad E) (Ψ : C ≃+* ℂ) (c : Cusps) (H : Frame ι ε Φ) (k : Iso Ψ) (f : Form C ι) (κ : E → Ω) (ℓ : ℕ) (A : C → Prop),
  IsClosure κ → IsAdic ℓ A → (∀ [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ), Concl (toForm c H k f) ℓ σ) → HasRep κ ε f ℓ A
def St_galFrom : Prop := ∀ (E : Type) [Field E] [NumberField E] (c : Cusps) (H : Frame (algebraMap E (RamanujanSelberg.Ad E)) (eps E) (.refl _)) (k : Iso (RingEquiv.refl ℂ))
  (f : Form ℂ (algebraMap E (RamanujanSelberg.Ad E))) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ),
  (∀ (Ω : Type) [CommRing Ω] (κ : E → Ω) (A : ℂ → Prop), IsClosure κ → IsAdic ℓ A → HasRep κ (eps E) f ℓ A) → Concl (toForm c H k f) ℓ σ

end GeneralLinearForms.InfinitesimalCharacterComparison
