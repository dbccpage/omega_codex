import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.Statements
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.AugmentationLimit
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)
open ArtinGalois.Fam

def RadSeq : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (O : Type) [CommRing O] (m : Ideal O), m.IsMaximal → (p : O) ∈ m →
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (i0 : Fin d) (m0 : ℕ) (u : ℕ → ι → O)
    (w : ℕ → ι → Multiplicative (Fin d → ℤ_[p])) (τ : ArtinSoluble.Iwasawa O (Multiplicative (Fin d → ℤ_[p]))),
    (∀ n i, u n i - 1 ∈ m) →
    (∀ᶠ n in NatHyperfilter₂, Function.Injective fun i => PadicInt.toZModPow m0 (Multiplicative.toAdd (w n i) i0)) →
    IsIwasawaUltralimit p (fun n => ∑ i, algebraMap O _ (u n i) * ArtinSoluble.Iwasawa.of O (w n i)) τ →
    τ ∉ (Ideal.span {(p : ArtinSoluble.Iwasawa O (Multiplicative (Fin d → ℤ_[p])))}).radical

def DedekindIndependencePowers : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (N : Fld), FiniteDimensional ℚ N → D.K ≤ N →
  ∀ e : ℕ, 0 < e → ∀ cf : Fin B.p → Ql B.p, cf ≠ 0 →
    ∃ h ∈ Gal N ⊓ Gal A.TildeCompositumField, ∑ x, cf x * (A.ψ ((A.t x)⁻¹ * h ^ e * A.t x)).val 0 0 ≠ 0

def N_join : Prop := RadSeq → DedekindIndependencePowers → ArtinGalois.Fam.F10_gal.Core
end ArtinGalois.Fam.AugmentationLimit
