import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.MapToDeRham
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.AnnulusCohomology
open PadicHodge ArtinGalois.AinfAnnulus
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O] (f n : ℕ) (ιO : O →+* Qp p)

def proj (τ : ZMod f) : AnnulusBaseChange p O :=
  ∑ᶠ z ∈ {z : O × Fl p | z.2 ^ (p ^ f - 1) = 1 ∧ ((z.2.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = ((ιO z.1 : Qp p) : ℂ_[p])},
    ιQ p O ((z.1 ^ (p ^ f - 2)) ^ p ^ τ.val) * sA p O ((⇑(φA (p := p)))^[n] (tm z.2))

def Null (H : Subgroup (Γ p)) {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) O) (τ : ZMod f) (c : Γ p → Fin d → O) : Prop :=
  ∃ (m : ℕ) (w : Fin d → AnnulusBaseChange p O), ∀ g ∈ H, (p : AnnulusBaseChange p O) ^ m • (proj p O f n ιO τ • toTensorAnnulus p O (c g)) = tensorAnnulusAction p O ρ (cyclotomicTwistAtLevel p O n) g w - w

end ArtinSoluble.X.CohomologyInFamilies.AnnulusCohomology
