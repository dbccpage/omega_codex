import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryPositions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open L.Loc Filter
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝔈 : Curve p} {F : Loc.Model 𝔈 K}
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {E : Edge p 𝒢} {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p}

def Scales (Fr : Blk.Frame K) (z : P.Roots p) (κ : Emb p K → ℂ_[p]ˣ) : Prop :=
  ∀ s : PadicAbsoluteGaloisGroup₂ p, ∃ (g : K.fixingSubgroup) (c : ℤˣ), ∀ (μ : K.fixingSubgroup →ₜ* (PadicAlgCl p)ˣ) (χ : PadicAbsoluteGaloisGroup₂ p → PadicAlgCl p) (δ : Kˣ →ₜ* ℂ_[p]ˣ) k h,
    (∀ g : K.fixingSubgroup, χ g = μ g) → (∀ w, ((μ (Blk.weilToGalois w) : PadicAlgCl p) : ℂ_[p]) = δ (Blk.recip w)) → C.Rec.IsExp K z χ s k h →
    Blk.ofGal (Blk.ofChar δ) (fun g _ => h g.1) =
      ((c : ℤ) * (χ g : ℂ_[p]) * (κ (s.toAlgHom.comp K.val) : ℂ_[p]) ^ k) • Fr.exp δ (s.toAlgHom.comp K.val)

open Classical in
def Ratio {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    {Fr : Blk.Frame K} (D : Blk.Bd Fr) (t : Bool) (δ : Kˣ →ₜ* Rˣ) (x : R) : Prop :=
  ∃ M : Matrix (cmType K t) (cmType K t) R, M.det = x ∧ ∀ σ, Fr.exp δ σ.1 = ∑ τ, M σ τ • D.h δ τ.1

open Classical in
structure IsPair {Fr : Blk.Frame K} (D : Blk.Bd Fr) (κ : Emb p K → ℂ_[p]ˣ) (V : Vec.Vectors F .one) (S : Vec.Site K E)
    (b : Bool → E.𝔸 (C.Rec.CompletedUnramifiedIntegers p K)) : Prop where
  isOver : ∀ t, Bdry.IsOver (b t)
  unit : ∃ e : Iwasawa (C.Rec.CompletedUnramifiedIntegers p K) 𝒢, IsUnit e ∧ b true * b false = algebraMap _ _ e
  value : ∀ t, ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn t .one y.1.χ → ∃ x, Ratio D t y.1.χ x ∧
    V.u t 1 y.1.n y.1.χ * y.1.χ Blk.primeUnit₂ ^ (y.1.n / 2) = E.val (C.Rec.CompletedUnramifiedIntegers p K).subtype (b t) y.2 *
      (∏ σ : cmType K t, (integerWeights y.1.χ σ.1 - 1).toNat.factorial * (κ σ.1 : ℂ_[p]) ^ integerWeights y.1.χ σ.1) * x

end ArtinSoluble.L.CharacterCase
