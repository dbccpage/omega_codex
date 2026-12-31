import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

structure IsAutomorphicWithoutDivisionPlaces (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (π : Cusp K (Fin n)) : Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual π
  ra : π.IsRegularAlgebraic
  w0 : W0 π
  att : IsAttachedIntegerExponent π ι (hf n) r

def GaloisAutomorphicDescent : Prop := ∀ (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)),
  Odd n → 1 < n → Fd L → TR Lp → GalOver (kp L) Lp → RamSpl L Lp →
  IsRep (Gal L) r → Pol (kp L) L (eps l) (gen r) → Irr (Gal (Lp ⊔ L)) (gen r) → AutomorphyLifting.UnrAe L r →
  IsAutomorphicWithoutDivisionPlaces l n (Lp ⊔ L) ι r π' → ∃ π : Cusp L (Fin n), IsAutomorphicWithoutDivisionPlaces l n L ι r π

def DescTC : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K']
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (π' : Cusp K' (Fin n)),
  Odd n → 1 < n → Fd K → FieldTower₃ K K' → IsRep (Gal K) r → Pol (kp K) K (eps l) (gen r) → Irr (Gal K') (gen r) →
  AutomorphyLifting.UnrAe K r → IsAutomorphicWithoutDivisionPlaces l n K' ι r π' → ∃ π : Cusp K (Fin n), IsAutomorphicWithoutDivisionPlaces l n K ι r π ∧ IsWeakBaseChangeOf π π'

def BiquadraticCMDescent : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (B₀ : Finset (AutomorphicTensorProduct.Pl F)),
  Odd n → 1 < n → IsRep (Gal F) r → Pol (kp F) F (eps l) (gen r) →
  (∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicWithoutDivisionPlaces l n Q.k ι r π) →
  ∃ π : Cusp F (Fin n), W0 π ∧ IsAttachedIntegerExponent π ι (hf n) r
end DworkFamily.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

theorem descTC (det0 : AutomorphyLifting.TowerDescentOddRank) : DescTC := by
  intro l n _ K K' _ _ ι r π' ho h1 fd tw rep pol irr ae a
  have e2 : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨m, rfl⟩ := ho
    omega
  have pole : IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (kp K) K (eps l) (gen r) := by
    intro s hs sn g hg
    rw [e2]
    exact pol s hs sn g hg
  obtain ⟨π, c, ra, bc, att, w⟩ :=
    det0 l n ((n - 1) / 2) K K' ι π' r ho h1 fd tw a.conjSelfDual₂ a.ra rep ae pole irr a.att
  exact ⟨π, ⟨c, ra, ⟨c, w a.w0.2⟩, att⟩, bc⟩
end DworkFamily.F

end
end
