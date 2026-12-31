import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Main
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.AlgebraicModularForms
open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
section
variable {m : ℕ} (W : World m) (X : Ext W)
structure LiftingAssumptionsReduced (J : ℕ) : Prop where
  pd : PD W
  w2 : ∃ spread n0, AlgebraicModularFormInputs W X spread n0
  triv : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∉ P → W.simB l k P ρ (fun _ => 1) → Unram k P (gen ρ)
  lemma71 : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k → P.IsMaximal →
    IsRep (loc k P) ρ → W.sp l k P ρ →
    ∃ χ, Flag (loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
  steinbergDeformation : SteinbergDeformationData W
  geom72 : TensorProductLifting.LiftingRingGeometryAwayFromEll W
  seed : ∀ (F E₀ N : Fld), TR F → ImaginaryQuadratic E₀ → FiniteDimensional ℚ N → F ⊔ E₀ ≤ N →
    ∃ (M : Fld) (π₀ : W.Cusp), FiniteDimensional ℚ M ∧ GalOver (F ⊔ E₀) M ∧ LinearlyDisjointFromGalois (F ⊔ E₀) N M ∧
      W.RC F E₀ π₀ ∧ W.w0 π₀ ∧ ∀ (l : ℕ) [Fact l.Prime] ι,
      (∀ N' : Fld, FiniteDimensional ℚ N' → F ⊔ E₀ ≤ N' → LinearlyDisjointFromGalois (F ⊔ E₀) N' M →
        Irr (Gal N') (gen (W.r π₀ l ι))) ∧
      ∀ F' : Fld, TR F' → F ≤ F' → LinearlyDisjointFromGalois (F ⊔ E₀) (F' ⊔ E₀) M → W.Auto F' E₀ l ι (W.r π₀ l ι)
  ind : IndLift m
  p92 : ResidualImageStructure W J
  p63 : UnitaryHeckeAlgebraExistsOverRank W

end
structure RemainingModelAssumptions (X : Model) : Prop where
  l11 : GaloisComparison.TransferAutomorphicProperties X.W
  nine : ∀ m h h2, LiftingAssumptionsReduced (X.W9 m h h2) (X.X m h h2) (X.J m)
end TensorProductLifting
