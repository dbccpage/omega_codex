import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
open NumberField IsDedekindDomain Polynomial Filter
noncomputable section
namespace UnitaryTraceFormula
def SelfDual {K : Type} [Field K] [NumberField K] (f : RamanujanSelberg.Form K) : Prop :=
  ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ a.map (·⁻¹) = a
def GaloisRepSelfDualTotallyReal : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (f : RamanujanSelberg.Form K) (l : ℕ) [Fact l.Prime]
  (ι : PadicAlgCl l ≃+* ℂ), RegAlg f → SelfDual f →
  ∃ r : Gal(AlgebraicClosure K/K) →* GL (Fin f.n) (PadicAlgCl l), Continuous r ∧ (rep r).IsSemisimpleRepresentation ∧
    ∀ (v : RamanujanSelberg.Pl K) (a : Multiset ℂ), (l : 𝓞 K) ∉ v.asIdeal → RamanujanSelberg.Sat v f.φ a → Unramified r v ∧
      ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, (r (Φ.σ : Gal(AlgebraicClosure K/K))⁻¹).val.charpoly.map (ι : PadicAlgCl l →+* ℂ) =
        (a.map fun α => X - C ((√(RamanujanSelberg.q v) : ℂ) ^ (f.n - 1) * α)).prod
end UnitaryTraceFormula
