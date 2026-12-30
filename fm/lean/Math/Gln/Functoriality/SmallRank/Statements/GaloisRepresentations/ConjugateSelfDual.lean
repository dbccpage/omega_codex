import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain Polynomial Filter
noncomputable section
namespace UnitaryTraceFormula
variable {K : Type} [Field K] [NumberField K]

def RegAlg (f : RamanujanSelberg.Form K) : Prop := ∀ τ : K →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l ∧ l.Nodup ∧
  ∀ z ∈ l, ∃ m : ℤ, z = m + ((f.n : ℂ) - 1) / 2

def IsConjugatePlace [IsCMField K] (v v' : RamanujanSelberg.Pl K) : Prop :=
  ∀ x y : 𝓞 K, (y : K) = IsCMField.complexConj K x → (x ∈ v.asIdeal ↔ y ∈ v'.asIdeal)

def ConjSelfDual [IsCMField K] (f : RamanujanSelberg.Form K) : Prop :=
  ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ ∀ v', IsConjugatePlace v v' → RamanujanSelberg.Sat v' f.φ (a.map (·⁻¹))

def rep {Γ L : Type} [Group Γ] [Field L] {n : ℕ} (r : Γ →* GL (Fin n) L) : Representation L Γ (Fin n → L) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) L ≃ₐ[L] _).toMonoidHom.comp ((Units.coeHom _).comp r)

def Unramified {L : Type} [Field L] {n : ℕ} (r : Gal(AlgebraicClosure K/K) →* GL (Fin n) L) (v : RamanujanSelberg.Pl K) : Prop :=
  ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime → P.LiesOver v.asIdeal →
    ∀ σ : Gal(AlgebraicClosure K/K), (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) → r σ = 1

def GalWeak : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (f : RamanujanSelberg.Form K) (l : ℕ) [Fact l.Prime]
  (ι : PadicAlgCl l ≃+* ℂ), RegAlg f → ConjSelfDual f →
  ∃ r : Gal(AlgebraicClosure K/K) →* GL (Fin f.n) (PadicAlgCl l), Continuous r ∧ (rep r).IsSemisimpleRepresentation ∧
    ∀ (v : RamanujanSelberg.Pl K) (a : Multiset ℂ), (l : 𝓞 K) ∉ v.asIdeal → RamanujanSelberg.Sat v f.φ a → Unramified r v ∧
      ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, (r (Φ.σ : Gal(AlgebraicClosure K/K))⁻¹).val.charpoly.map (ι : PadicAlgCl l →+* ℂ) =
        (a.map fun α => X - C ((√(RamanujanSelberg.q v) : ℂ) ^ (f.n - 1) * α)).prod
end UnitaryTraceFormula
