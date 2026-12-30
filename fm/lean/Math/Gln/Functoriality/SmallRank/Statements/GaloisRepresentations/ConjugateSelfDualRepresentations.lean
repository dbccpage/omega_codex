import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain Filter Polynomial
noncomputable section
namespace ConjSelfDualGaloisRep
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable (K n) in
structure CuspRep where
  φ : RamanujanSelberg.G K n → ℂ
  cusp : RamanujanSelberg.IsCuspForm φ
  eigen : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v φ a

namespace CuspRep
variable (π : CuspRep K n)
def Vec (ψ : RamanujanSelberg.G K n → ℂ) : Prop := RamanujanSelberg.IsCuspForm ψ ∧ ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v π.φ a ∧ RamanujanSelberg.Sat v ψ a
def Sat (v : RamanujanSelberg.Pl K) (a : Multiset ℂ) : Prop := ∃ ψ, π.Vec ψ ∧ RamanujanSelberg.Sat v ψ a
def RegAlg : Prop := ∃ ψ, π.Vec ψ ∧ ∀ τ : K →+* ℂ, ∃ l : Multiset ℂ,
  RamanujanSelberg.HasInfinitesimalCharacter τ ψ l ∧ l.Nodup ∧ ∀ z ∈ l, ∃ m : ℤ, z = m + ((n : ℂ) - 1) / 2
def ConjSelfDual [IsCMField K] : Prop := ∀ᶠ v in cofinite, ∀ w : RamanujanSelberg.Pl K,
  w.asIdeal = v.asIdeal.map (IsCMField.ringOfIntegersComplexConj K) → ∀ a, π.Sat v a → π.Sat w (a.map (·⁻¹))
end CuspRep

variable {E : Type} [Field E]
def Semisimple {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) E) : Prop :=
  ∀ W : Submodule E (Fin n → E), (∀ σ, ∀ y ∈ W, (r σ).val.mulVec y ∈ W) →
    ∃ W' : Submodule E (Fin n → E), (∀ σ, ∀ y ∈ W', (r σ).val.mulVec y ∈ W') ∧ IsCompl W W'
def Unram (r : Gal(AlgebraicClosure K/K) →* GL (Fin n) E) (v : RamanujanSelberg.Pl K) : Prop :=
  ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime → P.LiesOver v.asIdeal →
    ∀ σ ∈ P.inertia Gal(AlgebraicClosure K/K), r σ = 1
def GeomCharpoly (r : Gal(AlgebraicClosure K/K) →* GL (Fin n) E) (v : RamanujanSelberg.Pl K) (f : E[X]) : Prop :=
  ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, (r (Φ.σ : Gal(AlgebraicClosure K/K))⁻¹).val.charpoly = f

def GalWeak : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (n : ℕ), 1 ≤ n →
  ∀ π : CuspRep K n, π.RegAlg → π.ConjSelfDual → ∀ (l : ℕ) [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ),
  ∃ r : Gal(AlgebraicClosure K/K) →* GL (Fin n) (PadicAlgCl l), Continuous r ∧ Semisimple r ∧
    ∀ v : RamanujanSelberg.Pl K, (l : 𝓞 K) ∉ v.asIdeal → ∀ a, π.Sat v a → Unram r v ∧
      GeomCharpoly r v (a.map fun z => X - C (ι.symm (z * (√(RamanujanSelberg.q v) : ℝ) ^ (n - 1)))).prod
end ConjSelfDualGaloisRep
