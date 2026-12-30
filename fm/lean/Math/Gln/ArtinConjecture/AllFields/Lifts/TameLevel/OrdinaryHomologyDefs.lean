import Gln.ArtinConjecture.AllFields.Assembly.OrdinaryHomologyTameLevel
import Gln.ArtinConjecture.AllFields.Assembly.ConstantLimitField
noncomputable section
open CategoryTheory NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL)
namespace ArtinAllFields.Top
section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {Λ Ω : Type} [CommRing Λ] [CommRing Ω] (c : Chr K N Λ) (M : Type) [AddCommGroup M] [Module Λ M]

def heckeUniformizer (v : Pl K) : (Fv K v)ˣ := Classical.epsilon Loc.IsUniformizer

variable {M} in
def torusT (v : Pl K) (i : Fin N) (f : GLa K N → M) (g : GLa K N) : M := f (g * localToAdelicGL v (Loc.diag (Pi.mulSingle i (heckeUniformizer v)))⁻¹)

namespace Chr
def opT (T : MvPolynomial (Pl K × Fin N) Λ) : End (c.rep M) :=
  if h : ∃ a : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] End (c.rep M), ∀ v i (f : c.ind M),
    (show c.ind M from (a (.X (v, i))).hom f).1 = if v ∈ c.S then torusT v i f.1 else hecke v i f.1 then h.choose T else 1

def KillsT (T : MvPolynomial (Pl K × Fin N) Λ) (k : ℕ) : Prop := (groupHomology.functor Λ (GLq K N) k).map (c.opT M T) = 0

structure AbsentT (p : ℕ) (e : Λ →+* Ω) (θ : Pl K × Fin N → Ω) (k : ℕ) : Prop where
  finite : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Finite (groupHomology (c.rep M) k)
  kills : ∃ T : MvPolynomial (Pl K × Fin N) Λ, (∀ x ∈ T.vars, (p : 𝓞 K) ∉ x.1.asIdeal) ∧ T.eval₂ e θ ≠ 0 ∧
    ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], c.KillsT M T k
end Chr
end

open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {n : ℕ} {O Ω : Type} [CommRing O] [Algebra ℤ_[p] O] [Field Ω]

def EntersAt (r : MatRep F.G (Fin (n + 1)) O) (u : Place p → (Mat n O)ˣ) (S : F'.Lev) (e : O →+* Ω) (x : F'.Prime → Fin (n + 1) → Ω) : Prop :=
  ∀ {K : IntermediateField ℚ Qb} [NumberField K] {c : Chr K (n + 1) O} {θ}, F'.K = LimitField.ofField p K → (∀ P, Place.ofQ p P ∈ S ↔ C.Zeta.pl K P ∈ c.S) →
    BelongsS r u c θ → ∃ k, F'.d * (n + 2).choose 2 ≤ k + 1 ∧
      ¬ c.AbsentT p e (fun a => if a.1 ∈ c.S then x (Const.prime F' a.1) a.2 / (Ideal.absNorm a.1.asIdeal : Ω) ^ a.2.rev.1 else e (θ a)) k

end ArtinAllFields.Top
