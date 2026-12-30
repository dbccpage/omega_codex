import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace CMEllipticCurveModularity
variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

abbrev Pt : Type := (W.baseChange (AlgebraicClosure K)).toAffine.Point

def IsRational (f : Pt W →+ Pt W) : Prop :=
  ∃ (B : Set (AlgebraicClosure K × AlgebraicClosure K)) (p q r s : Polynomial (Polynomial (AlgebraicClosure K))), B.Finite ∧
    ∀ x y h, (x, y) ∉ B → q.evalEval x y ≠ 0 ∧ s.evalEval x y ≠ 0 ∧
      ∃ h', f (.some x y h) = .some (p.evalEval x y / q.evalEval x y) (r.evalEval x y / s.evalEval x y) h'

def HasCM : Prop := ∃ f : Pt W →+ Pt W, IsRational W f ∧ ∀ n : ℤ, f ≠ n • AddMonoidHom.id (Pt W)

def IsModular : Prop := ∃ S : RamanujanSelberg.RealIsobaricSum K, S.rank = 2 ∧ S.Unitary ∧
  (∀ τ : K →+* ℂ, S.HasIsobaricInfinitesimalCharacter τ ({1 / 2, -1 / 2} : Multiset ℂ)) ∧
  ∀ v : HeightOneSpectrum (𝓞 K), TotallyRealModularity.Good W v → ∃ α β : ℂ, S.HasIsobaricSatakeParameters v ({α, β} : Multiset ℂ) ∧ α * β = 1 ∧
    ((√(RamanujanSelberg.q v) : ℝ) : ℂ) * (α + β) = (TotallyRealModularity.a W v : ℂ)

def Main : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic],
  HasCM W → IsModular W ∧ TotallyRealModularity.HasseWeil W
end CMEllipticCurveModularity
