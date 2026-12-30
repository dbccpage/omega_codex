import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Steps

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)

def IsSoluble (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N), IsGalois ℚ N ∧ Group.IsSolvable Gal(N/ℚ)
def BothWays : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K],
  Group.IsSolvable Gal(K/k) → (GoodField k ↔ GoodField K)
def EndSoluble : Prop := Fields.EndGood ∧ BothWays ∧ ∀ (K : Type) [Field K] [NumberField K], IsSoluble K → GoodField K

abbrev Systems : Type 1 := ∀ (K : Type) [Field K] [NumberField K], Sys K → Prop
def reps {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) : Systems := fun _ _ _ => LanglandsGroupTheory.Represents Θ
def Stages (P : Systems → Prop) : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → P (reps Θ)
structure Tied (M : GoodFieldModel.Model) (R : Systems) : Prop where
  index : ∀ (K : Type) [Field K] [NumberField K], (M.H K).FiniteIndex
  rep : ∀ (K : Type) [Field K] [NumberField K] γ, R K γ ↔ ∃ φ, Local.TraceMatchesFrobenius (M.Fr K) φ γ
  sys : ∀ (K : Type) [Field K] [NumberField K] (φ : C(M.H K, ℂ)) d, IsChar d φ → ∃ γ, Local.TraceMatchesFrobenius (M.Fr K) φ γ
  frob : ∃ θ : Nat.Primes → M.Z, ∀ (K : Type) [Field K] [NumberField K] φ (γ : Sys K), Local.TraceMatchesFrobenius (M.Fr K) φ γ →
    ∀ᶠ p in cofinite, ∀ j : ℕ+, Automorphic.ind φ (θ p ^ (j : ℕ)) = sm γ p j
def St_tied : Prop := Descent.Core → ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (M : GoodFieldModel.Model),
  LanglandsGroupTheory.Equipped L ∧ GoodFieldModel.GoodFieldModelHypotheses M ∧ Tied M (reps Θ) ∧ (∃ ι, EpsilonFactors₂.RationalConductorFormula ι M.j) ∧ Nonempty (GoodFieldModel.RealPlace M)
def St_stages : Prop := ∀ (Z : GaussianFoundations.Flow) (H H' : Subgroup Z) (y : Z), IsOpen (H : Set Z) → IsOpen (H' : Set Z) → H'.FiniteIndex → (∀ u ∈ H', y⁻¹ * u * y ∈ H) →
  ∀ d (ψ : C(H', ℂ)), IsChar d ψ → ∃ (e : ℕ) (Ψ : C(H, ℂ)), IsChar e Ψ ∧ ∀ n (φ : C(H, ℂ)) (φ' : C(H', ℂ)), IsChar n φ →
    (∀ u ∈ H', extend φ' u = extend φ (y⁻¹ * u * y)) → Automorphic.ind ⇑(Ψ * φ) = Automorphic.ind ⇑(ψ * φ')
structure St_proj : Prop where
  proj : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (c : Sys K) (γ : Sys k),
    (Tm c → Tm (ind K c : Sys k)) ∧ (Tm γ → Tm (res K γ)) ∧ ∀ p (j : ℕ+), sm (tn (ind K c) γ) p j = sm (tn c (res K γ)) p j
  sep : ∀ (k : Type) [Field k] [NumberField k] (α β : Sys k), Tm α → Tm β →
    (∀ e, Chr e → ∀ᶠ p in cofinite, ∀ j : ℕ+, sm (tn α (ch e)) p j = sm (tn β (ch e)) p j) → α =ᶠ[cofinite] β
def Moves (R : Systems) : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
  (∀ c, R K c → R k (ind K c)) ∧ ∀ γ, R k γ → R K (res K γ)
structure Rules (R : Systems) : Prop where
  ring : ∀ (K : Type) [Field K] [NumberField K], LanglandsGroupStatements.Ring (R K) ∧ R K 0 ∧ ∀ α β, R K α → R K β → R K (α + β)
  low : ∀ (K : Type) [Field K] [NumberField K] S (a : Sys K), ∀ n ≤ 2, IsCuspidalSystemOfRank S n a → R K a
  good : ∀ (K : Type) [Field K] [NumberField K], GoodField K → ∀ α, R K α ↔ IsWeaklyAutomorphic α
  sliced : ∀ (K : Type) [Field K] [NumberField K], ∃ (Λ : Level K (R K)) (X : _), Sliced Λ X
def St_rules : Prop := Descent.Core → Stages Rules
def St_move : Prop := St_stages → St_proj → ∀ M R, GoodFieldModel.GoodFieldModelHypotheses M → Tied M R → Rules R → Moves R

def Factors (R : Systems) : Prop := ∀ (K : Type) [Field K] [NumberField K], (∀ S τ, IsUnimodularCuspidalOff S τ → R K τ → ∀ p (j : ℕ+), sm (lr (inductionToRat τ)) p j = sm (lr τ) p j) ∧
  ∀ b, R K b → ∀ᶠ p in cofinite, ∀ S τ, IsUnimodularCuspidalOff S τ → R K τ → ∀ j : ℕ+, sm (lr (inductionToRat (tn b τ))) p j = sm (tn b (lr τ)) p j
def St_factor : Prop := GoodFieldModel.St_lrInd → ∀ R, Rules R → Factors R

section
variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
def St_part : Prop := ∀ (c γ δ : Sys k) (l : ℕ), IsWeaklyAutomorphic c → HasMeanInnerProduct (tr c) (tr c) 1 → IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → Close (tr (γ + δ)) (tr (l • c)) →
  ∃ m ≤ l, γ =ᶠ[cofinite] m • c ∧ δ =ᶠ[cofinite] (l - m) • c
def Cases (R : Systems) : Prop := ∀ a : Sys k, IsWeaklyAutomorphic a ∨ R k a → HasMeanInnerProduct (tr a) (tr a) 1 → letI α : Sys k := ind K (res K a)
  Close (tr (res K α)) (tr (finrank k K • res K a)) ∧
    (HasMeanInnerProduct (tr (res K a)) (tr (res K a)) 1 ∧ HasMeanInnerProduct (tr α) (tr a) 1 ∨ HasMeanInnerProduct (tr (res K a)) (tr (res K a)) (finrank k K) ∧ Close (tr α) (tr (finrank k K • a)))
def Matched (R : Systems) : Prop := ∀ S n (a : Sys k), IsCuspidalSystemOfRank S n a → R k a
end
def AtPrime (P : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], (finrank k K).Prime → P k K
def St_cases : Prop := AtPrime Cyclic.St_eta → ∀ R, Rules R → AtPrime fun k K _ _ _ _ _ => Cases k K R
def Down : Prop := AtPrime fun k K _ _ _ _ _ => GoodField K → GoodField k
def St_end : Prop := Cyclic.St_cyclic → Down → Fields.EndGood → EndSoluble

end GeneralLinearForms.Soluble
