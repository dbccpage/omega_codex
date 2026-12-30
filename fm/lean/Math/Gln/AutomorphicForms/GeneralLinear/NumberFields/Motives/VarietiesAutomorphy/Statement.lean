import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.Statement
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Statement
import Gln.GaussianModel.FormsAsCovers.Statement

open NumberField Filter RamanujanSelberg MvPolynomial

noncomputable section
namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def solutions {ι A E : Type} [CommRing A] [Field E] (S : Set (MvPolynomial ι A)) (φ : A →+* E) : Set (Projectivization E (ι → E)) := {x | ∀ f ∈ S, eval₂ φ x.rep f = 0}

variable (K : Type) [Field K] [NumberField K]

def CountsAt {ι : Type} (d : ℕ) (S : Set (MvPolynomial ι (𝓞 K))) (v : Pl K) (α : ℕ → Multiset ℂ) : Prop := (∀ j, ∀ a ∈ α j, ‖a‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j) ∧
  ∀ (E : Type) [Field E] [Finite E] (φ : 𝓞 K →+* E) (m : ℕ), RingHom.ker φ = v.asIdeal → Nat.card E = Ideal.absNorm v.asIdeal ^ m →
    ((solutions S φ).ncard : ℂ) = ∑ j ∈ .range (2 * d + 1), (-1) ^ j * ((α j).map (· ^ m)).sum

def AllVarietiesAt (P : (Pl K → Multiset ℂ) → Prop) : Prop := ∀ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  GaussianCohomology.Weil.SmoothEquations (map (algebraMap (𝓞 K) K) '' S) c → (∃ α : Pl K → ℕ → Multiset ℂ, ∀ᶠ v in cofinite, CountsAt K d S v (α v)) ∧
    ∀ α : Pl K → ℕ → Multiset ℂ, (∀ᶠ v in cofinite, CountsAt K d S v (α v)) → ∀ j ≤ 2 * d, P fun v => (α v j).map (· / (√(Ideal.absNorm v.asIdeal : ℝ) ^ j : ℝ))

def VarietiesAreParameters : Prop := ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L ∧
  ∀ (K : Type) [Field K] [NumberField K], AllVarietiesAt K (LanglandsGroupTheory.Represents Θ)

def JoinVarietiesAt : Prop := AdelicTransferComparison.Transfers → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F → FormsAsCovers.Statement.Complete Q →
  ∀ (K : Type) [Field K] [NumberField K], AllVarietiesAt K IsAutomorphic

end GeneralLinearForms.Link
