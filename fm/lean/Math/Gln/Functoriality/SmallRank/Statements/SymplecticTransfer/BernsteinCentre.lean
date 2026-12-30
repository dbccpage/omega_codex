import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.Statement
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
def BernsteinCentreOfBlock (n : ℕ) (v : Pl F) : Prop := ∀ 𝔤 : Fam n v, 𝔤.IsSupercuspidalFamily₂ →
  ∃ (N : ℕ) (π : Fin (N + 1) → Equiv.Perm (Fin 𝔤.β.r)) (c : Fin (N + 1) → 𝔤.Z)
    (J : Subgroup (GL (Fin n) (Fv F v))), IsOpen (J : Set (GL (Fin n) (Fv F v))) ∧ J ≤ IntegralGLSubgroup v _ ∧
    (∀ j j', ∃ j'', ∀ (z : 𝔤.Z) i, LocalFactorsTheory.powerPoint (qv v) (fun i => z (π j (π j' i)) + c j (π j' i) + c j' i) i =
      LocalFactorsTheory.powerPoint (qv v) (fun i => z (π j'' i) + c j'' i) i) ∧ (∃ j, π j = 1 ∧ c j = 0) ∧
    (∀ z 𝒱, IrrAdmFn 𝒱 → 𝔤.SubQ z 𝒱 → ∃ f ∈ 𝒱, eJ J f ≠ 0) ∧
    ∀ a : 𝔤.Z → ℂ, LocalFactorsTheory.Laurent (qv v) a → (∀ j z, a (fun i => z (π j i) + c j i) = a z) →
      ∃ h : FnL n v, IsLocallyConstant h ∧ HasCompactSupport h ∧
        ∀ 𝒱, IrrAdmFn 𝒱 → (∀ z, 𝔤.SubQ z 𝒱 → ∀ f ∈ 𝒱, rightConvolution₂ h f = a z • eJ J f) ∧
          ((∀ z, ¬ 𝔤.SubQ z 𝒱) → ∀ f ∈ 𝒱, rightConvolution₂ h f = 0)
def BernUni : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F),
  InSep n v → (∀ 𝔤 : Fam n v, InAdm 𝔤) → CasselmanCriterionGL v → BernsteinCentreOfBlock n v → InBern n v
end WhittakerFunctionals
