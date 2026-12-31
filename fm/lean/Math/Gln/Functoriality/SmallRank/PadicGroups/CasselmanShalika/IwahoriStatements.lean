import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.IwahoriSubgroup
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.WeylCharacterFormula
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.CharacterStatements
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals
def eI {m : ℕ} (i : Fin m) : Fin m → ℤ := Pi.single i 1
def StAlgC : Prop := ∀ (m : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  (act : LA (m + 1) →ₐ[ℂ] Module.End ℂ M) (Λ : M →ₗ[ℂ] ℂ) (S : Fin (m + 1) → Submodule ℂ M),
  (∀ i : Fin m, (∀ z : Fin (m + 1) → ℤ, z i.castSucc = z i.succ → ∀ y ∈ S i.castSucc, act (xx z) y ∈ S i.castSucc) ∧
    ∀ y ∈ S i.castSucc, act (xx (eI i.castSucc)) y + act (xx (eI i.succ)) y ∈ S i.castSucc ∧
      Λ (act (xx (eI i.succ)) y) = 0) →
  ((∀ z : Fin (m + 1) → ℤ, z (Fin.last m) = 0 → ∀ y ∈ S (Fin.last m), act (xx z) y ∈ S (Fin.last m)) ∧
    ∀ y ∈ S (Fin.last m), act (xx (eI (Fin.last m))) y + act (xx (-eI (Fin.last m))) y ∈ S (Fin.last m) ∧
      Λ (act (xx (-eI (Fin.last m))) y) = 0) →
  ∀ W : M, (∀ i, W ∈ S i) → Λ W = 1 → (∀ y, (∀ i, y ∈ S i) → Λ y = 0 → y = 0) →
  ∃ (z : Fin (m + 1) → ℂˣ) (l : M →ₗ[ℂ] ℂ), l ≠ 0 ∧ (∀ x y, l (act x y) = laurentEval z x * l y) ∧
    ∀ μ : Fin (m + 1) → ℤ, Antitone μ → 0 ≤ lastZ μ → Λ (act (xx μ) W) = symplecticCharacter μ (symplecticEigenvalues z)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
variable (n v) in
def StFact : Prop := ∀ k ∈ UnitaryIwahori n v, ∃ u ∈ OddUnitaryBorelRadical n (Fv F v), u ∈ UnitaryIwahori n v ∧ ∃ l ∈ UnitaryIwahori n v,
  (∀ i j, pp j < pp i → mat l i j = 0) ∧ k = u * l
variable (n v) in
def StLow : Prop := ∀ l ∈ UnitaryIwahori n v, (∀ i j, pp j < pp i → mat l i j = 0) → ∃ z ∈ OddUnitaryIntegralSubgroup n v,
  (∀ i j, i ≠ j → mat z i j = 0) ∧ z⁻¹ * l ∈ unitaryUnipotentRadical (OddFormMatrix n (Fv F v)) (fun i => -pp i)
variable (n v) in
def MaximalCompactIwahoriGeneration : Prop := ∀ Γ : Subgroup (OddUnitaryAtPlace n v), UnitaryIwahori n v ≤ Γ →
  (∀ (a b : SymplecticIndex₂ n) (h : a ≠ b) (e : b ≠ a.swap), wtB n a = wtB n b + 1 → sA h e ∈ Γ) →
  (∀ a : SymplecticIndex₂ n, wtB n a = 1 → mA a 1 one_ne_zero ∈ Γ) → OddUnitaryIntegralSubgroup n v ≤ Γ
end UnitaryLift.UnitaryCasselmanShalika₂
