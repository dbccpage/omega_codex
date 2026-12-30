import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.Rigidity
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.InvariantQuotients
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LowerCentralSeries
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open B MultiplicityOne₂ Kal UltralimitFunctionField Matrix Polynomial

def IsFrobeniusFieldAut {k L : Type} [Field k] [Field L] [Algebra k L] (Q : ℕ) (th : L ≃+* L) : Prop :=
  (∃ d : ℕ, 1 ≤ d ∧ Q = ringChar k ^ d) ∧ (∀ c : k, th (algebraMap k L c) = algebraMap k L c ^ Q) ∧
    ∀ a : L, {b : L | ∃ m : ℕ, (⇑th)^[m] a = b}.Finite
def Eqn {k L : Type} [Field k] [Field L] [Algebra k L] (x y : L) (P : k[X][X]) : Prop :=
  IntermediateField.adjoin k {x, y} = ⊤ ∧ ∀ R : k[X][X], R.eval₂ (aeval x : k[X] →ₐ[k] L).toRingHom y = 0 ↔ P ∣ R
def CurvesOfGenusBoundedModel : Prop := ∀ g Q : ℕ, ∃ B : ℕ, ∀ (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → IsGenus k L g →
  ∀ th : L ≃+* L, IsFrobeniusFieldAut (k := k) Q th → ∃ x y : L, th x = x ∧ th y = y ∧ Transcendental k x ∧ Transcendental k y ∧
    Nat.Coprime (functionDegree₂ k L x) (functionDegree₂ k L y) ∧ functionDegree₂ k L x ≤ B ∧ functionDegree₂ k L y ≤ B
def CurveWithFrobeniusDescent : Prop := ∀ (Q : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L], IsAlgClosed k → (ringChar k).Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L →
  ∀ th : L ≃+* L, IsFrobeniusFieldAut (k := k) Q th → ∀ x y : L, th x = x → th y = y → Transcendental k x → Transcendental k y →
    Nat.Coprime (functionDegree₂ k L x) (functionDegree₂ k L y) → ∃ P : k[X][X], Eqn x y P ∧ P.natDegree ≤ functionDegree₂ k L x ∧
      ∀ i : ℕ, (P.coeff i).natDegree ≤ functionDegree₂ k L y ∧ ∀ j : ℕ, (P.coeff i).coeff j ^ Q = (P.coeff i).coeff j
def FunctionFieldIsoOfGenerators : Prop := ∀ (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L'] (si : k ≃+* k')
  (x y : L) (x' y' : L') (P : k[X][X]), Eqn x y P → Eqn x' y' (P.map (mapRingHom (si : k →+* k'))) →
    ∃ th : L ≃+* L', (∀ c : k, th (algebraMap k L c) = algebraMap k' L' (si c)) ∧ th x = x' ∧ th y = y'
def FiniteCurvesOfParts : Prop := CurvesOfGenusBoundedModel → CurveWithFrobeniusDescent → FunctionFieldIsoOfGenerators → FiniteCurvesOfGenus
variable {l g : ℕ} [Fact l.Prime]
def cz (t : Tor l (T0 l g)) (w : J g → Kb l) (i : Fin g) : Kb l := w (i, true) * ct t (i, true) + w (i, false) * ct t (i, false)
def Cup (t : Tor l (T0 l g)) (w w' : J g → Kb l) : Kb l :=
  ∑ i : Fin g, ((dd t⁻¹ (i, true) + 1) * w (i, true) * w' (i, false) - (dd t⁻¹ (i, false) + 1) * w (i, false) * w' (i, true) -
    cz t w i * (w' (i, false) + (dd t⁻¹ (i, false) + 1) * w' (i, true)) + ∑ j : Fin g, if i < j then cz t w i * cz t⁻¹ w' j else 0)
def TorsionCupVanishing : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ) (t : Tor l (T0 l g)) (w w' : J g → Kb l), w' ⬝ᵥ ct t⁻¹ = 0 → Cup t (dd t) w' = 0 ∧
  (w ⬝ᵥ ct t = 0 → Cup t w w' = -Cup t⁻¹ w' w ∧ ∀ i₀ : Fin g, t ≠ 1 → (∀ j : J g, j ≠ (i₀, true) → dd t j = 0) →
    Cup t w w' = ∑ i ∈ Finset.univ.erase i₀, (w (i, true) * w' (i, false) - w (i, false) * w' (i, true)))
def SymplecticBasisFromLetters : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (g : ℕ) (x : J g → F) (ab : F → T0 l g), IsSurfacePresentation₂ l x ab →
  ∀ P : Matrix (J g) (J g) ℤ_[l], (∀ i j : J g, ∑ k : Fin g, (P i (k, true) * P j (k, false) - P i (k, false) * P j (k, true)) =
    if i.1 = j.1 ∧ i.2 ≠ j.2 then (if i.2 then 1 else -1) else 0) →
  ∃ (x' : J g → F) (ab' : F → T0 l g), IsSurfacePresentation₂ l x' ab' ∧ ∀ f, ab f = P *ᵥ ab' f
def SymplecticBasisOfGenerators : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (g : ℕ) (x : J g → F) (ab : F → T0 l g), IsSurfacePresentation₂ l x ab →
  ∀ (e : T0 l g →+ ℤ_[l]) (y : T0 l g) (j₀ : J g), e y = 1 → ∃ (x' : J g → F) (ab' : F → T0 l g), IsSurfacePresentation₂ l x' ab' ∧ ∀ f, e (ab f) = ab' f j₀
def SymplecticBasisFromLettersOf : Prop := FreeGroupAuxiliaryProperty → ClosedLowerCentralSeriesProperty → DegreeTwoCoordinates → SymplecticBasisFromLetters
def SymplecticBasisOfGeneratorsOf : Prop := LowerCentralSeriesAuxiliary → SymplecticBasisFromLetters → SymplecticBasisOfGenerators

end OuterAction₂
end G
end PadicSections
