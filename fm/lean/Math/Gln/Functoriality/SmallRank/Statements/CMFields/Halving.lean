import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralIdentities
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.Defs
open NumberField Filter
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def IsConjInvSymmetric {n : ℕ} (x : Fin n → ℂ) : Prop :=
  (Finset.univ.val.map fun i => starRingEnd ℂ (x i)) = Finset.univ.val.map fun i => (x i)⁻¹
def AtomicMeasureVanishing : Prop := ∀ (n C : ℕ) (ι : Type) (c : ι → ℂ) (x : ι → Fin n → ℂ) (R : ℝ), 0 < R → (Summable fun j => ‖c j‖) →
  (∀ j, IsConjInvSymmetric (x j) ∧ ∀ i, R⁻¹ ≤ ‖x j i‖ ∧ ‖x j i‖ ≤ R) →
  (∀ a : Fin n → ℤ, (∀ i i', i ≠ i' → (C : ℤ) ≤ |a i - a i'|) → HasSum (fun j => c j * ∏ i, x j i ^ a i) 0) →
  ∀ y, HasSum (fun j => if x j = y then c j else 0) 0
def permutationOrbit {n : ℕ} (x : Fin n → ℂ) : Multiset (Fin n → ℂ) := Finset.univ.val.map fun w : Equiv.Perm (Fin n) => x ∘ w
def Atom : Prop := ∀ (T : Type) [Fintype T] (n : ℕ) (ι : Type) (c : ι → ℂ) (M : ι → T → Multiset (Fin n → ℂ))
  (q : T → ℝ) (good : ι → Prop) (x : ι → T → Fin n → ℂ) (R : ℝ), 0 < R → (Summable fun j => if good j then ‖c j‖ else 0) →
  (∀ j u, ∀ α ∈ M j u, ∀ i, α i ≠ 0) →
  (∀ j, good j → ∀ u, M j u = permutationOrbit (x j u) ∧ IsConjInvSymmetric (x j u) ∧ ∀ i, R⁻¹ ≤ ‖x j u i‖ ∧ ‖x j u i‖ ≤ R) →
  (∀ j, ¬ good j → ∃ u, ∀ α ∈ M j u, ¬ SimpleTraceFormula.IsUnlinkedParameter (q u) α) →
  (∀ a : T → Fin n → ℤ, (∀ u, StrictAnti (a u)) →
    HasSum (fun j => c j * ∏ u, ((M j u).map fun α => ∏ i, α i ^ a u i).sum) 0) →
  ∀ y : T → Fin n → ℂ, (∀ u, SimpleTraceFormula.IsUnlinkedParameter (q u) (y u)) →
    HasSum (fun j => if good j ∧ ∀ u, permutationOrbit (x j u) = permutationOrbit (y u) then c j else 0) 0
def IsobaricStrongMultiplicityOne : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), (∀ᶠ v in cofinite, satI A v = satI B v) → A = B
def TrivAt {k : Fld} [NumberField k] (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : Prop := lch χ v = 1
def Dbl {k : Fld} [NumberField k] (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (χ : Hecke k) (X : Isob k) : Prop := (∀ a, χ.χ a ^ 2 = 1) ∧
  ∀ᶠ v in cofinite, satI X v = t v + (t v).map ((lch χ v (SymplecticTransfer.unif v) : ℂ) * ·)
def Half : Prop := IsobaricStrongMultiplicityOne → ∀ (k : Fld) [NumberField k] (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (P : Finset (AutomorphicTensorProduct.Pl k) → Isob k → Prop),
  (∀ B B' X, B ⊆ B' → P B' X → P B X) →
  (∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ χ X, Dbl t χ X ∧ P B X ∧ (∀ v ∈ B, TrivAt χ v) ∧ ∃ p ∉ B, ¬ χ.Unr p) →
  ∃ U : Isob k, ∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ χ, (∀ v ∈ B, TrivAt χ v) ∧ Dbl t χ (U + twI χ U) ∧ P B (U + twI χ U)
def UPr : Prop := BaseChangeAndInduction.Cyc fun k k' _ _ d _ _ _ C => d = 2 → IsTotallyReal k → IsTotallyComplex k' →
  ∀ (n : ℕ) (hn : 0 < n) (τ : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (l : ℂ), Odd n → τ.Unitary → SplitIn C.le v →
  t.In (τ.loc v) l → ∃ T : Cusp k' (Fin n), T.Unitary ∧ WBC C.le {cf τ hn} {cf T hn} ∧
    ∀ u w (e : AdelicSymplecticBasics.Fv k u ≃+* AdelicSymplecticBasics.Fv k' w), IsSplitCompletionIso (incl C.le) u w e →
      IsIsomorphicRep (τ.loc u) ⟨(T.loc w).Y, (T.loc w).π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)⟩
end TotallyRealFunctoriality
