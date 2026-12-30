import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.BoundedOrder
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def KernelLineBaseChange : Prop := ∀ (Ph : Type) [Field Ph] (R1 : Type) [CommRing R1] [IsDomain R1] (ι : R1 →+* Ph), Function.Injective ι →
  ∀ (IN : Type) [Fintype IN] (E : Set (IN → R1)) (s₁ : IN → R1),
    SystemKernel₂ (algebraMap R1 (FractionRing R1)) E = {y | ∃ a : FractionRing R1, y = a • fun i => algebraMap R1 _ (s₁ i)} →
    SystemKernel₂ ι E = {w | ∃ a : Ph, w = a • fun i => ι (s₁ i)}
def NonzeroKernelOverFractionField : Prop := ∀ (Ph : Type) [Field Ph] (R1 : Type) [CommRing R1] [IsDomain R1] (ι : R1 →+* Ph), Function.Injective ι →
  ∀ (IN : Type) [Fintype IN] (E : Set (IN → R1)), (∃ w ∈ SystemKernel₂ ι E, w ≠ 0) → ∃ y ∈ SystemKernel₂ (algebraMap R1 (FractionRing R1)) E, y ≠ 0
def TrivialKernelOverFractionField : Prop := ∀ (R1 : Type) [CommRing R1] [IsDomain R1] (IN : Type) [Fintype IN] (E : Set (IN → R1)),
  (∀ v : IN → R1, (∀ e ∈ E, ∑ i, e i * v i = 0) → v = 0) → SystemKernel₂ (algebraMap R1 (FractionRing R1)) E = {0}
def DiscValuesGlue : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R) (S : Sv P r)
    (Ph : Fin (r + 1) → Type) [∀ j, Field (Ph j)] (π : ∀ j, RationalSeriesSubring₂ S →+* Ph j), (∀ j x, π j x = 0 ↔ ∀ n, S.C.co x.1 j n = 0) →
    (∀ j (x : RationalSeriesSubring₂ S), ∃ x' : RationalSeriesSubring₂ S, π j x' = π j x ∧ (x.1 ∈ S.C.B → x'.1 ∈ S.C.B) ∧ ∀ j' ≠ j, ∀ n, S.C.co x'.1 j' n = 0) →
  ∀ (x0 x1 : RationalSeriesSubring₂ S) (y2 y3 : ∀ j, RationalSeriesSubring₂ S), (∀ j, (y2 j).1 ∈ S.C.B ∧ (y3 j).1 ∈ S.C.B ∧ π j (y2 j) ≠ 0) →
    (∀ j, π j x1 * π j (y2 j) = π j x0 * π j (y3 j)) →
  ∃ x2 x3 : RationalSeriesSubring₂ S, x2.1 ∈ S.C.B ∧ x3.1 ∈ S.C.B ∧ IsUnit x2.1 ∧ x1.1 * x2.1 = x0.1 * x3.1 ∧ ∀ j, π j x2 = π j (y2 j) ∧ π j x3 = π j (y3 j)
end PadicSections.G.LocalCurveModels.Q
