import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def IsUnitOfNonzeroOnDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (K : Type) [NormedCommRing K] (L : Lr r ℂ_[l] K) (k' : FinitePadicSubfield l) (x : K),
  (∀ j n, L.co x j n ∈ k'.1) → (∀ j, L.co x j ≠ 0) → IsUnit x
def AffinoidNonzeroOnDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (k' : FinitePadicSubfield l) (x : K),
  (∀ j n, C.co x j n ∈ k'.1) → x ∈ C.A → x ≠ 0 → ∀ j, C.co x j ≠ 0
def AffinoidDivisibility : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (k' : FinitePadicSubfield l) (x : K),
  (∀ j n, C.co x j n ∈ k'.1) → x ∈ C.A → x ≠ 0 → ∃ y ∈ C.A, ∃ a ≠ 0, x * y = X.ex a
def AffinoidQuotients : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (k' : FinitePadicSubfield l) (x : Fin 4 → K),
  (∀ s j n, C.co (x s) j n ∈ k'.1) → x 0 ∈ C.A → x 0 ≠ 0 →
  x 1 ∈ C.A → x 2 ∈ C.B → x 3 ∈ C.B → IsUnit (x 2) → x 1 * x 2 = x 0 * x 3 → ∃ a, x 1 = X.ex a * x 0
theorem PA_of_Fd_Nz_Dv_Qt (hFd : IsUnitOfNonzeroOnDiscs) (hNz : AffinoidNonzeroOnDiscs) (hDv : AffinoidDivisibility) (hQt : AffinoidQuotients) : ModelPatchingStatement := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X k' x hc h0 h1
  refine ⟨hFd l r K C.toLr k' (x 0) (hc 0) (hNz l Ω κ F b M k r D K τ C X k' (x 0) (hc 0) h0 h1),
    hDv l Ω κ F b M k r D K τ C X k' (x 0) (hc 0) h0 h1, ?_⟩
  intro ha hb2 hb3 hu he
  exact hQt l Ω κ F b M k r D K τ C X k' x hc h0 h1 ha hb2 hb3 hu he
end PadicSections.G.LocalCurveModels
