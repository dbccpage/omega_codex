import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.Generation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def ImageInRadiusOneClasses : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C), ∀ x : M.SameDiscClasses, X.io x ∈ C.toCe.G 1
def GeneratorsDivisibleByCoprime : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C), ∀ p : ℕ, ¬ l ∣ p → ∀ j z, ‖b.j z‖ < 1 → ∃ y ∈ M.SameDiscClasses, p • y = df (X.Q j z) (X.Q j 0)

theorem coprimeDivisibleGivenDiscs_of_generators (hN1 : N1) (hg : ImageInRadiusOneClasses) (he : GeneratorsDivisibleByCoprime) : CoprimeDivisibleGivenDiscs := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X q hq x hx
  have hx' : x ∈ AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (X.Q j z) (X.Q j 0)} := X.cls.2 ▸ hx
  clear hx
  have hex : ∃ y ∈ M.SameDiscClasses, q • y = x := by
    induction hx' using AddSubgroup.closure_induction with
    | mem g hg' =>
      obtain ⟨j, z, hz, rfl⟩ := hg'
      exact he l Ω κ F b M k r D K τ C X q hq j z hz
    | zero => exact ⟨0, zero_mem _, smul_zero _⟩
    | add g g' _ _ h1 h2 =>
      obtain ⟨y1, hy1, e1⟩ := h1
      obtain ⟨y2, hy2, e2⟩ := h2
      exact ⟨y1 + y2, add_mem hy1 hy2, by rw [smul_add, e1, e2]⟩
    | neg g _ h1 =>
      obtain ⟨y1, hy1, e1⟩ := h1
      exact ⟨-y1, neg_mem hy1, by rw [smul_neg, e1]⟩
  obtain ⟨y, hy, hqy⟩ := hex
  refine ⟨y, ⟨hy, hqy⟩, ?_⟩
  rintro y' ⟨hy', hqy'⟩
  let d : M.SameDiscClasses := ⟨y' - y, sub_mem hy' hy⟩
  have hd : q • d = 0 := Subtype.ext (by
    show q • (y' - y) = 0
    rw [smul_sub, hqy, hqy', sub_self])
  have h0 : q • X.io d = 0 := by rw [← map_nsmul, hd, map_zero]
  have hio : X.io d = 0 := radiusOne_eq_zero_of_coprime_nsmul_eq_zero hN1 C q hq _ (hg l Ω κ F b M k r D K τ C X d) h0
  have hd0 : d = 0 := X.cls.1 (hio.trans (map_zero _).symm)
  have := congrArg Subtype.val hd0
  exact sub_eq_zero.1 this

end PadicSections.G.LocalCurveModels
