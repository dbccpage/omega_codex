import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.Image
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def RadiusOneTorsionInImage : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C), ∀ n : ℕ, ∀ y ∈ C.toCe.G 1, l ^ n • y = 0 → y ∈ X.io.range
def PrimePowerTorsionFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C), ∀ n : ℕ, {x : M.SameDiscClasses | l ^ n • x = 0}.Finite

theorem torsionClassesFiniteness_of_image_of_finite (hN1 : N1) (hr : RadiusOneTorsionInImage) (hf : PrimePowerTorsionFinite) : TorsionClassesFiniteness := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X n
  obtain ⟨-, -, hG⟩ := hN1 K C.toCe
  have hnf : ∀ x : M.SameDiscClasses, ∃ z, C.toCe.h z = z ∧ ‖z‖ < 1 ∧ X.io x = C.toCe.cl (1 + z) := by
    intro x
    obtain ⟨z, hz, hz1, -, he⟩ := ((hG 1 zero_le_one).1 _).1 (imageInRadiusOneClasses_holds l Ω κ F b M k r D K τ C X x)
    exact ⟨z, hz, hz1, he⟩
  choose zf hzh hz1 hze using hnf
  have hfin := hf l Ω κ F b M k r D K τ C X n
  have hδ : ∃ δ < (1 : ℝ), 0 ≤ δ ∧ ∀ x ∈ hfin.toFinset, ‖zf x‖ ≤ δ := by
    induction hfin.toFinset using Finset.induction_on with
    | empty => exact ⟨0, zero_lt_one, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨δ, h1, h0, hs⟩ := ih
      refine ⟨max ‖zf a‖ δ, max_lt (hz1 a) h1, le_max_of_le_right h0, ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (hs x hx).trans (le_max_right _ _)
  obtain ⟨δ, hδ1, hδ0, hδs⟩ := hδ
  refine ⟨δ, hδ1, fun y hy hyn => ?_⟩
  have hyr := hr l Ω κ F b M k r D K τ C X n y hy hyn
  refine ⟨?_, hyr⟩
  obtain ⟨x, rfl⟩ := hyr
  have hx0 : l ^ n • x = 0 := X.cls.1 (by rw [map_nsmul, hyn, map_zero])
  have hxs : x ∈ hfin.toFinset := hfin.mem_toFinset.2 hx0
  exact ((hG δ hδ0).1 _).2 ⟨zf x, hzh x, hz1 x, hδs x hxs, hze x⟩

end PadicSections.G.LocalCurveModels
