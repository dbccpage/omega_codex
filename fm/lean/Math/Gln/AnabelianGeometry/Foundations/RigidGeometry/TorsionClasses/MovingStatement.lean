import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def DiscPointJoinedOffSet : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C),
  ∀ (T : Set Ω), T.Finite → ∀ j z, ‖b.j z‖ < 1 → ∃ z' ∉ T, ‖b.j z'‖ < 1 ∧
    df (X.Q j z) (X.Q j z') ∈ AddSubgroup.closure {x | ∃ j, ∃ z ∉ T, ∃ z' ∉ T, ‖b.j z‖ < 1 ∧ ‖b.j z'‖ < 1 ∧ x = df (X.Q j z) (X.Q j z')}

theorem pointDifference_add_pointDifference {k L : Type} [Field k] [Field L] [Algebra k L] (P P' P'' : HPlace k L) :
    df P P' + df P' P'' = df P P'' := by
  unfold df
  rw [← QuotientAddGroup.mk_add]
  congr 1
  abel

theorem torsionClassesMoving_of_discPointJoinedOffSet (h : DiscPointJoinedOffSet) : TorsionClassesMoving := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X T hT x hx
  rw [X.cls.2] at hx
  refine (AddSubgroup.closure_le _).2 ?_ hx
  rintro g ⟨j, z, hz, rfl⟩
  obtain ⟨z1, hz1T, hz1, h1⟩ := h l Ω κ F b M k r D K τ C X T hT j z hz
  have h0 : ‖b.j 0‖ < 1 := by rw [map_zero, norm_zero]; exact zero_lt_one
  obtain ⟨z0, hz0T, hz0, h0'⟩ := h l Ω κ F b M k r D K τ C X T hT j 0 h0
  have hm : df (X.Q j z1) (X.Q j z0) ∈ AddSubgroup.closure {x | ∃ j, ∃ z ∉ T, ∃ z' ∉ T, ‖b.j z‖ < 1 ∧ ‖b.j z'‖ < 1 ∧ x = df (X.Q j z) (X.Q j z')} :=
    AddSubgroup.subset_closure ⟨j, z1, hz1T, z0, hz0T, hz1, hz0, rfl⟩
  have e : df (X.Q j z) (X.Q j 0) = df (X.Q j z) (X.Q j z1) + df (X.Q j z1) (X.Q j z0) - df (X.Q j 0) (X.Q j z0) := by
    rw [pointDifference_add_pointDifference, eq_sub_iff_add_eq, pointDifference_add_pointDifference]
  rw [e]
  exact sub_mem (add_mem h1 hm) h0'

end PadicSections.G.LocalCurveModels
