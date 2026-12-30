import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackStatement
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.DivisorDegree

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace PolarPullbackDegree

open PadicSections.B PadicSections.G.ZarhinThetaJacobians PadicSections.G.PolarDivisorUniqueness PadicSections.G.PolarDivisorOfPullback

theorem pull_holds : PolarDegreePullback := by
  intro k Ω _ _ _ _ E E' hE ι _ a hEF hE'F ha D D' hD hD'
  letI : Algebra E E' := (IntermediateField.inclusion hE).toRingHom.toAlgebra
  haveI : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨x, hxt, -⟩ := hEF.2.1
  have hxt' : Transcendental k (algebraMap E E' x) :=
    (transcendental_algebraMap_iff (algebraMap E E').injective).2 hxt
  obtain ⟨D0, hD0⟩ := (PadicSections.K.poleDegreeEqFieldDegree_holds k E' hE'F _ hxt').1
  obtain ⟨hfd, -⟩ := (PadicSections.K.poleDegreeEqFieldDegree_holds k E' hE'F _ hxt').2 D0 hD0
  have h3 := functionDegree_algebraMap_eq_finrank_mul (k := k) (F := E) (E := E') x
  unfold FunctionFieldElementDegree at h3
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k ({algebraMap E E' x} : Set E')) E' :=
    Module.finrank_pos
  have hfin : FiniteDimensional E E' := by
    apply Module.finite_of_finrank_pos
    by_contra h0
    push Not at h0
    rw [Nat.le_zero.1 h0, zero_mul] at h3
    omega
  have hrel : IntermediateField.relfinrank E E' = Module.finrank E E' := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hE]
    exact LinearEquiv.finrank_eq
      { toFun := fun y => ⟨y.1, y.2⟩
        invFun := fun y => ⟨y.1, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hrel]
  exact PadicSections.G.DivisorDegreePullback.deg_pull (k := k) (F := E) (E := E') hEF hfin hD hD'
