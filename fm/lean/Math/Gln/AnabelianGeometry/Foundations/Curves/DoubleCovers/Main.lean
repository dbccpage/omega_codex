import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DoubleCovers.Equivariance
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.QuadraticCoverStatement

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticCoverTorsionPushPull

open PadicSections.B QuadraticCoverFibre QuadraticCoverDivisor QuadraticCoverEquivariance

variable {k C Y : Type} [Field k] [Field C] [Field Y] [Algebra k C] [Algebra k Y]
  [Algebra C Y] [IsScalarTower k C Y] [IsAlgClosed k] (hC : IsFunField k C) (hY : IsFunField k Y)
  (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1)

def pushD0 : DegreeZeroDivisors k Y →+ DegreeZeroDivisors k C :=
  ((divisorPushforwardHom hC hY).comp (DegreeZeroDivisors k Y).subtype).codRestrict (DegreeZeroDivisors k C) fun D => by
    have h := D.2
    simp only [DegreeZeroDivisors, AddMonoidHom.mem_ker] at h ⊢
    change HDiv.deg (divisorPushforwardHom hC hY D.1) = 0
    rw [deg_push hC hY]
    exact h

def pullD0 : DegreeZeroDivisors k C →+ DegreeZeroDivisors k Y :=
  ((divisorPullbackHom hC hY).comp (DegreeZeroDivisors k C).subtype).codRestrict (DegreeZeroDivisors k Y) fun D => by
    have h := D.2
    simp only [DegreeZeroDivisors, AddMonoidHom.mem_ker] at h ⊢
    change HDiv.deg (divisorPullbackHom hC hY D.1) = 0
    rw [deg_pull hC hY h2]
    rw [show HDiv.deg D.1 = 0 from h, mul_zero]

def pushP0 : PicardZero k Y →+ PicardZero k C :=
  QuotientAddGroup.map _ _ (pushD0 hC hY) fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact pushH_mem_principal hC hY h2 τ hτ hD

def pullP0 : PicardZero k C →+ PicardZero k Y :=
  QuotientAddGroup.map _ _ (pullD0 hC hY h2) fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact pullH_mem_principal hC hY hD

def pushforwardPic0Torsion (n : ℕ) : Pic0Tors k Y n →+ Pic0Tors k C n :=
  ((pushP0 hC hY h2 τ hτ).comp (Pic0Tors k Y n).subtype).codRestrict (Pic0Tors k C n) fun x => by
    have h : n • (x : PicardZero k Y) = 0 := x.2
    change n • pushP0 hC hY h2 τ hτ x = 0
    rw [← map_nsmul, h, map_zero]

def pullbackPic0Torsion (n : ℕ) : Pic0Tors k C n →+ Pic0Tors k Y n :=
  ((pullP0 hC hY h2).comp (Pic0Tors k C n).subtype).codRestrict (Pic0Tors k Y n) fun x => by
    have h : n • (x : PicardZero k C) = 0 := x.2
    change n • pullP0 hC hY h2 x = 0
    rw [← map_nsmul, h, map_zero]

theorem pull_push_T (n : ℕ) (x : Pic0Tors k Y n) :
    pullbackPic0Torsion hC hY h2 n (pushforwardPic0Torsion hC hY h2 τ hτ n x) =
      x + Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (τ.restrictScalars k)) n x := by
  rcases x with ⟨q, hq⟩
  apply Subtype.ext
  induction q using QuotientAddGroup.induction_on with
  | H D =>
    change pullP0 hC hY h2 (pushP0 hC hY h2 τ hτ (QuotientAddGroup.mk D)) =
      QuotientAddGroup.mk D + PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (τ.restrictScalars k))
        (QuotientAddGroup.mk D)
    simp only [pullP0, pushP0, PicardZero.push, QuotientAddGroup.map_mk, ← QuotientAddGroup.mk_add]
    congr 1
    apply Subtype.ext
    exact pull_push hC hY h2 τ hτ D.1

theorem pull_equiv_T (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (sC : ConstantPreservingAut₃ k C) (sY : ConstantPreservingAut₃ k Y)
    (hs : ∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c)) (n : ℕ)
    (x : Pic0Tors k C n) :
    pullbackPic0Torsion hC hY h2 n (Pic0Tors.push placeDegreeAutInvariant_holds.{0} sC n x) =
      Pic0Tors.push placeDegreeAutInvariant_holds.{0} sY n (pullbackPic0Torsion hC hY h2 n x) := by
  rcases x with ⟨q, hq⟩
  apply Subtype.ext
  induction q using QuotientAddGroup.induction_on with
  | H D =>
    change pullP0 hC hY h2 (PicardZero.push placeDegreeAutInvariant_holds.{0} sC (QuotientAddGroup.mk D)) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} sY (pullP0 hC hY h2 (QuotientAddGroup.mk D))
    simp only [pullP0, PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact pull_equiv hC hY h2 τ hτ sC sY hs D.1

end QuadraticCoverTorsionPushPull

theorem quadraticCoverPushPull_holds : QuadraticCoverPushPull := by
  intro k _ _ C Y _ _ _ _ _ _ hC hY h2 τ hτ n
  exact ⟨QuadraticCoverTorsionPushPull.pushforwardPic0Torsion hC hY h2 τ hτ n, QuadraticCoverTorsionPushPull.pullbackPic0Torsion hC hY h2 n,
    QuadraticCoverTorsionPushPull.pull_push_T hC hY h2 τ hτ n,
    fun sC sY hs x => QuadraticCoverTorsionPushPull.pull_equiv_T hC hY h2 τ hτ sC sY hs n x⟩

end G
end PadicSections
