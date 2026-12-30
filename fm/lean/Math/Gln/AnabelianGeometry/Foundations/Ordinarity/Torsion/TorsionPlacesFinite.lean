import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.InvariantPlaceSetStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.PlaceDifferences
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion

universe u

namespace PadicSections
namespace O
open PadicSections.B

def PicZeroCharTorsionFinite : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ p : ℕ, p.Prime → CharP k p → Finite (Pic0Tors k F p)

def AbelJacobiInjective : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 1 ≤ g → ∀ P P' : HPlace k F,
      Finsupp.single P (1 : ℤ) - Finsupp.single P' 1 ∈ Prin k F → P = P'

theorem finite_mul_torsion_of_finite_torsion {A : Type*} [AddCommGroup A] (a b : ℕ)
    (ha : {x : A | a • x = 0}.Finite) (hb : {x : A | b • x = 0}.Finite) :
    {x : A | (a * b) • x = 0}.Finite := by
  have hsub : {x : A | (a * b) • x = 0} ⊆ (fun x => b • x) ⁻¹' {x | a • x = 0} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    rw [smul_smul]; exact hx
  refine Set.Finite.subset (Set.Finite.preimage' ha fun z _ => ?_) hsub
  by_cases hz : ∃ x0 : A, b • x0 = z
  · obtain ⟨x0, rfl⟩ := hz
    refine (hb.image (fun t => x0 + t)).subset ?_
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    refine ⟨x - x0, ?_, by abel_nf⟩
    show b • (x - x0) = 0
    rw [smul_sub, hx, sub_self]
  · convert Set.finite_empty
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun h => hz ⟨x, h⟩

theorem finite_picZero_torsion (hFin : PadicSections.V.PicTorsionFinite.{u}) (hP : PicZeroCharTorsionFinite.{u})
    (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (N : ℕ) : 0 < N → {x : PicardZero k F | N • x = 0}.Finite := by
  induction N using Nat.recOnMul with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one =>
    intro _
    convert Set.finite_singleton (0 : PicardZero k F)
    ext x; simp
  | prime p hp =>
    intro _
    by_cases hz : (p : k) = 0
    · have hd : ringChar k ∣ p := ringChar.dvd hz
      have h1 : ringChar k ≠ 1 := CharP.ringChar_ne_one
      have he : ringChar k = p := (hp.eq_one_or_self_of_dvd _ hd).resolve_left h1
      have hc : CharP k p := ringChar.eq_iff.mp he
      have h := hP k F hF p hp hc
      exact @Set.toFinite _ {x : PicardZero k F | p • x = 0} h
    · have h := hFin k F hF p hp.one_lt.le hz
      exact @Set.toFinite _ {x : PicardZero k F | p • x = 0} h
  | mul a b iha ihb =>
    intro hab
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hab)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab)
    exact finite_mul_torsion_of_finite_torsion a b (iha ha) (ihb hb)

theorem finiteTorsionPlaces_of_abelJacobiInjective (hFin : PadicSections.V.PicTorsionFinite.{u}) (hP : PicZeroCharTorsionFinite.{u})
    (hI : AbelJacobiInjective.{u}) : FiniteTorsionPlaces.{u} := by
  intro k F _ _ _ _ hF g hg hg1 P0 N hN
  have hdeg : ∀ P : HPlace k F, Finsupp.single P (1 : ℤ) - Finsupp.single P0 1 ∈ DegreeZeroDivisors k F := by
    intro P
    simp only [DegreeZeroDivisors, AddMonoidHom.mem_ker]
    exact deg_single_sub_single_eq_zero hF P P0
  let φ : HPlace k F → PicardZero k F := fun P =>
    QuotientAddGroup.mk (⟨Finsupp.single P (1 : ℤ) - Finsupp.single P0 1, hdeg P⟩ : DegreeZeroDivisors k F)
  have hsub : {P : HPlace k F | N • (Finsupp.single P (1 : ℤ) - Finsupp.single P0 1) ∈ Prin k F} ⊆
      φ ⁻¹' {x | N • x = 0} := by
    intro P hPm
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ]
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    simpa using hPm
  refine Set.Finite.subset (Set.Finite.preimage ?_ (finite_picZero_torsion hFin hP k F hF N hN)) hsub
  intro P _ P' _ h
  simp only [φ] at h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  have h2 : Finsupp.single P' (1 : ℤ) - Finsupp.single P 1 ∈ Prin k F := by
    convert h using 1
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  exact (hI k F hF g hg hg1 P' P h2).symm

end O
end PadicSections
