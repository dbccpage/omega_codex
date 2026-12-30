import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.InvariantPlaceSetStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_push_pow_add₂ (s : ConstantPreservingAut₃ k F) (a b : ℕ) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow s (a + b)) V = HPlace.push (ConstantPreservingAutPowers.pow s a) (HPlace.push (ConstantPreservingAutPowers.pow s b) V) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (ConstantPreservingAutPowers.push_one _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    change HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s (a + b))) V =
      HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s a)) (HPlace.push (ConstantPreservingAutPowers.pow s b) V)
    rw [ConstantPreservingAutPowers.push_mul, ConstantPreservingAutPowers.push_mul, ih]

theorem place_push_pow_mul_eq_self (s : ConstantPreservingAut₃ k F) (a : ℕ) (V : HPlace k F)
    (h : HPlace.push (ConstantPreservingAutPowers.pow s a) V = V) (c : ℕ) :
    HPlace.push (ConstantPreservingAutPowers.pow s (a * c)) V = V := by
  induction c with
  | zero => rw [Nat.mul_zero]; exact ConstantPreservingAutPowers.push_one V
  | succ c ih => rw [Nat.mul_succ, place_push_pow_add₂, h, ih]

theorem push_fix (s : ConstantPreservingAut₃ k F) (D : HDiv k F)
    (h : ∀ V ∈ D.support, HPlace.push s V = V) : HDiv.push s D = D := by
  change Finsupp.mapDomain (HPlace.push s) D = D
  rw [Finsupp.mapDomain_congr (g := id) h, Finsupp.mapDomain_id]

end

theorem degreeZeroDivisorTorsion_of_model (q : ℕ) (hM : FiniteFieldModelExists.{u} q) (hP : PlaceFixedByFrobeniusPow.{u} q)
    (hG : FrobeniusFixedClassesFinite.{u} q) (hB : PadicSections.V.CurveBasicProperties.{u}) : DegreeZeroDivisorTorsion.{u} q := by
  intro k F _ _ _ _ _ hq hk hF D hD
  obtain ⟨m⟩ := hM k F hq hk hF
  obtain ⟨g, hg⟩ := (hB k F hF).1
  have hfix : ∀ V : HPlace k F, ∃ n : ℕ, 0 < n ∧ HPlace.push (ConstantPreservingAutPowers.pow m.pi n) V = V :=
    hP k F hq hk hF m.s m.pi m.s_pos m.const m.gen
  choose nV hnV hV using hfix
  set n : ℕ := ∏ V ∈ D.support, nV V with harderNarasimhan_def
  have hn : 0 < n := Finset.prod_pos fun V _ => hnV V
  let m' := m.pow n hn
  have hD0 : D ∈ DegreeZeroDivisors k F := by
    simp only [DegreeZeroDivisors, AddMonoidHom.mem_ker]; exact hD
  have hpush : HDiv.push m'.pi D = D := by
    apply push_fix
    intro V hVs
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem nV hVs
    change HPlace.push (ConstantPreservingAutPowers.pow m.pi n) V = V
    rw [harderNarasimhan_def, hc]
    exact place_push_pow_mul_eq_self m.pi (nV V) V (hV V) c
  set x : PicardZero k F := QuotientAddGroup.mk (⟨D, hD0⟩ : DegreeZeroDivisors k F) with hx_def
  have hxG : x ∈ m'.G := by
    change m'.piP x = x
    simp only [FrobeniusModel.piP, PicardZero.push, hx_def, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact hpush
  have hfin : m'.G.Finite := hG k F hq hk hF (g : ℤ) hg m'
  let H : AddSubgroup (PicardZero k F) := AddMonoidHom.eqLocus m'.piP (AddMonoidHom.id _)
  have hHG : (H : Set (PicardZero k F)) = m'.G := rfl
  have : Finite H := by
    change Finite (H : Set (PicardZero k F))
    rw [hHG]; exact hfin.to_subtype
  let y : H := ⟨x, hxG⟩
  have hy : IsOfFinAddOrder y := isOfFinAddOrder_of_finite y
  refine ⟨addOrderOf y, hy.addOrderOf_pos, ?_⟩
  have h0 : (addOrderOf y) • x = 0 := by
    have := congrArg (fun z : H => (z : PicardZero k F)) (addOrderOf_nsmul_eq_zero y)
    simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using this
  rw [hx_def, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at h0
  simpa using h0

end O
end PadicSections
