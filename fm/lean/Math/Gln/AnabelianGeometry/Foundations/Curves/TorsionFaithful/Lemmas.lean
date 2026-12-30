import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.DivisorNorm

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem isGenus_unique₉ {k F : Type} [Field k] [Field F] [Algebra k F] {g g' : ℤ}
    (hg : IsGenus k F g) (hg' : IsGenus k F g') : g = g' := by
  obtain ⟨D, hD⟩ := hg.2
  obtain ⟨D', hD'⟩ := hg'.2
  have h1 := (hg'.1 D).2
  have h2 := (hg.1 D').2
  omega

theorem aut_pow_eq_one_of_pow_apply_eq {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (r : ℕ)
    (hsr : ∀ y : F, (e2PowK s r).σ y = y) : s.σ ^ r = 1 := by
  apply RingEquiv.ext
  intro y
  rw [PadicSections.H.YFixQuotB.ring_pow_apply, ← e2PowK_apply]
  exact hsr y

theorem mem_range_autFixedField_iff {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (hs : e2OverK s) (f : F) :
    f ∈ Set.range (algebraMap (autFixedField₂ s hs) F) ↔ s.σ f = f := by
  constructor
  · rintro ⟨c, rfl⟩
    exact c.2
  · intro h
    exact ⟨⟨f, h⟩, rfl⟩

theorem push_sub_mem_principal_of_torsion_trivial {k F : Type} [Field k] [Field F] [Algebra k F] (l : ℕ) (s : ConstantPreservingAut₃ k F)
    (hpic : e2PicTriv l s) (c : ℕ) (E : HDiv k F) (hE : E ∈ DegreeZeroDivisors k F)
    (hN : (l ^ c) • E ∈ Prin k F) : HDiv.push s E - E ∈ Prin k F := by
  have hx : (QuotientAddGroup.mk (⟨E, hE⟩ : DegreeZeroDivisors k F) : PicardZero k F) ∈ Pic0Tors k F (l ^ c) := by
    change (l ^ c) • (QuotientAddGroup.mk (⟨E, hE⟩ : DegreeZeroDivisors k F) : PicardZero k F) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact hN
  have h := congrArg Subtype.val (hpic c ⟨_, hx⟩)
  change PicardZero.push placeDegreeAutInvariant_holds s (QuotientAddGroup.mk ⟨E, hE⟩) =
    QuotientAddGroup.mk ⟨E, hE⟩ at h
  unfold PicardZero.push at h
  rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  have e : HDiv.push s E - E = -((-(DegreeZeroDivisors.push placeDegreeAutInvariant_holds s ⟨E, hE⟩) +
      (⟨E, hE⟩ : DegreeZeroDivisors k F) : DegreeZeroDivisors k F) : HDiv k F) := by
    change _ = -(-(HDiv.push s E) + E)
    abel
  rw [e]
  exact (Prin k F).neg_mem h

end G
end PadicSections

end
