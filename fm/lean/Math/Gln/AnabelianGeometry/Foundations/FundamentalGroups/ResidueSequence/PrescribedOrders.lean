import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ResidueSequence.SumOfOrders

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_unit_ordAt_eq_of_sum_eq_zero (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hd1 : ∀ V : HPlace k F, V.deg = 1) {n : ℕ} [NeZero n] (hdiv : ∀ x : PicardZero k F, ∃ y : PicardZero k F, n • y = x)
    {SH : Set (HPlace k F)} (T : Finset (HPlace k F)) (hT : ∀ V, V ∈ T ↔ V ∈ SH)
    (a : HPlace k F → ZMod n) (ha : ∑ V ∈ T, a V = 0) :
    ∃ f : Fˣ, f ∈ twUSet k F SH n ∧
      ∀ V ∈ T, ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt (f : F) V : ℤ) : ZMod n) = a V := by
  classical
  rcases T.eq_empty_or_nonempty with hE | ⟨V0, hV0⟩
  · refine ⟨1, ⟨0, fun V t _ => by simp, fun V _ => by simp⟩, ?_⟩
    intro V hV; simp [hE] at hV
  set s : ℤ := ∑ V ∈ T, ((a V).val : ℤ) with hs
  have hsn : ((s : ℤ) : ZMod n) = 0 := by
    rw [hs, Int.cast_sum]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; exact ha
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s n).1 hsn
  set B : HDiv k F := (∑ V ∈ T, Finsupp.single V ((a V).val : ℤ)) - Finsupp.single V0 (n * m)
    with hB
  have hBdeg : B ∈ DegreeZeroDivisors k F := by
    show degHom k F B = 0
    rw [hB, map_sub, map_sum]
    show (∑ V ∈ T, HDiv.deg (Finsupp.single V ((a V).val : ℤ))) - HDiv.deg (Finsupp.single V0 _) = 0
    simp_rw [deg_single_of_deg_eq_one₂ hd1]
    rw [← hs, hm, sub_self]
  obtain ⟨y, hy⟩ := hdiv (QuotientAddGroup.mk ⟨B, hBdeg⟩)
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hy
  have hP : (-(n • (E : HDiv k F)) + B) ∈ Prin k F := by
    have := AddSubgroup.mem_addSubgroupOf.1 hy
    simpa using this
  obtain ⟨g, hg, hgD⟩ := hP
  have hBV : ∀ V, B V = (if V ∈ T then ((a V).val : ℤ) else 0) - (if V = V0 then (n * m : ℤ) else 0) := by
    intro V
    rw [hB, Finsupp.sub_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    by_cases h : V = V0
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨Units.mk0 g hg, ⟨_, hgD, fun V hV => ?_⟩, fun V hV => ?_⟩
  · have hVT : V ∉ T := fun h => hV ((hT V).1 h)
    have hne : V ≠ V0 := fun h => hVT (h ▸ hV0)
    refine ⟨-(E : HDiv k F) V, ?_⟩
    rw [Finsupp.add_apply, hBV V]
    simp [hVT, hne]
  · rw [Units.val_mk0, ordAt_eq_of_isDivOf₃ hu hgD V, Finsupp.add_apply, hBV V]
    by_cases h : V = V0
    · subst h; simp [hV, Int.cast_natCast, ZMod.natCast_zmod_val]
    · simp [hV, h, Int.cast_natCast, ZMod.natCast_zmod_val]
end G
end PadicSections

end
