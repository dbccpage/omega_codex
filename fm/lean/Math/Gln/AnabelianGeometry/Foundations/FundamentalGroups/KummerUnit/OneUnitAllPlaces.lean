import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G

open B

def CommonUnitAllPlaces : Prop :=
  ∀ (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field k']
    [IsAlgClosed k'] [Field F'] [Algebra k' F'] (l : ℕ), l.Prime →
    PicHyp k F → IsFunField k F → IsFunField k' F' →
    ∀ (b : HPlace k F ≃ HPlace k' F') (R : F → F' → Prop),
      (∀ f : F, f ≠ 0 → ∃ f' : F', f' ≠ 0 ∧ R f f') →
    ∀ u : HPlace k F → (ZMod l)ˣ,
      (∀ (f : F) (f' : F') (x : HPlace k F) (m m' : ℤ), R f f' → HasOrderAtValuationSubring x.1 f m →
        HasOrderAtValuationSubring (b x).1 f' m' → (m' : ZMod l) = (u x : ZMod l) * m) →
      ∀ x y : HPlace k F, u x = u y

theorem localUnitsAgree_div (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hC : PicHyp k F) (hF : IsFunField k F) (l : ℕ) (hl : l.Prime) (X Y : HPlace k F) :
    ∃ f : F, f ≠ 0 ∧ ∃ G : HDiv k F, IsDivOf k F f G ∧
      ∀ Z : HPlace k F, (G Z : ZMod l) =
        (((Finsupp.single X (1 : ℤ) - Finsupp.single Y 1 : HDiv k F) Z : ℤ) : ZMod l) := by
  have hdeg1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  have hs : ∀ P : HPlace k F, degHom k F (Finsupp.single P 1) = 1 := fun P => by
    show HDiv.deg _ = _
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp)]
    simp [hdeg1 P]
  have hD0 : (Finsupp.single X (1 : ℤ) - Finsupp.single Y 1) ∈ DegreeZeroDivisors k F := by
    show _ ∈ (degHom k F).ker
    rw [AddMonoidHom.mem_ker, map_sub, hs, hs, sub_self]
  obtain ⟨z, hz⟩ := hC.div l hl.one_lt.le (QuotientAddGroup.mk ⟨_, hD0⟩)
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hz
  obtain ⟨f, hf, hfd⟩ := hz
  refine ⟨f, hf, _, hfd, fun Z => ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul, Finsupp.add_apply,
    Finsupp.neg_apply, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_add, Int.cast_neg, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, neg_zero, zero_add]

theorem localUnitsAgree_holdsF : CommonUnitAllPlaces := by
  intro k F k' F' _ _ _ _ _ _ _ _ l hl hC hF hF' b R hR u hu x y
  by_cases hxy : x = y
  · rw [hxy]
  classical
  have : Fact l.Prime := ⟨hl⟩
  have hB := PadicSections.V.CBaseT_base k F hF
  have hB' := PadicSections.V.CBaseT_base k' F' hF'
  obtain ⟨f, hf, G, hG, hGZ⟩ := localUnitsAgree_div k F hC hF l hl x y
  obtain ⟨f', hf', hR'⟩ := hR f hf
  obtain ⟨D', hD'⟩ := hB'.2.2.1 f' hf'
  have hdp : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have h0 : HDiv.deg D' = 0 := hdp k' F' hF' D' ⟨f', hf', hD'⟩
  have hcong : ∀ z : HPlace k F, (D' (b z) : ZMod l) =
      (u z : ZMod l) * ((if x = z then 1 else 0) - (if y = z then 1 else 0)) := by
    intro z
    obtain ⟨t, ht⟩ := hB.2.1 z
    obtain ⟨t', ht'⟩ := hB'.2.1 (b z)
    have hs1 : HasOrderAtValuationSubring z.1 f (G z) := ⟨t, ht.1, ht.2, hG z t ht⟩
    have hs2 : HasOrderAtValuationSubring (b z).1 f' (D' (b z)) := ⟨t', ht'.1, ht'.2, hD' (b z) t' ht'⟩
    have h := hu f f' z _ _ hR' hs1 hs2
    rw [h, hGZ, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
    push_cast
    split_ifs <;> simp
  have hpt : ∀ P : HPlace k' F', (D' P : ZMod l) =
      (u x : ZMod l) * (if b x = P then 1 else 0) - (u y : ZMod l) * (if b y = P then 1 else 0) := by
    intro P
    obtain ⟨z, rfl⟩ := b.surjective P
    rw [hcong z, b.apply_eq_iff_eq, b.apply_eq_iff_eq]
    by_cases h1 : x = z
    · subst h1
      have hyx : ¬y = x := fun h => hxy h.symm
      simp [hyx]
    · by_cases h2 : y = z
      · subst h2
        simp [h1]
      · simp [h1, h2]
  set S : Finset (HPlace k' F') := D'.support ∪ {b x, b y} with hS
  have hsum : HDiv.deg D' = ∑ P ∈ S, D' P := by
    unfold HDiv.deg
    rw [Finsupp.sum_of_support_subset D' Finset.subset_union_left _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp [hB'.2.2.2.2.2.1 P]
  have hmod : ((HDiv.deg D' : ℤ) : ZMod l) = (u x : ZMod l) - u y := by
    rw [hsum, Int.cast_sum, Finset.sum_congr rfl fun P _ => hpt P, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [hS]
  rw [h0, Int.cast_zero, eq_comm, sub_eq_zero] at hmod
  exact Units.ext hmod

end G
end PadicSections

end
