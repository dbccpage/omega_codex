import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.TorsionCardinalityPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.Squeeze

noncomputable section

open Classical

namespace PadicSections.G.ThetaCardinalityCount

open PadicSections.G.ThetaVarieties PadicSections.G.Statements₅ PadicSections.G.ThetaCardinalityPowerBound

theorem card_of (hDv : Dv) (hS3 : S3) : SectionCountCardinality := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT m hm hpm
  have hcl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hUm).1
  obtain ⟨_, hfin, hfl⟩ := hDv p K k Ω hp hUm h T hT m hpm
  have hb : ∀ x : T.TorsionQuotient m, ∃ y ∈ T.Λ, T.IsFixedOverSubfield (k0 K k Ω) ((Quotient.out x : T.TorsionPreimageSubgroup m) + y) := fun x =>
    hT.o6b _ hcl _ (hfl _ (Quotient.out x).2)
  choose y hyL hyF using hb
  let b : T.TorsionQuotient m → T.M := fun x => (Quotient.out x : T.TorsionPreimageSubgroup m) + y x
  have hbm : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x := by
    intro x
    refine ⟨(T.TorsionPreimageSubgroup m).add_mem (Quotient.out x).2 (lam_le T m (hyL x)), ?_⟩
    conv_rhs => rw [← QuotientAddGroup.out_eq' x]
    apply QuotientAddGroup.eq.2
    rw [AddSubgroup.mem_addSubgroupOf]
    have : (↑(-(⟨b x, (T.TorsionPreimageSubgroup m).add_mem (Quotient.out x).2 (lam_le T m (hyL x))⟩ : T.TorsionPreimageSubgroup m) +
        Quotient.out x) : T.M) = -(y x) := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, b]; abel
    rw [this]; exact T.Λ.neg_mem (hyL x)
  obtain ⟨hli, hsp⟩ := hS3 p K k Ω hp hUm h T hT (k0 K k Ω) hcl m 0 hm hpm (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _) b hbm hyF
  have : Fintype (T.TorsionQuotient m) := Fintype.ofFinite _
  rw [smul_zero] at hsp
  unfold dd
  rw [← hsp, finrank_span_eq_card hli, Nat.card_eq_fintype_card]

end PadicSections.G.ThetaCardinalityCount
