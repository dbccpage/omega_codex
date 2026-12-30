import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionCongruence
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GaussRingUnique
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Symmetry
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Span
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GenusTransport

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem degreeOnePlaceExtension_uniq {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] [Algebra L F]
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    (htop : IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤)
    (Q : HPlace k L) (hQ : Q.deg = 1) (V1 V2 : ValuationSubring F)
    (h1 : ∀ c : Om, algebraMap Om F c ∈ V1) (h2 : ∀ c : Om, algebraMap Om F c ∈ V2)
    (e1 : V1.comap (algebraMap L F) = Q.1) (e2 : V2.comap (algebraMap L F) = Q.1) :
    V1 = V2 := by
  have hkO' : ∀ c : k, algebraMap k L c ∈ Q.1 := Q.2.1
  have hsurj' : ∀ b : IsLocalRing.ResidueField Q.1, ∃ c : k, ∃ h : algebraMap k L c ∈ Q.1,
      IsLocalRing.residue Q.1 ⟨_, h⟩ = b := by
    intro b
    obtain ⟨q, rfl⟩ := IsLocalRing.residue_surjective b
    obtain ⟨c, hcq⟩ := exists_valuation_sub_lt_one_of_deg_eq_one Q hQ q q.2
    refine ⟨c, hkO' c, ?_⟩
    have : IsLocalRing.residue Q.1 (q - ⟨_, hkO' c⟩) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((Q.1.valuation_lt_one_iff _).2 hcq)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  let eQ := ConstantsEquivResidueField (Om := L) (O := Q.1) hkO' hsurj'
  letI : Algebra (IsLocalRing.ResidueField Q.1) Om :=
    ((algebraMap k Om).comp eQ.symm.toRingHom).toAlgebra
  have hres' : ∀ (c : k) (h : algebraMap k L c ∈ Q.1),
      algebraMap (IsLocalRing.ResidueField Q.1) Om (IsLocalRing.residue Q.1 ⟨_, h⟩) =
        algebraMap k Om c := by
    intro c h
    change algebraMap k Om (eQ.symm (IsLocalRing.residue Q.1 ⟨_, h⟩)) = _
    rw [show IsLocalRing.residue Q.1 ⟨_, h⟩ = eQ c from rfl, RingEquiv.symm_apply_apply]
  have hc' : ∀ c : k, algebraMap L F (algebraMap k L c) = algebraMap Om F (algebraMap k Om c) :=
    fun c => (hc c).symm
  obtain ⟨M, red, hO, hLM, hd⟩ :=
    exists_reduction_hom_congruence k L Q.1 hkO' Om hres' hsurj' F hc' (linearIndependent_algebraMap_swap hc hli)
  have hP := isConstantTimesUnitQuotient_of_reduce hsurj' hres' hc' (adjoin_range_eq_top_symm htop) hO hLM
  have key : ∀ V : ValuationSubring F, (∀ c : Om, algebraMap Om F c ∈ V) →
      V.comap (algebraMap L F) = Q.1 → V = GaussValuationSubringOfReduction hO hP := by
    intro V hV e
    have hmem : ∀ a : L, a ∈ Q.1 → algebraMap L F a ∈ V := fun a ha => by
      rw [← e] at ha; exact ha
    have hnot : ∀ a : L, algebraMap L F a ∈ V → a ∈ Q.1 := fun a ha => by
      rw [← e]; exact ha
    have hmax : ∀ o : Q.1, IsLocalRing.residue Q.1 o = 0 →
        V.valuation (algebraMap L F (o : L)) < 1 := by
      intro o ho
      rcases ((V.valuation_le_one_iff _).2 (hmem o o.2)).lt_or_eq with h | h
      · exact h
      exfalso
      have ho0 : (o : L) ≠ 0 := by
        intro h0; rw [h0, map_zero, map_zero] at h; exact zero_ne_one h
      have hinv : algebraMap L F (o : L)⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀, h, inv_one]
      have hoi := hnot _ hinv
      have hu : IsUnit o := isUnit_iff_exists_inv.2 ⟨⟨_, hoi⟩, Subtype.ext (mul_inv_cancel₀ ho0)⟩
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu ho
    have hL1 : ∀ a : Om, a ≠ 0 → V.valuation (algebraMap Om F a) = 1 := by
      intro a ha
      apply (V.valuation_eq_one_iff ⟨_, hV a⟩).1
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hV a⁻¹⟩, Subtype.ext ?_⟩
      change algebraMap Om F a * algebraMap Om F a⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    exact eq_gaussValuationSubring hO hP V (hd V hV hmax) hL1 hmax
  exact (key V1 h1 e1).trans (key V2 h2 e2).symm

end G
end PadicSections
