import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.NormValue
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.KummerGeneratorNorm

noncomputable section

namespace PadicSections
namespace G
namespace KummerSubcoverDuality

open B V K UnramifiedGaloisCover

theorem ev_holds : CyclicCoverEvaluation := by
  intro k K K₁ _ _ _ _ _ _ _ _ hK hK₁ c1 n ζ hn1 hnk hζ τ hgen hrk D D' f f' y hf0 hf'0 hfD hf'D
    hy hsi M h a hh0 ha0 hhM hnm e he
  classical
  have hn0 : n ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hB := CBaseT_base k K hK
  have hB' := CBaseT_base k K₁ hK₁
  have hU := hB.2.1
  have hU' := hB'.2.1
  have hD1 := hB.2.2.2.2.2.1
  have hD1' := hB'.2.2.2.2.2.1
  have hDP := principalDegreeZeroOfBaseFacts_holds CBaseT_base riemannRoch_algClosed
  obtain ⟨Eh, hEh⟩ := hB'.2.2.1 h hh0
  set S : Finset (HPlace k K) :=
    (D' : HDiv k K).support ∪ (M.support ∪ Eh.support).image c1.res with hS
  obtain ⟨g, G, hg0, hG, hoff⟩ := moving_lemma_curve k K hK (D : HDiv k K) S
  set D1 : HDiv k K := (D : HDiv k K) + G with hyp123
  have hGdeg : HDiv.deg G = 0 := hDP k K hK G ⟨g, hg0, hG⟩
  have hD1deg : HDiv.deg D1 = 0 := by
    have h1 := (degHom k K).map_add (D : HDiv k K) G
    change HDiv.deg _ = HDiv.deg _ + HDiv.deg _ at h1
    rw [hyp123, h1, hGdeg, add_zero]
    exact D.2
  have hD1mem : D1 ∈ DegreeZeroDivisors k K := (AddMonoidHom.mem_ker).2 hD1deg
  set D1' : DegreeZeroDivisors k K := ⟨D1, hD1mem⟩ with hD1'def
  have hcl : DegreeZeroClass D = DegreeZeroClass D1' := by
    show (QuotientAddGroup.mk D : PicardZero k K) = QuotientAddGroup.mk D1'
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg]
    have e1 : -(D : HDiv k K) + ((D1' : DegreeZeroDivisors k K) : HDiv k K) = G := by
      show -(D : HDiv k K) + ((D : HDiv k K) + G) = G
      abel
    rw [e1]
    exact ⟨g, hg0, hG⟩
  have hoffS : ∀ V ∈ S, D1 V = 0 := hoff
  have hoffP : ∀ V, c1.res V ∈ S → c1.pull D1 V = 0 := fun V hV => by
    rw [UnramifiedGaloisCover₂.pull_apply]; exact hoffS _ hV
  set f1 := f * g ^ n with hyp402
  have hf10 : f1 ≠ 0 := mul_ne_zero hf0 (pow_ne_zero _ hg0)
  have hf1D : IsDivOf k K f1 (n • D1) := by
    rw [hyp123, smul_add]; exact isDivOf_mul_add₄ hfD (isDivOf_pow_nsmul₁₂ hG n)
  set y1 := y * algebraMap K K₁ g with hyp528
  have hy1 : y1 ^ n = algebraMap K K₁ f1 := by
    rw [hyp528, hyp402, mul_pow, hy, map_mul, map_pow]
  have hsi1 : τ y1 = algebraMap k K₁ ζ * y1 := by
    rw [hyp528, map_mul, hsi, AlgEquiv.commutes, mul_assoc]
  have hy10 : y1 ≠ 0 := by
    rintro h0
    rw [h0, zero_pow hn0, eq_comm, map_eq_zero] at hy1
    exact hf10 hy1
  have hdivy1 : IsDivOf k K₁ y1 (c1.pull D1) := UnramifiedCoverValues.isDivOf_root_pull hK hK₁ c1 hn0 hf10 hy1 hf1D
  have hEq : Eh = HDiv.push (ConstantPreservingAut₄ (k := k) τ) M - M - c1.pull (D' : HDiv k K) :=
    ClPerfGenA_uniq hU' h _ _ hEh hhM
  have hpullD' : c1.pull (D' : HDiv k K) = HDiv.push (ConstantPreservingAut₄ (k := k) τ) M - M - Eh := by
    rw [hEq]; abel
  have hinS1 : ∀ V ∈ (D' : HDiv k K).support, V ∈ S := fun V hV => Finset.mem_union_left _ hV
  have hinS2 : ∀ Q ∈ M.support, c1.res Q ∈ S := fun Q hQ =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hQ))
  have hinS3 : ∀ Q ∈ Eh.support, c1.res Q ∈ S := fun Q hQ =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hQ))
  have hdisj : Disjoint D1.support (D' : HDiv k K).support := by
    rw [Finset.disjoint_right]
    intro V hV hV1
    exact (Finsupp.mem_support_iff.1 hV1) (hoffS V (hinS1 V hV))
  have hf1u : ∀ V ∈ (D' : HDiv k K).support, V.1.valuation f1 = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_apply_zero hU hf1D (by rw [Finsupp.smul_apply, hoffS V (hinS1 V hV), smul_zero])
  have hf'u : ∀ V ∈ D1.support, V.1.valuation f' = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_apply_zero hU hf'D (by
      rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hdisj hV),
        smul_zero])
  have hpair := he D1' D' f1 f' (ValueProdOnDivisor f1 (D' : HDiv k K)) (ValueProdOnDivisor f' D1) hf10 hf'0 hf1D hf'D
    hdisj (evalOnDivisor_valueProdOnDivisor hD1 hf1u) (evalOnDivisor_valueProdOnDivisor hD1 hf'u)
  have := c1.hfin
  have := c1.hgal
  obtain ⟨cc, hcc0, hnmy⟩ := KummerGeneratorNorm.exists_norm_kummer_generator_eq_mul_pow_card τ hgen hζ0 hsi1
  have hcard : Nat.card (K₁ ≃ₐ[K] K₁) = n := by rw [IsGalois.card_aut_eq_finrank, hrk]
  have hnm1 : algebraMap K K₁ (algebraMap k K cc * f1) = ConjugateProduct K y1 := by
    rw [hnmy, hcard, hy1, map_mul, ← IsScalarTower.algebraMap_apply]
  have hy1u' : ∀ V ∈ (c1.pull (D' : HDiv k K)).support, V.1.valuation y1 = 1 := by
    intro V hV
    apply valuation_eq_one_of_isDivOf_apply_zero hU' hdivy1
    apply hoffP
    apply hinS1
    rw [Finsupp.mem_support_iff, ← UnramifiedGaloisCover₂.pull_apply]
    exact Finsupp.mem_support_iff.1 hV
  have hev1 := NormValueOnDivisor.evN c1 y1 (algebraMap k K cc * f1) (D' : HDiv k K)
    (c1.pull (D' : HDiv k K)) _ (fun P' => UnramifiedGaloisCover₂.pull_apply c1 _ P') hnm1 (evalOnDivisor_valueProdOnDivisor hD1' hy1u')
  have hP1 : ValueProdOnDivisor f1 (D' : HDiv k K) = ValueProdOnDivisor y1 (c1.pull (D' : HDiv k K)) := by
    rw [eq_valueProdOnDivisor_of_evalOnDivisor hev1, ClPairV1_mul hD1 (fun V _ => place_valuation_nonzero_const V hcc0) hf1u,
      ClPairV1_const hD1 hcc0 D'.2, one_mul]
  have hunitOnSupport : ∀ V ∈ M.support, V.1.valuation y1 = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_apply_zero hU' hdivy1 (hoffP V (hinS2 V hV))
  have hpush := KummerGeneratorNorm.pushP hD1' τ hζ0 hsi1 M hunitOnSupport
  have hdisj2 : Disjoint (c1.pull D1).support Eh.support := by
    rw [Finset.disjoint_right]
    intro V hV hV1
    exact (Finsupp.mem_support_iff.1 hV1) (hoffP V (hinS3 V hV))
  have hwr := divisorValue_weil_reciprocity₂ hK₁ weil_reciprocity_algClosed hU' hD1' hy10 hh0 hdivy1 hEh hdisj2
  have hf'ne : algebraMap K K₁ f' ≠ 0 := (map_ne_zero _).2 hf'0
  have hnmh : algebraMap K K₁ (algebraMap k K a / f') = ConjugateProduct K h := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← hnm]
    field_simp
  have hhu : ∀ V ∈ (c1.pull D1).support, V.1.valuation h = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_apply_zero hU' hEh (Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hdisj2 hV))
  have hev2 := NormValueOnDivisor.evN c1 h (algebraMap k K a / f') D1 (c1.pull D1) _
    (fun P' => UnramifiedGaloisCover₂.pull_apply c1 _ P') hnmh (evalOnDivisor_valueProdOnDivisor hD1' hhu)
  have hau : ∀ V ∈ D1.support, V.1.valuation (algebraMap k K a / f') = 1 := fun V hV => by
    rw [map_div₀, place_valuation_nonzero_const V ha0, hf'u V hV, div_one]
  have hfa : f' * (algebraMap k K a / f') = algebraMap k K a := by field_simp
  have hP2 : ValueProdOnDivisor f' D1 * ValueProdOnDivisor h (c1.pull D1) = 1 := by
    rw [eq_valueProdOnDivisor_of_evalOnDivisor hev2, ← ClPairV1_mul hD1 hf'u hau, hfa, ClPairV1_const hD1 ha0 hD1deg]
  have hPh : ValueProdOnDivisor h (c1.pull D1) = (ValueProdOnDivisor f' D1)⁻¹ := eq_inv_of_mul_eq_one_right hP2
  have hPM := valueProdOnDivisor_ne_zero y1 M
  have hPf := valueProdOnDivisor_ne_zero f' D1
  rw [hcl, hpair, hP1, hpullD', valueProdOnDivisor_sub, valueProdOnDivisor_sub, hpush, hwr, hPh]
  field_simp

end KummerSubcoverDuality
end G
end PadicSections
