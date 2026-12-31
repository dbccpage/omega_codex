import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.DivisorValues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Representatives

universe u

namespace PadicSections
namespace K

open B V

section W

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem ClPairW1_second [IsAlgClosed k] (hF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (hD1 : ∀ V : HPlace k F, V.deg = 1)
    (hC : ∀ f : F, IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c) (N : ℕ)
    {D D₁ D₂ : DegreeZeroDivisors k F} {f f₁ f₂ : F} (hf : f ≠ 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hfD : IsDivOf k F f (N • (D : HDiv k F))) (hf₁D : IsDivOf k F f₁ (N • (D₁ : HDiv k F)))
    (hf₂D : IsDivOf k F f₂ (N • (D₂ : HDiv k F)))
    (h₁ : Disjoint (D : HDiv k F).support (D₁ : HDiv k F).support)
    (h₂ : Disjoint (D : HDiv k F).support (D₂ : HDiv k F).support)
    (hcl : DegreeZeroClass D₁ = DegreeZeroClass D₂) :
    ValueProdOnDivisor f (D₁ : HDiv k F) / ValueProdOnDivisor f₁ (D : HDiv k F) =
      ValueProdOnDivisor f (D₂ : HDiv k F) / ValueProdOnDivisor f₂ (D : HDiv k F) := by
  classical
  have hD0 : HDiv.deg (D : HDiv k F) = 0 := (AddMonoidHom.mem_ker (f := degHom k F)).1 D.2
  have hpr := QuotientAddGroup.eq.1 hcl
  rw [AddSubgroup.mem_addSubgroupOf] at hpr
  obtain ⟨g, hg, hgG⟩ := hpr
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hgG
  have hGs : Disjoint (D : HDiv k F).support (-(D₁ : HDiv k F) + (D₂ : HDiv k F)).support := by
    refine Finset.disjoint_of_subset_right Finsupp.support_add ?_
    rw [Finsupp.support_neg]
    exact Finset.disjoint_union_right.2 ⟨h₁, h₂⟩
  have hu : IsDivOf k F (f₂ / (f₁ * g ^ N)) 0 := by
    have := isDivOf_div_sub₄ hf₂D (isDivOf_mul_add₄ hf₁D (isDivOf_pow_nsmul₁₂ hgG N))
    convert this using 1
    rw [smul_add, smul_neg]; abel
  obtain ⟨c, hc⟩ := hC _ hu
  have hden : f₁ * g ^ N ≠ 0 := mul_ne_zero hf₁ (pow_ne_zero _ hg)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, div_eq_zero_iff] at hc
    exact hc.elim hf₂ hden
  have hf₂e : f₂ = algebraMap k F c * (f₁ * g ^ N) := by
    rw [← hc, div_mul_cancel₀ _ hden]
  have hvf₁ : ∀ V ∈ (D : HDiv k F).support, V.1.valuation f₁ = 1 :=
    ClPairV3_v1 hU hf₁D (Finset.disjoint_of_subset_left Finsupp.support_smul h₁.symm)
  have hvg : ∀ V ∈ (D : HDiv k F).support, V.1.valuation g = 1 := ClPairV3_v1 hU hgG hGs.symm
  have hvgN : ∀ V ∈ (D : HDiv k F).support, V.1.valuation (g ^ N) = 1 := fun V hV => by
    rw [map_pow, hvg V hV, one_pow]
  have hvc : ∀ V ∈ (D : HDiv k F).support, V.1.valuation (algebraMap k F c) = 1 :=
    fun V _ => place_valuation_nonzero_const V hc0
  have hvfg : ∀ V ∈ (D : HDiv k F).support, V.1.valuation (f₁ * g ^ N) = 1 := fun V hV => by
    rw [map_mul, hvf₁ V hV, hvgN V hV, one_mul]
  have hP₂ : ValueProdOnDivisor f₂ (D : HDiv k F) = ValueProdOnDivisor f₁ (D : HDiv k F) * ValueProdOnDivisor g (D : HDiv k F) ^ N := by
    rw [hf₂e, ClPairV1_mul hD1 hvc hvfg, ClPairV1_const hD1 hc0 hD0, one_mul,
      ClPairV1_mul hD1 hvf₁ hvgN, ClPairV1_pow hD1 hvg]
  have hD₂ : (D₂ : HDiv k F) = (D₁ : HDiv k F) + (-(D₁ : HDiv k F) + (D₂ : HDiv k F)) := by abel
  have hwr : ValueProdOnDivisor f (-(D₁ : HDiv k F) + (D₂ : HDiv k F)) = ValueProdOnDivisor g (D : HDiv k F) ^ N := by
    rw [divisorValue_weil_reciprocity₂ hF hWR hU hD1 hf hg hfD hgG
      (Finset.disjoint_of_subset_left Finsupp.support_smul hGs), valueProdOnDivisor_nsmul]
  rw [hD₂, valueProdOnDivisor_add, hwr, hP₂, mul_div_mul_right _ _ (pow_ne_zero _ (valueProdOnDivisor_ne_zero g _))]

theorem ClPairW2_wd [IsAlgClosed k] (hF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hMove : DivisorMovingLemma₂.{u}) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hD1 : ∀ V : HPlace k F, V.deg = 1)
    (hC : ∀ f : F, IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c) (N : ℕ) :
    WeilPairingWellDefined k F N := by
  classical
  rintro x y z z' ⟨D₁, D₁', f₁, f₁', hf₁, hf₁', hf₁D, hf₁'D, hdis₁, rfl, rfl, rfl⟩
    ⟨D₂, D₂', f₂, f₂', hf₂, hf₂', hf₂D, hf₂'D, hdis₂, hx, hy, rfl⟩
  have hy0 : N • DegreeZeroClass D₁' = 0 := by
    show N • (QuotientAddGroup.mk D₁' : PicardZero k F) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨f₁', hf₁', ?_⟩
    simpa using hf₁'D
  obtain ⟨D₃, f₃, hf₃, hf₃D, hcl₃, hdis₃⟩ := ClPairE_move hF hWR hMove hD1 hy0
    ((D₁ : HDiv k F).support ∪ (D₂ : HDiv k F).support)
  have h31 : Disjoint (D₁ : HDiv k F).support (D₃ : HDiv k F).support :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hdis₃
  have h32 : Disjoint (D₂ : HDiv k F).support (D₃ : HDiv k F).support :=
    Finset.disjoint_of_subset_left Finset.subset_union_right hdis₃
  have e1 := ClPairW1_second hF hWR hU hD1 hC N hf₁ hf₁' hf₃ hf₁D hf₁'D hf₃D hdis₁ h31 hcl₃.symm
  have e2 := ClPairW1_second hF hWR hU hD1 hC N hf₃ hf₁ hf₂ hf₃D hf₁D hf₂D h31.symm h32.symm hx.symm
  have e3 := ClPairW1_second hF hWR hU hD1 hC N hf₂ hf₃ hf₂' hf₂D hf₃D hf₂'D h32 hdis₂
    (hcl₃.trans hy.symm)
  rw [e1, ← e3, ← inv_div (ValueProdOnDivisor f₃ (D₁ : HDiv k F)) (ValueProdOnDivisor f₁ (D₃ : HDiv k F)), e2, inv_div]

end W

end K
end PadicSections
