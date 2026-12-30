import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.DivisorValues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Representatives

universe u

namespace PadicSections
namespace K

open B V

section P

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem ClPairP1_pow [IsAlgClosed k] (hF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hMove : DivisorMovingLemma₂.{u}) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hD1 : ∀ V : HPlace k F, V.deg = 1) {N : ℕ} (hwd : WeilPairingWellDefined k F N) (x y : PicardZero k F)
    (hx : N • x = 0) (hy : N • y = 0) : ClPair_e N x y ^ N = 1 := by
  obtain ⟨D, f, hf, hfD, rfl⟩ := ClPairE_tors hx
  obtain ⟨D', f', hf', hf'D, rfl, hdis⟩ :=
    ClPairE_move hF hWR hMove hD1 hy (D : HDiv k F).support
  rw [ClPairE_spec hwd ⟨D, D', f, f', hf, hf', hfD, hf'D, hdis, rfl, rfl, rfl⟩, div_pow,
    ← valueProdOnDivisor_nsmul, ← valueProdOnDivisor_nsmul, divisorValue_weil_reciprocity₂ hF hWR hU hD1 hf hf' hfD hf'D
      (Finset.disjoint_of_subset_left Finsupp.support_smul
        (Finset.disjoint_of_subset_right Finsupp.support_smul hdis)),
    div_self (valueProdOnDivisor_ne_zero _ _)]

theorem ClPairP2_add [IsAlgClosed k] (hF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hMove : DivisorMovingLemma₂.{u}) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hD1 : ∀ V : HPlace k F, V.deg = 1) {N : ℕ} (hwd : WeilPairingWellDefined k F N) (x x' y : PicardZero k F)
    (hx : N • x = 0) (hx' : N • x' = 0) (hy : N • y = 0) :
    ClPair_e N (x + x') y = ClPair_e N x y * ClPair_e N x' y := by
  classical
  obtain ⟨D, f, hf, hfD, rfl⟩ := ClPairE_tors hx
  obtain ⟨D₁, f₁, hf₁, hf₁D, rfl⟩ := ClPairE_tors hx'
  obtain ⟨D', f', hf', hf'D, rfl, hdis⟩ := ClPairE_move hF hWR hMove hD1 hy
    ((D : HDiv k F).support ∪ (D₁ : HDiv k F).support)
  have h0 : Disjoint (D : HDiv k F).support (D' : HDiv k F).support :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hdis
  have h1 : Disjoint (D₁ : HDiv k F).support (D' : HDiv k F).support :=
    Finset.disjoint_of_subset_left Finset.subset_union_right hdis
  have hsum : Disjoint ((D + D₁ : DegreeZeroDivisors k F) : HDiv k F).support (D' : HDiv k F).support := by
    refine Finset.disjoint_of_subset_left ?_ hdis
    rw [AddSubgroup.coe_add]
    exact Finsupp.support_add
  have hdiv : IsDivOf k F (f * f₁) (N • ((D + D₁ : DegreeZeroDivisors k F) : HDiv k F)) := by
    rw [AddSubgroup.coe_add, smul_add]
    exact isDivOf_mul_add₄ hfD hf₁D
  rw [ClPairE_spec hwd ⟨D + D₁, D', f * f₁, f', mul_ne_zero hf hf₁, hf', hdiv, hf'D, hsum,
      QuotientAddGroup.mk_add _ D D₁, rfl, rfl⟩,
    ClPairE_spec hwd ⟨D, D', f, f', hf, hf', hfD, hf'D, h0, rfl, rfl, rfl⟩,
    ClPairE_spec hwd ⟨D₁, D', f₁, f', hf₁, hf', hf₁D, hf'D, h1, rfl, rfl, rfl⟩,
    ClPairV1_mul hD1 (ClPairV3_v1 hU hfD (Finset.disjoint_of_subset_left Finsupp.support_smul h0))
      (ClPairV3_v1 hU hf₁D (Finset.disjoint_of_subset_left Finsupp.support_smul h1)),
    AddSubgroup.coe_add, valueProdOnDivisor_add, mul_div_mul_comm]

theorem ClPairP3_skew [IsAlgClosed k] (hF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hMove : DivisorMovingLemma₂.{u}) (hD1 : ∀ V : HPlace k F, V.deg = 1) {N : ℕ}
    (hwd : WeilPairingWellDefined k F N) (x y : PicardZero k F) (hx : N • x = 0) (hy : N • y = 0) :
    ClPair_e N y x = (ClPair_e N x y)⁻¹ := by
  obtain ⟨D, f, hf, hfD, rfl⟩ := ClPairE_tors hx
  obtain ⟨D', f', hf', hf'D, rfl, hdis⟩ :=
    ClPairE_move hF hWR hMove hD1 hy (D : HDiv k F).support
  rw [ClPairE_spec hwd ⟨D, D', f, f', hf, hf', hfD, hf'D, hdis, rfl, rfl, rfl⟩,
    ClPairE_spec hwd ⟨D', D, f', f, hf', hf, hf'D, hfD, hdis.symm, rfl, rfl, rfl⟩, inv_div]

theorem ClPairP4_push [IsAlgClosed k] (hF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hMove : DivisorMovingLemma₂.{u}) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hD1 : ∀ V : HPlace k F, V.deg = 1) {N : ℕ} (hwd : WeilPairingWellDefined k F N)
    (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ k F) (τ : k ≃+* k) (hτ : ActsOnConstantsBy s τ)
    (x y : PicardZero k F) (hx : N • x = 0) (hy : N • y = 0) :
    ClPair_e N (PicardZero.push hd s x) (PicardZero.push hd s y) = τ (ClPair_e N x y) := by
  classical
  obtain ⟨D, f, hf, hfD, rfl⟩ := ClPairE_tors hx
  obtain ⟨D', f', hf', hf'D, rfl, hdis⟩ :=
    ClPairE_move hF hWR hMove hD1 hy (D : HDiv k F).support
  have hpD : ∀ X : DegreeZeroDivisors k F, ((DegreeZeroDivisors.push hd s X : DegreeZeroDivisors k F) : HDiv k F) =
      HDiv.push s (X : HDiv k F) := fun _ => rfl
  have hdivp : ∀ {g : F} {X : DegreeZeroDivisors k F}, IsDivOf k F g (N • (X : HDiv k F)) →
      IsDivOf k F (s.σ g) (N • ((DegreeZeroDivisors.push hd s X : DegreeZeroDivisors k F) : HDiv k F)) := by
    intro g X hg
    have := isDivOf_push₆ s hg
    rwa [map_nsmul] at this
  have hdisp : Disjoint ((DegreeZeroDivisors.push hd s D : DegreeZeroDivisors k F) : HDiv k F).support
      ((DegreeZeroDivisors.push hd s D' : DegreeZeroDivisors k F) : HDiv k F).support := by
    rw [hpD, hpD]
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_support_of_injective (HPlace.push_injective s)]
    exact (Finset.disjoint_image (HPlace.push_injective s)).2 hdis
  have hpc : ∀ X : DegreeZeroDivisors k F, PicardZero.push hd s (DegreeZeroClass X) = DegreeZeroClass (DegreeZeroDivisors.push hd s X) :=
    fun _ => rfl
  rw [hpc, hpc, ClPairE_spec hwd ⟨D, D', f, f', hf, hf', hfD, hf'D, hdis, rfl, rfl, rfl⟩,
    ClPairE_spec hwd ⟨DegreeZeroDivisors.push hd s D, DegreeZeroDivisors.push hd s D', s.σ f, s.σ f', by simpa using hf,
      by simpa using hf', hdivp hfD, hdivp hf'D, hdisp, rfl, rfl, rfl⟩, map_div₀, hpD, hpD,
    ClPairV2_push hD1 s τ hτ (ClPairV3_v1 hU hfD
      (Finset.disjoint_of_subset_left Finsupp.support_smul hdis)),
    ClPairV2_push hD1 s τ hτ (ClPairV3_v1 hU hf'D
      (Finset.disjoint_of_subset_left Finsupp.support_smul hdis.symm))]

end P

end K
end PadicSections
