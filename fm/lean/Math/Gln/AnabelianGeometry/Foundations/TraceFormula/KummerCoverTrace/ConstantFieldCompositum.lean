import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.KummerCoverData

noncomputable section

namespace PadicSections
namespace G
namespace ConstantCompositumField

open PadicSections.B

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

def ConstantFieldCompositum (ι : K →+* L1) : IntermediateField (AlgebraicClosure kk) L1 :=
  IntermediateField.adjoin (AlgebraicClosure kk) (Set.range ι)

omit [Algebra kk K] in
theorem apply_mem_constantCompositum (ι : K →+* L1) (x : K) : ι x ∈ ConstantFieldCompositum (kk := kk) ι :=
  IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩

def ConstantCompositumEmbedding (ι : K →+* L1) : K →+* ConstantFieldCompositum (kk := kk) ι :=
  ι.codRestrict (ConstantFieldCompositum (kk := kk) ι).toSubfield (apply_mem_constantCompositum ι)

omit [Algebra kk K] in
theorem constantCompositumEmbedding_val (ι : K →+* L1) (x : K) : ((ConstantCompositumEmbedding (kk := kk) ι x : ConstantFieldCompositum (kk := kk) ι) : L1) = ι x := rfl

theorem inv_mem_adjoin_algebraicClosure_range (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (x : L1) (hx : x ∈ Algebra.adjoin (AlgebraicClosure kk) (Set.range ι)) :
    x⁻¹ ∈ Algebra.adjoin (AlgebraicClosure kk) (Set.range ι) := by
  let E : Subfield L1 := ι.fieldRange
  let A' : Subalgebra E L1 := Algebra.adjoin E (Set.range (algebraMap (AlgebraicClosure kk) L1))
  have hcar : ∀ z, z ∈ Algebra.adjoin (AlgebraicClosure kk) (Set.range ι) ↔ z ∈ A' := by
    intro z
    have h1 := congrArg (fun T : Subring L1 => z ∈ T)
      (Algebra.adjoin_eq_ring_closure (R := AlgebraicClosure kk) (Set.range ι))
    have h2 := congrArg (fun T : Subring L1 => z ∈ T)
      (Algebra.adjoin_eq_ring_closure (R := E) (Set.range (algebraMap (AlgebraicClosure kk) L1)))
    change z ∈ (Algebra.adjoin (AlgebraicClosure kk) (Set.range ι)).toSubring ↔ z ∈ A'.toSubring
    rw [h1, h2]
    have : Set.range (algebraMap E L1) = Set.range ι := by
      ext w; constructor
      · rintro ⟨⟨w', hw'⟩, rfl⟩
        obtain ⟨u, rfl⟩ := hw'
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨⟨ι u, ⟨u, rfl⟩⟩, rfl⟩
    rw [this, Set.union_comm]
  have hint : A' ≤ integralClosure E L1 := by
    apply Algebra.adjoin_le
    rintro _ ⟨c, rfl⟩
    obtain ⟨P, hPm, hP⟩ := (Algebra.IsIntegral.isIntegral (R := kk) c)
    refine ⟨P.map ((ι.rangeRestrictField).comp (algebraMap kk K)), hPm.map _, ?_⟩
    · rw [Polynomial.eval₂_map]
      have e : (algebraMap E L1).comp ((ι.rangeRestrictField).comp (algebraMap kk K)) =
          (algebraMap (AlgebraicClosure kk) L1).comp (algebraMap kk (AlgebraicClosure kk)) := by
        ext a
        simp only [RingHom.comp_apply]
        exact hι a
      rw [e, ← Polynomial.hom_eval₂, hP, map_zero]
  have hxA : x ∈ A' := (hcar x).1 hx
  have halg : IsAlgebraic E ((⟨x, hxA⟩ : A') : L1) := (hint hxA).isAlgebraic
  exact (hcar _).2 (A'.inv_mem_of_algebraic halg)

end ConstantCompositumField
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantCompositumField

open PadicSections.B

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

theorem constantCompositumField_eq (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a)) :
    (ConstantFieldCompositum (kk := kk) ι).toSubalgebra = Algebra.adjoin (AlgebraicClosure kk) (Set.range ι) := by
  apply le_antisymm
  · have : ConstantFieldCompositum (kk := kk) ι ≤ (Algebra.adjoin (AlgebraicClosure kk) (Set.range ι)).toIntermediateField
        (inv_mem_adjoin_algebraicClosure_range ι hι) :=
      IntermediateField.adjoin_le_iff.mpr (Algebra.subset_adjoin)
    exact this
  · exact Algebra.adjoin_le (IntermediateField.subset_adjoin _ _)

theorem adjoin_range_eq_top_constantCompositum (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a)) :
    Algebra.adjoin (AlgebraicClosure kk) (Set.range (ConstantCompositumEmbedding (kk := kk) ι)) = ⊤ := by
  apply Subalgebra.map_injective (f := (ConstantFieldCompositum (kk := kk) ι).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, IntermediateField.range_val, constantCompositumField_eq ι hι]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩

theorem map_mem_constantCompositum_of_fixes (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (f : L1 →+* L1) (hk : ∀ c : AlgebraicClosure kk, ∃ c' : AlgebraicClosure kk,
      f (algebraMap (AlgebraicClosure kk) L1 c) = algebraMap (AlgebraicClosure kk) L1 c')
    (hf : ∀ x, f (ι x) = ι x) (z : L1) (hz : z ∈ ConstantFieldCompositum (kk := kk) ι) :
    f z ∈ ConstantFieldCompositum (kk := kk) ι := by
  have hz' : z ∈ (ConstantFieldCompositum (kk := kk) ι).toSubalgebra := hz
  rw [constantCompositumField_eq ι hι] at hz'
  change f z ∈ (ConstantFieldCompositum (kk := kk) ι).toSubalgebra
  rw [constantCompositumField_eq ι hι]
  change z ∈ (Algebra.adjoin (AlgebraicClosure kk) (Set.range ι)).toSubring at hz'
  change f z ∈ (Algebra.adjoin (AlgebraicClosure kk) (Set.range ι)).toSubring
  rw [Algebra.adjoin_eq_ring_closure] at hz' ⊢
  have hle : Subring.closure (Set.range (algebraMap (AlgebraicClosure kk) L1) ∪ Set.range ι) ≤
      (Subring.closure (Set.range (algebraMap (AlgebraicClosure kk) L1) ∪ Set.range ι)).comap f := by
    rw [Subring.closure_le]
    rintro w (⟨c, rfl⟩ | ⟨x, rfl⟩)
    · obtain ⟨c', h⟩ := hk c
      rw [SetLike.mem_coe, Subring.mem_comap, h]
      exact Subring.subset_closure (Or.inl ⟨c', rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap, hf]
      exact Subring.subset_closure (Or.inr ⟨x, rfl⟩)
  exact hle hz'

def ConstantCompositumRestrict (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (t : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (ht : ∀ x, t.σ (ι x) = ι x) :
    ConstantPreservingAut₃ (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) where
  σ :=
    { toFun := fun z => ⟨t.σ z, map_mem_constantCompositum_of_fixes ι hι t.σ.toRingHom t.keep ht z z.2⟩
      invFun := fun z => ⟨t.σ.symm z, map_mem_constantCompositum_of_fixes ι hι t.σ.symm.toRingHom t.keep_symm
        (fun x => by
          change t.σ.symm (ι x) = ι x
          apply t.σ.injective; rw [RingEquiv.apply_symm_apply, ht]) z z.2⟩
      left_inv := fun z => Subtype.ext (t.σ.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (t.σ.apply_symm_apply z.1)
      map_mul' := fun a b => Subtype.ext (map_mul t.σ a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add t.σ a.1 b.1) }
  keep := fun c => by
    obtain ⟨c', h⟩ := t.keep c
    exact ⟨c', Subtype.ext h⟩
  keep_symm := fun c => by
    obtain ⟨c', h⟩ := t.keep_symm c
    exact ⟨c', Subtype.ext h⟩

theorem constantCompositumRestrict_apply (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (t : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (ht : ∀ x, t.σ (ι x) = ι x) (z : ConstantFieldCompositum (kk := kk) ι) :
    ((ConstantCompositumRestrict ι hι t ht).σ z : L1) = t.σ z := rfl

theorem isConstantBaseChange_constantCompositum (Q : ℕ) (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (t : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (ht : ∀ x, t.σ (ι x) = ι x)
    (hQ : ∀ a : AlgebraicClosure kk, t.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ Q) :
    ConstantBaseChange.IsConstantBaseChange kk K Q (ConstantFieldCompositum (kk := kk) ι) (ConstantCompositumEmbedding ι) (ConstantCompositumRestrict ι hι t ht) :=
  ⟨fun a => Subtype.ext (hι a), adjoin_range_eq_top_constantCompositum ι hι, fun x => Subtype.ext (ht x),
    fun a => Subtype.ext (hQ a)⟩

end ConstantCompositumField
end G
end PadicSections
