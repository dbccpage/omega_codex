import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.ConstantFieldCompositum
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G
namespace GeometricGaloisGroup

open PadicSections.B Polynomial ConstantCompositumField

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

theorem adjoin_root_eq_top_over_constantCompositum (ι : K →+* L1) (y : L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤) :
    IntermediateField.adjoin (ConstantFieldCompositum (kk := kk) ι) {y} = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : z ∈ Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) := by
    rw [hgen]; trivial
  have hle : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) ≤
      ((IntermediateField.adjoin (ConstantFieldCompositum (kk := kk) ι) {y}).restrictScalars
        (AlgebraicClosure kk)).toSubalgebra := by
    apply Algebra.adjoin_le
    rintro w (⟨x, rfl⟩ | hw)
    · exact IntermediateField.algebraMap_mem _ (⟨ι x, apply_mem_constantCompositum ι x⟩ : ConstantFieldCompositum (kk := kk) ι)
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact IntermediateField.mem_adjoin_simple_self _ y
  exact hle hz

theorem root_pow_eq_algebraMap_constantCompositum (ι : K →+* L1) (y : L1) (b : K) (d : ℕ) (hy : y ^ d = ι b) :
    y ^ d = algebraMap (ConstantFieldCompositum (kk := kk) ι) L1 (ConstantCompositumEmbedding ι b) := hy

theorem isIntegral_root_over_constantCompositum (ι : K →+* L1) (y : L1) (b : K) (d : ℕ) (hd : 1 ≤ d) (hy : y ^ d = ι b) :
    IsIntegral (ConstantFieldCompositum (kk := kk) ι) y := by
  refine ⟨X ^ d - C (ConstantCompositumEmbedding ι b), monic_X_pow_sub_C _ (by omega), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, ← root_pow_eq_algebraMap_constantCompositum (kk := kk) ι y b d hy, sub_self]

theorem finiteDimensional_over_constantCompositum (ι : K →+* L1) (y : L1) (b : K) (d : ℕ) (hd : 1 ≤ d) (hy : y ^ d = ι b)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤) :
    FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1 := by
  have h1 := IntermediateField.adjoin.finiteDimensional (isIntegral_root_over_constantCompositum (kk := kk) ι y b d hd hy)
  rw [adjoin_root_eq_top_over_constantCompositum (kk := kk) ι y hgen] at h1
  exact (IntermediateField.topEquiv).toLinearEquiv.finiteDimensional

theorem isGalois_over_constantCompositum (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hd0 : ((d : ℕ) : AlgebraicClosure kk) ≠ 0) (hy : y ^ d = ι b)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤) :
    IsGalois (ConstantFieldCompositum (kk := kk) ι) L1 := by
  haveI := finiteDimensional_over_constantCompositum (kk := kk) ι y b d hd hy hgen
  haveI : NeZero ((d : ℕ) : AlgebraicClosure kk) := ⟨hd0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.prim (M := AlgebraicClosure kk) (n := d)
  set L0 := ConstantFieldCompositum (kk := kk) ι
  set b0 : L0 := ConstantCompositumEmbedding ι b
  have hb0 : b0 ≠ 0 := by
    intro h
    apply hb
    have : ι b = 0 := congrArg Subtype.val h
    exact (map_eq_zero ι).1 this
  have hsep : (X ^ d - C b0).Separable := by
    apply separable_X_pow_sub_C b0 _ hb0
    intro h
    apply hd0
    have := congrArg (algebraMap L0 L1) h
    rw [map_natCast, map_zero] at this
    have e : ((d : ℕ) : L1) = algebraMap (AlgebraicClosure kk) L1 d := by rw [map_natCast]
    rw [e] at this
    exact (map_eq_zero_iff _ (algebraMap (AlgebraicClosure kk) L1).injective).1 this
  haveI hsp : IsSplittingField L0 L1 (X ^ d - C b0) := by
    constructor
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (hζ.map_of_injective (algebraMap (AlgebraicClosure kk) L1).injective) (root_pow_eq_algebraMap_constantCompositum (kk := kk) ι y b d hy)
    · rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← adjoin_root_eq_top_over_constantCompositum (kk := kk) ι y hgen,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (isIntegral_root_over_constantCompositum (kk := kk) ι y b d hd hy).isAlgebraic]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff, mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by omega) b0),
        aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, ← root_pow_eq_algebraMap_constantCompositum (kk := kk) ι y b d hy, sub_self]
  exact IsGalois.of_separable_splitting_field hsep

end GeometricGaloisGroup
end G
end PadicSections

namespace PadicSections
namespace G
namespace GeometricGaloisGroup

open PadicSections.B Polynomial ConstantCompositumField

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

def GaloisToKAut (ι : K →+* L1) (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) :
    ConstantPreservingAut₃ (AlgebraicClosure kk) L1 :=
  ⟨σ.toRingEquiv, fun c => ⟨c, by
      change σ (algebraMap _ L1 c) = _
      rw [IsScalarTower.algebraMap_apply (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) L1, σ.commutes]⟩,
    fun c => ⟨c, by
      change σ.symm (algebraMap _ L1 c) = _
      rw [IsScalarTower.algebraMap_apply (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) L1,
        σ.symm.commutes]⟩⟩

theorem galoisToKAut_apply (ι : K →+* L1) (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) (z : L1) :
    (GaloisToKAut ι σ).σ z = σ z := rfl

theorem galoisToKAut_geo (ι : K →+* L1) (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) :
    LFunctionModPrime.IsGeometricAut ι (GaloisToKAut ι σ) := by
  refine ⟨fun x => ?_, fun a => ?_⟩
  · change σ (algebraMap (ConstantFieldCompositum (kk := kk) ι) L1 ⟨ι x, apply_mem_constantCompositum ι x⟩) = _
    rw [σ.commutes]; rfl
  · change σ (algebraMap _ L1 a) = _
    rw [IsScalarTower.algebraMap_apply (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) L1, σ.commutes]

theorem ringHom_ext_of_constants_range_root (ι : K →+* L1) (y : L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤) (f g : L1 →+* L1)
    (hk : ∀ a : AlgebraicClosure kk, f (algebraMap _ L1 a) = g (algebraMap _ L1 a))
    (hι : ∀ x, f (ι x) = g (ι x)) (hy : f y = g y) : f = g := by
  have h : (⊤ : Subalgebra (AlgebraicClosure kk) L1).toSubring ≤ f.eqLocus g := by
    rw [← hgen, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro w (⟨a, rfl⟩ | ⟨x, rfl⟩ | hw)
    · exact hk a
    · exact hι x
    · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact hy
  ext z
  exact h (Algebra.mem_top (R := AlgebraicClosure kk) (x := z))

theorem geoL_fixes_constantCompositum (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (g : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hg : LFunctionModPrime.IsGeometricAut ι g) (z : L1)
    (hz : z ∈ ConstantFieldCompositum (kk := kk) ι) : g.σ z = z := by
  have hz' : z ∈ (ConstantFieldCompositum (kk := kk) ι).toSubalgebra := hz
  rw [constantCompositumField_eq ι hι] at hz'
  change z ∈ (Algebra.adjoin (AlgebraicClosure kk) (Set.range ι)).toSubring at hz'
  rw [Algebra.adjoin_eq_ring_closure] at hz'
  have h : Subring.closure (Set.range (algebraMap (AlgebraicClosure kk) L1) ∪ Set.range ι) ≤
      (g.σ.toRingHom).eqLocus (RingHom.id L1) := by
    rw [Subring.closure_le]
    rintro w (⟨a, rfl⟩ | ⟨x, rfl⟩)
    · exact hg.2 a
    · exact hg.1 x
  exact h hz'

def GeometricAutToGalois (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (g : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hg : LFunctionModPrime.IsGeometricAut ι g) :
    L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1 :=
  AlgEquiv.ofRingEquiv (f := g.σ) (fun x => geoL_fixes_constantCompositum ι hι g hg x.1 x.2)

theorem galoisToKAut_ofGeo (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (g : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hg : LFunctionModPrime.IsGeometricAut ι g) :
    GaloisToKAut ι (GeometricAutToGalois ι hι g hg) = g :=
  PadicSections.V.functionFieldAut_ext₂ (by ext z; rfl)

theorem galoisToKAut_mul (ι : K →+* L1) (σ τ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) (z : L1) :
    (GaloisToKAut ι (σ * τ)).σ z = (GaloisToKAut ι σ).σ ((GaloisToKAut ι τ).σ z) := rfl

theorem galoisToKAut_inv (ι : K →+* L1) (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) :
    GaloisToKAut ι σ⁻¹ = (GaloisToKAut ι σ).inv :=
  PadicSections.V.functionFieldAut_ext₂ (by ext z; rfl)

theorem chL_mul_eq_and_pow_eq_one (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (τ : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hτ : ∀ x, τ.σ (ι x) = ι x) :
    algebraMap _ L1 (LFunctionModPrime.chL y τ) * y = τ.σ y ∧ LFunctionModPrime.chL y τ ^ d = 1 := by
  have hy0 : y ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hy
    exact hb ((map_eq_zero ι).1 hy.symm)
  set z := τ.σ y / y with hz
  have hzd : z ^ d = 1 := by
    rw [hz, div_pow, ← map_pow, hy, hτ, div_self ((map_ne_zero ι).2 hb)]
  have halg : IsAlgebraic (AlgebraicClosure kk) z := by
    refine ⟨X ^ d - C 1, X_pow_sub_C_ne_zero (by omega) 1, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C, map_one, hzd, sub_self]
  obtain ⟨a, ha⟩ := hF.2.2 z halg
  have hex : ∃ a : AlgebraicClosure kk, algebraMap _ L1 a * y = τ.σ y :=
    ⟨a, by rw [ha, hz, div_mul_cancel₀ _ hy0]⟩
  have hspec : algebraMap _ L1 (LFunctionModPrime.chL y τ) * y = τ.σ y := by
    unfold LFunctionModPrime.chL; rw [dif_pos hex]; exact Classical.choose_spec hex
  refine ⟨hspec, ?_⟩
  apply (algebraMap (AlgebraicClosure kk) L1).injective
  have : algebraMap _ L1 (LFunctionModPrime.chL y τ) = z := by
    rw [hz, ← hspec, mul_div_cancel_right₀ _ hy0]
  rw [map_pow, this, hzd, map_one]

theorem chL_eq_of_algebraMap_mul_eq (y : L1) (hy0 : y ≠ 0) (τ : ConstantPreservingAut₃ (AlgebraicClosure kk) L1)
    (a : AlgebraicClosure kk) (h : algebraMap _ L1 a * y = τ.σ y) : LFunctionModPrime.chL y τ = a := by
  have hex : ∃ a : AlgebraicClosure kk, algebraMap _ L1 a * y = τ.σ y := ⟨a, h⟩
  have hspec : algebraMap _ L1 (LFunctionModPrime.chL y τ) * y = τ.σ y := by
    unfold LFunctionModPrime.chL; rw [dif_pos hex]; exact Classical.choose_spec hex
  apply (algebraMap (AlgebraicClosure kk) L1).injective
  exact mul_right_cancel₀ hy0 (hspec.trans h.symm)

end GeometricGaloisGroup
end G
end PadicSections

namespace PadicSections
namespace G
namespace GeometricGaloisGroup

open PadicSections.B Polynomial ConstantCompositumField

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

theorem chL_comp (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (t u : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (ht : ∀ x, t.σ (ι x) = ι x) (hu : ∀ x, u.σ (ι x) = ι x)
    (e : ℕ) (he : ∀ a : AlgebraicClosure kk, t.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ e)
    (hde : ∀ a : AlgebraicClosure kk, a ^ d = 1 → a ^ e = a) :
    LFunctionModPrime.chL y (PadicSections.V.CPDesc_comp t u) = LFunctionModPrime.chL y t * LFunctionModPrime.chL y u := by
  have hy0 : y ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hy
    exact hb ((map_eq_zero ι).1 hy.symm)
  obtain ⟨ht1, -⟩ := chL_mul_eq_and_pow_eq_one ι y b hb d hd hy hF t ht
  obtain ⟨hu1, hu2⟩ := chL_mul_eq_and_pow_eq_one ι y b hb d hd hy hF u hu
  apply chL_eq_of_algebraMap_mul_eq y hy0
  rw [PadicSections.V.CPDesc_comp_apply, ← hu1, map_mul t.σ, he, ← ht1, ← map_pow, hde _ hu2, map_mul]
  ring

theorem commute_apply_of_geoL (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hs : ∀ x, s.σ (ι x) = ι x)
    (e : ℕ) (he : ∀ a : AlgebraicClosure kk, s.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ e)
    (hde : ∀ a : AlgebraicClosure kk, a ^ d = 1 → a ^ e = a)
    (g : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hg : LFunctionModPrime.IsGeometricAut ι g) (z : L1) :
    s.σ (g.σ z) = g.σ (s.σ z) := by
  have := ringHom_ext_of_constants_range_root (kk := kk) ι y hgen (s.σ.toRingHom.comp g.σ.toRingHom)
    (g.σ.toRingHom.comp s.σ.toRingHom) (fun a => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [hg.2, he, ← map_pow, hg.2])
    (fun x => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [hg.1, hs, hg.1])
    (by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      obtain ⟨hg1, hg2⟩ := chL_mul_eq_and_pow_eq_one ι y b hb d hd hy hF g hg.1
      obtain ⟨hs1, -⟩ := chL_mul_eq_and_pow_eq_one ι y b hb d hd hy hF s hs
      have L : s.σ (g.σ y) = algebraMap _ L1 (LFunctionModPrime.chL y g) * algebraMap _ L1 (LFunctionModPrime.chL y s) * y := by
        rw [← hg1, map_mul s.σ, he, ← hs1, ← map_pow, hde _ hg2]; ring
      have R : g.σ (s.σ y) = algebraMap _ L1 (LFunctionModPrime.chL y g) * algebraMap _ L1 (LFunctionModPrime.chL y s) * y := by
        rw [← hs1, map_mul g.σ, hg.2, ← hg1]; ring
      rw [L, R])
  exact congrArg (fun f : L1 →+* L1 => f z) this

end GeometricGaloisGroup
end G
end PadicSections
