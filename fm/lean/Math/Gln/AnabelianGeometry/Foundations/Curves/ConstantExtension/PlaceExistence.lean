import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalDataExistence

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial KummerReductionSourceData

theorem false_of_valuation_lt_one_of_mul_eq_one {F : Type} [Field F] (B : ValuationSubring F) (y z : F) (hy : B.valuation y < 1)
    (hz : z ∈ B) (hyz : z * y = 1) : False := by
  have h1 := (B.valuation_le_one_iff z).2 hz
  have h2 := mul_lt_one_of_lt_of_le hy h1
  rw [← map_mul, mul_comm y z, hyz, map_one] at h2
  exact lt_irrefl _ h2

theorem exists_place_over_constant_extension (k K : Type) [Field k] [Field K] [Algebra k K] (F : Type) [Field F]
    [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (h1 : ∀ a : k, ι (algebraMap k K a) = algebraMap (AlgebraicClosure k) F (algebraMap k _ a))
    (v : ValuationSubring K) (hv : v ∈ PlacesOverSubfield (K := K) k) (t θ : K) (P : Polynomial k)
    (hL : PlaceResidueGeneratorData k v t θ P) :
    ∃ V : B.HPlace (AlgebraicClosure k) F, V.1.comap ι = v := by
  classical
  let A : Subring F := v.toSubring.map ι
  have hmemA : ∀ x ∈ v, ι x ∈ A := fun x hx => Subring.mem_map.2 ⟨x, hx, rfl⟩
  let τ : A := ⟨ι t, hmemA t hL.htv⟩
  have hI : Ideal.span {τ} ≠ ⊤ := by
    intro hI
    rw [Ideal.span_singleton_eq_top] at hI
    obtain ⟨⟨b, hb⟩, hbe⟩ := hI.exists_left_inv
    obtain ⟨c, hc, rfl⟩ := Subring.mem_map.1 hb
    have e : ι (c * t) = ι 1 := by rw [map_mul, map_one]; exact congrArg Subtype.val hbe
    exact false_of_valuation_lt_one_of_mul_eq_one v t c hL.ht hc (ι.injective e)
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have htB : B.valuation (ι t) < 1 :=
    (B.mem_nonunits_iff).1 (hIB ⟨τ, Ideal.subset_span rfl, rfl⟩)
  have hAB' : ∀ x ∈ v, ι x ∈ B := fun x hx => hAB (hmemA x hx)
  have hk : ∀ c : k, algebraMap (AlgebraicClosure k) F (algebraMap k _ c) ∈ B.toSubring :=
    fun c => by rw [← h1]; exact hAB' _ (hv.2 c)
  have hkb : ∀ a : AlgebraicClosure k, algebraMap (AlgebraicClosure k) F a ∈ B := by
    intro a
    let hh : k →+* B.toSubring :=
      ((algebraMap (AlgebraicClosure k) F).comp (algebraMap k _)).codRestrict B.toSubring hk
    have hint : IsIntegral B.toSubring (algebraMap (AlgebraicClosure k) F a) :=
      ConstantExtensionClosed.tr_int (algebraMap (AlgebraicClosure k) F) hh (fun c => rfl)
        (Algebra.IsIntegral.isIntegral a)
    exact LocalSubring.mem_of_isMax_of_isIntegral B.isMax_toLocalSubring hint
  have hne : B ≠ ⊤ := by
    intro hB
    have hmem : (ι t)⁻¹ ∈ B := by rw [hB]; exact ValuationSubring.mem_top _
    exact false_of_valuation_lt_one_of_mul_eq_one B (ι t) _ htB hmem (inv_mul_cancel₀ ((map_ne_zero ι).2 hL.ht0))
  refine ⟨⟨B, hkb, hne⟩, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxv
    have hx0 : x ≠ 0 := fun h0 => hxv (h0 ▸ v.zero_mem)
    have hxi : x⁻¹ ∈ v := (v.mem_or_inv_mem x).resolve_left hxv
    have hlt : v.valuation x⁻¹ < 1 := by
      rcases ((v.valuation_le_one_iff _).2 hxi).lt_or_eq with hl | hl
      · exact hl
      · exfalso; apply hxv
        rw [← v.valuation_le_one_iff, ← inv_inv x, map_inv₀, hl, inv_one]
    obtain ⟨b, hb, hbe⟩ := hL.hdiv _ hlt
    have e0 : b * x * t = 1 := by
      calc b * x * t = x * (t * b) := by ring
        _ = x * x⁻¹ := by rw [hbe]
        _ = 1 := mul_inv_cancel₀ hx0
    have e : ι (b * x) * ι t = 1 := by rw [← map_mul, e0, map_one]
    exact false_of_valuation_lt_one_of_mul_eq_one B (ι t) _ htB (by rw [map_mul]; exact B.mul_mem _ _ (hAB' b hb) hx) e
  · intro hx; exact hAB' x hx


theorem exists_place_over_of_root (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) (v : ValuationSubring K)
    (hv : v ∈ PlacesOverSubfield (K := K) k) (t θ : K) (P : Polynomial k) (hL : PlaceResidueGeneratorData k v t θ P)
    (hPi : Irreducible P) (r : AlgebraicClosure k)
    (hr : r ∈ (P.map (algebraMap k (AlgebraicClosure k))).roots) :
    ∃ V : B.HPlace (AlgebraicClosure k) F, V.1.comap ι = v ∧
      V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1 := by
  obtain ⟨V0, hV0⟩ := exists_place_over_constant_extension k K F ι h.1 v hv t θ P hL
  have hF := isFunField_of_isConstantBaseChange k K Q F ι s hK h
  have hθV : ι θ ∈ V0.1 := by
    have : θ ∈ V0.1.comap ι := hV0 ▸ hL.hθv
    exact this
  have hr0 := fontaineMazurCompatibleSystem₂_value hF hθV
  set r0 := PlaceValue V0 (ι θ)
  have hyp476 := mem_roots_of_valuation_sub_lt_one k ι h.1 v θ V0 hV0 hL.hθv P hL.hPm hL.hP r0 hr0
  have hm : ∀ x ∈ (P.map (algebraMap k (AlgebraicClosure k))).roots, P = minpoly k x := by
    intro x hx
    refine minpoly.eq_of_irreducible_of_monic hPi ?_ hL.hPm
    rw [aeval_def, ← eval_map]
    exact ((mem_roots (hL.hPm.map _).ne_zero).1 hx)
  obtain ⟨γ, hγ⟩ := (Normal.minpoly_eq_iff_mem_orbit (AlgebraicClosure k)).1
    ((hm r hr).symm.trans (hm r0 hyp476))
  have hγ' : γ r0 = r := hγ
  let g := ConstantExtensionKAut k K Q F ι s hK h γ
  refine ⟨B.HPlace.push g V0, ?_, ?_⟩
  · ext x
    change g.σ.symm (ι x) ∈ V0.1 ↔ x ∈ v
    rw [constantExtensionKAut_symm_iota]
    rw [← hV0]; rfl
  · have e : g.σ.symm (ι θ - algebraMap (AlgebraicClosure k) F r) =
        ι θ - algebraMap (AlgebraicClosure k) F r0 := by
      rw [map_sub, constantExtensionKAut_symm_iota]
      congr 1
      rw [RingEquiv.symm_apply_eq, ← hγ']
      exact (constantExtensionAut_const k K Q F ι s hK h γ r0).symm
    have := valuation_comap_lt_iff₂ (g.σ.symm : F →+* F) V0.1 (ι θ - algebraMap (AlgebraicClosure k) F r) 1
    rw [map_one, map_one, map_one] at this
    change (V0.1.comap (g.σ.symm : F →+* F)).valuation _ < 1
    rw [this]
    change V0.1.valuation (g.σ.symm (ι θ - algebraMap (AlgebraicClosure k) F r)) < 1
    rw [e]; exact hr0

end ConstantBaseChange
end G
end PadicSections
