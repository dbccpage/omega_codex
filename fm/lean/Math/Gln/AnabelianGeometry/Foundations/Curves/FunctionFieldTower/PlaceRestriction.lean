import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic

noncomputable section

namespace PadicSections
namespace G

theorem comap_valuationSubring_eq_top_iff {E L : Type} [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L]
    (V : ValuationSubring L) : V.comap (algebraMap E L) = ⊤ ↔ V = ⊤ := by
  constructor
  · intro h
    refine eq_top_iff.mpr (fun x _ => ?_)
    have hc : ∀ e : E, algebraMap E L e ∈ V.toSubring := fun e => by
      have : e ∈ V.comap (algebraMap E L) := h ▸ ValuationSubring.mem_top e
      exact this
    obtain ⟨p, hp, hpx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral
    let φ : E →+* V := (algebraMap E L).codRestrict V.toSubring hc
    have hI : IsIntegral V x := ⟨p.map φ, hp.map φ, by rw [Polynomial.eval₂_map]; exact hpx⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hI
    exact hy ▸ y.2
  · rintro rfl
    ext x
    simp [ValuationSubring.mem_comap]

theorem exists_valuationSubring_comap_eq₁₃ {E L : Type} [Field E] [Field L] [Algebra E L]
    (W : ValuationSubring E) : ∃ V : ValuationSubring L, V.comap (algebraMap E L) = W := by
  let g : W →+* L := (algebraMap E L).comp W.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨V, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hfx
    by_contra hxW
    have hx0 : x ≠ 0 := by rintro rfl; exact hxW W.zero_mem
    have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
    let y : W := ⟨x⁻¹, hinv⟩
    have hu : IsUnit (g.codRestrict V.toSubring hV y) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap E L x, hfx⟩, Subtype.ext ?_⟩
      show algebraMap E L x⁻¹ * algebraMap E L x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨z, hz⟩ := (isUnit_of_map_unit _ y hu).exists_right_inv
    have hz' : (x⁻¹ : E) * (z : E) = 1 := congrArg Subtype.val hz
    have : (z : E) = x := by
      rw [inv_mul_eq_iff_eq_mul₀ hx0, mul_one] at hz'
      exact hz'
    exact hxW (this ▸ z.2)
  · intro hx
    exact hV ⟨x, hx⟩

theorem tResLeaf : TResLeaf := by
  intro ka K _ _ _ _ l _ H _
  have : Algebra.IsAlgebraic K (M ka K l) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).mpr (Algebra.IsAlgebraic.isAlgebraic _)⟩
  have : Algebra.IsAlgebraic (FixedFieldInfDelta H) (M ka K l) := Algebra.IsAlgebraic.tower_top (K := K) _
  exact ⟨fun V => comap_valuationSubring_eq_top_iff V, fun W => exists_valuationSubring_comap_eq₁₃ W⟩

end G
end PadicSections

end
