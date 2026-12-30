import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs04
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction

noncomputable section

namespace PadicSections
namespace G
namespace ValuationExtensionAbove

open HE

theorem exists_valuationSubring_comap_eq₁₄ {A B : Type} [Field A] [Field B] (φ : A →+* B) (P : ValuationSubring A) :
    ∃ Q : ValuationSubring B, Q.comap φ = P := by
  obtain ⟨Q, hQ, hloc⟩ := IsLocalRing.exists_factor_valuationRing (φ.comp P.subtype)
  have key : ∀ x : A, φ x ∈ Q → x ∈ P := by
    intro x hx
    by_contra hxP
    have hx0 : x ≠ 0 := fun h0 => hxP (h0 ▸ P.zero_mem)
    have hinv : x⁻¹ ∈ P := (P.mem_or_inv_mem x).resolve_left hxP
    let y : P := ⟨x⁻¹, hinv⟩
    have hu : IsUnit ((φ.comp P.subtype).codRestrict Q.toSubring hQ y) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨φ x, hx⟩, Subtype.ext ?_⟩
      change φ x⁻¹ * φ x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hy : IsUnit y := hloc.map_nonunit y hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hy
    have hz' : x⁻¹ * (z : A) = 1 := congrArg Subtype.val hz
    have : (z : A) = x := by
      have := congrArg (fun w => x * w) hz'
      simpa [← mul_assoc, mul_inv_cancel₀ hx0] using this
    exact hxP (this ▸ z.2)
  refine ⟨Q, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  exact ⟨key x, fun hx => hQ ⟨x, hx⟩⟩

theorem valuationSubring_mem_of_pow_eq_self {K : Type} [Field K] (v : ValuationSubring K) {x : K} {M : ℕ}
    (hM : 2 ≤ M) (hx : x ^ M = x) : x ∈ v := by
  by_contra hxv
  have h1 : 1 < v.valuation x := by
    rw [← not_le]; exact fun h => hxv ((v.valuation_le_one_iff x).1 h)
  have h2 : v.valuation x ^ M = v.valuation x := by rw [← map_pow, hx]
  have h3 : v.valuation x ^ 1 < v.valuation x ^ M := pow_lt_pow_right₀ h1 (by omega)
  rw [pow_one] at h3
  exact absurd h2 (ne_of_gt h3)

theorem valuationSubring_valuation_eq_one_iff {K : Type} [Field K] (v : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    v.valuation x = 1 ↔ x ∈ v ∧ x⁻¹ ∈ v := by
  rw [← v.valuation_le_one_iff, ← v.valuation_le_one_iff, map_inv₀]
  have h0 : v.valuation x ≠ 0 := by simpa using hx
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem valuation_ringHom_eq_one_of_comap {A B : Type} [Field A] [Field B] (φ : A →+* B) (v : ValuationSubring B)
    {x : A} (hx : x ≠ 0) (h : (v.comap φ).valuation x = 1) : v.valuation (φ x) = 1 := by
  rw [valuationSubring_valuation_eq_one_iff _ hx] at h
  rw [valuationSubring_valuation_eq_one_iff _ ((map_ne_zero φ).2 hx), ← map_inv₀]
  exact ⟨h.1, h.2⟩

variable {K' : Type} [Field K']

theorem finite_valuationSubrings_above (K3 : IntermediateField K' (Cl K')) [FiniteDimensional K' K3]
    (u : ValuationSubring K') : {W : ValuationSubring K3 | W.comap (algebraMap K' K3) = u}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty {W : ValuationSubring K3 | W.comap (algebraMap K' K3) = u} with
    h | ⟨W0, hW0⟩
  · rw [h]; exact Set.finite_empty
  obtain ⟨s0, hs0⟩ := exists_valuationSubring_comap_eq₁₄ (algebraMap K3 (Cl K')) W0
  let R : (K3 →ₐ[K'] Cl K') → ValuationSubring K3 := fun φ => s0.comap φ.toRingHom
  refine (Set.finite_range R).subset ?_
  intro W hW
  obtain ⟨s, hs⟩ := exists_valuationSubring_comap_eq₁₄ (algebraMap K3 (Cl K')) W
  have hb : below s0 = below s := by
    unfold below
    rw [IsScalarTower.algebraMap_eq K' K3 (Cl K'), ← ValuationSubring.comap_comap,
      ← ValuationSubring.comap_comap, hs0, hs]
    exact (show _ = u from hW0).trans (show _ = u from hW).symm
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj s0 s hb
  refine ⟨(g.symm.toAlgHom).comp (IsScalarTower.toAlgHom K' K3 (Cl K')), ?_⟩
  rw [← hs, ← hg]
  ext x
  simp [R, act, ValuationSubring.mem_comap]

theorem comap_val_ne_top (K3 : IntermediateField K' (Cl K')) (w : ValuationSubring (Cl K'))
    (hw : w ≠ ⊤) : w.comap K3.val.toRingHom ≠ ⊤ := by
  intro h
  apply PadicSections.H.LNormA_comap_ne_top (F' := K') w hw
  rw [eq_top_iff]
  intro x _
  have : algebraMap K' K3 x ∈ w.comap K3.val.toRingHom := h ▸ ValuationSubring.mem_top _
  exact this

theorem comap_inclusion_comap_algebraMap {K2 K3 : IntermediateField K' (Cl K')} (hle : K2 ≤ K3)
    (W : ValuationSubring K3) :
    (W.comap (IntermediateField.inclusion hle).toRingHom).comap (algebraMap K' K2) =
      W.comap (algebraMap K' K3) := by
  ext x; rfl

theorem comap_val_comap_inclusion {K2 K3 : IntermediateField K' (Cl K')} (hle : K2 ≤ K3)
    (w : ValuationSubring (Cl K')) :
    (w.comap K3.val.toRingHom).comap (IntermediateField.inclusion hle).toRingHom =
      w.comap K2.val.toRingHom := by
  ext x; rfl

theorem ne_top2 {K2 K3 : IntermediateField K' (Cl K')} (hle : K2 ≤ K3)
    [FiniteDimensional K' K3] (W : ValuationSubring K3) (hW : W ≠ ⊤) :
    W.comap (IntermediateField.inclusion hle).toRingHom ≠ ⊤ := by
  intro h
  apply PadicSections.H.LNormA_comap_ne_top (F' := K') W hW
  rw [← comap_inclusion_comap_algebraMap hle, h]
  ext x; simp

end ValuationExtensionAbove
end G
end PadicSections
