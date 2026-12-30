import Gln.AnabelianGeometry.PadicSection.Covers.Basic
import Gln.AnabelianGeometry.PadicSection.Basic.Padic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Raynaud
open SectionsAndComplements.FunctionField₂ IsLocalRing Curve
open scoped IntermediateField

theorem eq_of_pow_eq {K : Type} [Field K] {w : ValuationSubring K} {l : ℕ} (hl : (l : K) ∉ w.nonunits)
    {y y' : K} (hy : w.valuation y = 1) (h : y' ^ l = y ^ l) (hc : y' - y ∈ w.nonunits) : y' = y := by
  have hres (a : w) : residue w a = 0 ↔ a.1 ∈ w.nonunits := by
    rw [residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]
  have hyw := w.mem_of_valuation_le_one y hy.le
  lift y' to w using by simpa using add_mem (w.nonunits_subset hc) hyw
  lift y to w using hyw
  have he : residue w y' = residue w y := by rwa [← sub_eq_zero, ← map_sub, hres]
  have hsum := geom_sum₂_mul y' y l
  rw [show y' ^ l = y ^ l from Subtype.ext h, sub_self] at hsum
  refine congrArg _ (sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left fun h0 => ?_))
  have := congrArg (residue w) h0
  simp only [map_sum, map_mul, map_pow, he, geom_sum₂_self, map_zero] at this
  refine mul_ne_zero ?_ (pow_ne_zero _ ?_) this
  · rwa [← map_natCast (residue w), Ne, hres]
  · exact fun h => ((hres y).1 h).ne hy

variable {p l : ℕ} [Fact p.Prime] {X : Curve p} {B : X.Cover} {v : ValuationSubring X.Ω} {y : X.Ω}

theorem exists_character [NeZero l] (y0 : y ≠ 0) (hy : y ^ l ∈ B ⊔ X.geometric) :
    ∃ χ : geometricGroup X B →* Multiplicative (ZMod l), ∀ σ, χ σ = 1 ↔ σ.1 y = y := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω l
  let e := AddChar.zmodChar l hζ.pow_eq_one
  have he {a b} (h : e a * y = e b * y) : a = b :=
    ZMod.val_injective l (hζ.pow_inj a.val_lt b.val_lt (mul_right_cancel₀ y0 h))
  have (σ : geometricGroup X B) : ∃ a, σ.1 y = e a * y := by
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ.1 y / y) (by
      rw [div_pow, ← map_pow, mem_iff_forall_fixed.1 hy _ σ.2, div_self (pow_ne_zero _ y0)])
    exact ⟨i, by rw [AddChar.zmodChar_apply', hi, div_mul_cancel₀ _ y0]⟩
  choose a ha using this
  refine ⟨.mk' (fun σ => .ofAdd (a σ)) fun σ τ => congrArg Multiplicative.ofAdd (he (b := a σ + a τ) ?_),
    fun σ => ?_⟩
  · have : σ.1 (e (a τ)) = e (a τ) := mem_fixingSubgroup_geometric.1 (mem_geometricGroup.1 σ.2).2 _
      ((isAlgebraic_of_pow_eq_one (NeZero.ne l) hζ.pow_eq_one).pow _)
    rw [← ha, Subgroup.coe_mul, AlgEquiv.mul_apply, ha, map_mul, ha, this, e.map_add_eq_mul]
    ring
  · rw [MonoidHom.mk'_apply, ofAdd_eq_one, ha]
    exact ⟨fun h => by simp [h], fun h => he (by simpa using h)⟩

variable (B v l y) in
structure IsTameRoot : Prop where
  not_dvd : ¬ p ∣ l
  valuation : v.valuation y = 1
  pow_mem : y ^ l ∈ B ⊔ X.geometric
  mem : y ∈ X.universalCover

namespace IsTameRoot

theorem apply_eq (h : IsTameRoot l B v y) (hv : X.IsPadic v) {σ : X.Galois} (hσ : σ ∈ geometricGroup X B)
    (hc : σ y - y ∈ v.nonunits) : σ y = y :=
  eq_of_pow_eq (mt hv.natCast_mem_nonunits.1 h.not_dvd) h.valuation
    (by rw [← map_pow, mem_iff_forall_fixed.1 h.pow_mem _ hσ]) hc

theorem exists_character (h : IsTameRoot l B v y) (hv : X.IsPadic v) :
    ∃ χ : geometricGroup X B →* Multiplicative (ZMod l), (∀ σ, χ σ = 1 ↔ σ.1 y = y) ∧
      IsUnramified v χ := by
  have : NeZero l := ⟨fun h0 => h.not_dvd (h0 ▸ dvd_zero p)⟩
  obtain ⟨χ, hχ⟩ := Raynaud.exists_character (fun h0 => by simpa [h0] using h.valuation) h.pow_mem
  exact ⟨χ, hχ, ⟨X.F⟮y⟯, isEtale_adjoin (Set.finite_singleton y) (Set.singleton_subset_iff.2 h.mem),
    fun σ hσ => (hχ σ).2 (mem_fixingSubgroup_adjoin.1 hσ y rfl)⟩, fun σ hσ =>
    (hχ σ).2 (h.apply_eq hv σ.2 (hσ.2 y (v.mem_of_valuation_le_one y h.valuation.le)))⟩

end IsTameRoot
end MainClauses.AnabelianReciprocity.PadicSection.Covers.Raynaud
