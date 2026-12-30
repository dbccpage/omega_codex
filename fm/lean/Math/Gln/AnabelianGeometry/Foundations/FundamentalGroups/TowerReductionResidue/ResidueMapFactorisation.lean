import Mathlib

namespace PadicSections
namespace G

theorem map_coe_mem_of_comap_eq {X Y : Type} [Field X] [Field Y] {C : ValuationSubring X}
    {D : ValuationSubring Y} {j : X →+* Y} (hCD : D.comap j = C) (c : C) : j (c : X) ∈ D := by
  have : (c : X) ∈ D.comap j := hCD ▸ c.2
  exact this

theorem valuation_map_lt_one_of_comap_eq {X Y : Type} [Field X] [Field Y] {C : ValuationSubring X}
    {D : ValuationSubring Y} {j : X →+* Y} (hCD : D.comap j = C) (c : X)
    (hc : C.valuation c < 1) : D.valuation (j c) < 1 := by
  by_contra h
  have hc1 : (c : X) ∈ C := (ValuationSubring.valuation_le_one_iff C c).1 hc.le
  have hD : j c ∈ D := map_coe_mem_of_comap_eq hCD ⟨c, hc1⟩
  have hle : D.valuation (j c) ≤ 1 := (ValuationSubring.valuation_le_one_iff D _).2 hD
  have h1 : D.valuation (j c) = 1 := le_antisymm hle (not_lt.1 h)
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h1
  have hinv : (j c)⁻¹ ∈ D := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  have hinv' : c⁻¹ ∈ C := by
    have : c⁻¹ ∈ D.comap j := by
      show j c⁻¹ ∈ D
      rw [map_inv₀]; exact hinv
    rw [hCD] at this; exact this
  have hv : C.valuation c⁻¹ ≤ 1 := (ValuationSubring.valuation_le_one_iff C _).2 hinv'
  rw [map_inv₀] at hv
  have hpos : C.valuation c ≠ 0 := by simpa using hc0
  have : (1 : _) ≤ C.valuation c := (inv_le_one₀ (zero_lt_iff.2 hpos)).1 hv
  exact absurd hc (not_lt.2 this)

theorem exists_hom_residueField_comp_res {X Y K : Type} [Field X] [Field Y] [Field K] (C : ValuationSubring X)
    (D : ValuationSubring Y) (j : X →+* Y) (hCD : D.comap j = C) (res : C →+* K)
    (hs : Function.Surjective res) (hk : ∀ c : C, res c = 0 ↔ C.valuation (c : X) < 1) :
    ∃ ψ : K →+* IsLocalRing.ResidueField D, ∀ c : C,
      ψ (res c) = IsLocalRing.residue D ⟨j (c : X), map_coe_mem_of_comap_eq hCD c⟩ := by
  let i : C →+* D :=
    { toFun := fun c => ⟨j (c : X), map_coe_mem_of_comap_eq hCD c⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun a b => Subtype.ext (map_mul j (a : X) (b : X))
      map_zero' := Subtype.ext (map_zero j)
      map_add' := fun a b => Subtype.ext (map_add j (a : X) (b : X)) }
  let g : C →+* IsLocalRing.ResidueField D := (IsLocalRing.residue D).comp i
  have hker : ∀ c ∈ RingHom.ker res, g c = 0 := by
    intro c hc
    rw [RingHom.mem_ker, hk] at hc
    show IsLocalRing.residue D (i c) = 0
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact valuation_map_lt_one_of_comap_eq hCD _ hc
  let q := Ideal.Quotient.lift (RingHom.ker res) g hker
  refine ⟨q.comp (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom, fun c => ?_⟩
  have : (RingHom.quotientKerEquivOfSurjective hs).symm (res c) =
      Ideal.Quotient.mk (RingHom.ker res) c := by
    rw [RingEquiv.symm_apply_eq]; rfl
  show q ((RingHom.quotientKerEquivOfSurjective hs).symm (res c)) = _
  rw [this, Ideal.Quotient.lift_mk]
  rfl

end G
end PadicSections
