import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace ComapValuationInertia

open scoped Topology

theorem val_lt_one_iff {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, not_le,
      Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]

theorem comap_val_lt_one_iff {F F' : Type} [Field F] [Field F'] (φ : F' ≃+* F)
    (A : ValuationSubring F) (x : F') :
    (A.comap (φ : F' →+* F)).valuation x < 1 ↔ A.valuation (φ x) < 1 := by
  rw [val_lt_one_iff, val_lt_one_iff, ValuationSubring.mem_comap]
  simp

theorem proL_map {E E' : Type} [Field E] [Field E'] (H : Subgroup (HE.GK E))
    (f : H →* HE.GK E') (hf : Continuous f) (l : ℕ) (x : H) (hx : HE.IsProLElement l (x : HE.GK E)) :
    HE.IsProLElement l (f x) := by
  intro N hN
  have ho : IsOpen (f ⁻¹' (N : Set (HE.GK E'))) := hN.preimage hf
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 ho
  have h1 : (1 : HE.GK E) ∈ U := by
    have : (1 : H) ∈ f ⁻¹' (N : Set (HE.GK E')) := by simp [N.one_mem]
    rw [← hUe] at this
    exact this
  obtain ⟨L, hL, hLU⟩ := (krullTopology_mem_nhds_one_iff E (HE.Cl E) U).1 (hU.mem_nhds h1)
  have hLo : IsOpen (L.fixingSubgroup : Set (HE.GK E)) := IntermediateField.fixingSubgroup_isOpen L
  obtain ⟨a, ha⟩ := hx L.fixingSubgroup hLo
  refine ⟨a, ?_⟩
  have hmem : x ^ (l ^ a) ∈ f ⁻¹' (N : Set (HE.GK E')) := by
    rw [← hUe]
    show ((x ^ (l ^ a) : H) : HE.GK E) ∈ U
    rw [Subgroup.coe_pow]
    exact hLU ha
  simpa using hmem

end ComapValuationInertia

open ComapValuationInertia in
theorem inertialPairTransport_holds : InertialPairTransport := by
  intro p l _ E _ M K' _ φ Φ hΦ hΦ' hcomp th v hv
  obtain ⟨s, W, hs, hbW, ta, hI, hP, hne, hIW⟩ := hv
  have hgg : Φ (Φ.symm ta) = ta := MulEquiv.apply_symm_apply Φ ta
  have hact : ∀ x : HE.Cl K', φ ((Φ.symm ta) x) = (ta : HE.GK E) (φ x) := by
    intro x; rw [hcomp, hgg]
  refine ⟨s.comap (φ : HE.Cl K' →+* HE.Cl E), W, ?_, hbW, Φ.symm ta, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro htop
    apply hs
    rw [eq_top_iff]
    intro x _
    have : φ.symm x ∈ s.comap (φ : HE.Cl K' →+* HE.Cl E) := by rw [htop]; trivial
    rw [ValuationSubring.mem_comap] at this
    simpa using this
  · intro a
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    show φ ((Φ.symm ta) a) ∈ s ↔ φ a ∈ s
    rw [hact]; exact hI.1 (φ a)
  · intro a ha
    rw [comap_val_lt_one_iff, map_sub, hact]
    exact hI.2 (φ a) ha
  · exact proL_map (E := E) M.fixingSubgroup Φ.symm.toMonoidHom hΦ' l ta hP
  · simpa [hgg] using hne
  · simpa [hgg] using hIW

end G
end PadicSections
