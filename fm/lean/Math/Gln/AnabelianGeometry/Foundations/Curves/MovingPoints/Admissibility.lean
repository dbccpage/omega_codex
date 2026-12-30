import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Valuations

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

theorem finite_places_valuation_lt_one₅ [IsAlgClosed k] (hK : IsFunField k K₁) {y : K₁} (hy : y ≠ 0) :
    {P : HPlace k K₁ | P.1.valuation y < 1}.Finite := by
  obtain ⟨D, hD⟩ := fontaineMazurCompatibleSystem₂_div hK hy
  refine D.support.finite_toSet.subset fun P hP => ?_
  have h := (fontaineMazurCompatibleSystem₂_lt_iff hK hD P).1 hP
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  omega

theorem finite_fiber_place_comap [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (φ : F →ₐ[k] K₁)
    (zq : HPlace k K₁ → HPlace k F) (hz : ∀ P, (zq P).1 = P.1.comap φ.toRingHom) (Q : HPlace k F) :
    {P | zq P = Q}.Finite := by
  obtain ⟨u, hu⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF Q
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact Voc_unif_ne_zero Q hu (by simp)
  refine (finite_places_valuation_lt_one₅ hK ((map_ne_zero φ).2 hu0)).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP ⊢
  have h := hu.1
  rw [← hP] at h
  exact (valuation_comap_lt_one_iff₁₅ φ.toRingHom P.1 (zq P).1 (hz P) u).1 h

theorem finite_coincidences_place_comap_of_ne [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (φ ψ : F →ₐ[k] K₁)
    (zq zr : HPlace k K₁ → HPlace k F) (hz : ∀ P, (zq P).1 = P.1.comap φ.toRingHom)
    (hr : ∀ P, (zr P).1 = P.1.comap ψ.toRingHom) (P₀ : HPlace k K₁) (h0 : zq P₀ ≠ zr P₀) :
    {P | zq P = zr P}.Finite := by
  have hne : φ ≠ ψ := by
    rintro rfl
    exact h0 (Subtype.ext (by rw [hz, hr]))
  obtain ⟨h, hh⟩ : ∃ h, φ h ≠ ψ h := by
    by_contra hc
    push Not at hc
    exact hne (AlgHom.ext hc)
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hh
  have hx : φ h - ψ h ≠ 0 := sub_ne_zero.2 hh
  have hx' : φ h⁻¹ - ψ h⁻¹ ≠ 0 := by
    refine sub_ne_zero.2 ?_
    rw [map_inv₀, map_inv₀]
    exact fun e => hh (inv_injective e)
  refine ((finite_places_valuation_lt_one₅ hK hx).union (finite_places_valuation_lt_one₅ hK hx')).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  have key : ∀ w : F, (zq P).1.valuation w < 1 → P.1.valuation (φ w - ψ w) < 1 := by
    intro w hw
    have h1 := (valuation_comap_lt_one_iff₁₅ φ.toRingHom P.1 (zq P).1 (hz P) w).1 hw
    have h2 := (valuation_comap_lt_one_iff₁₅ ψ.toRingHom P.1 (zr P).1 (hr P) w).1 (hP ▸ hw)
    have he : φ w - ψ w = φ.toRingHom w - ψ.toRingHom w := rfl
    rw [he]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  by_cases hm : h ∈ (zq P).1
  · left
    have hv := fontaineMazurCompatibleSystem₂_value hF hm
    have := key _ hv
    simp only [map_sub, AlgHom.commutes, sub_sub_sub_cancel_right] at this
    exact this
  · right
    have hv : (zq P).1.valuation h⁻¹ < 1 := by
      rw [valuation_lt_one_iff_inv_notMem₉ _ (inv_ne_zero hh0), inv_inv]
      exact hm
    exact key _ hv

theorem finite_not_admissible_movingPoints [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) {N : ℕ}
    (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F)
    (hzP : ∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom) (G : HDiv k F) (t : F)
    (hS : {Q : HPlace k F | ¬ ∃ c : k, IsUnif Q (t - algebraMap k F c)}.Finite)
    (P₀ : HPlace k K₁) (hinj : Function.Injective (fun j => zP j P₀)) :
    {P | ¬ IsAdmissibleMovingPlace zP G t P}.Finite := by
  have h1 : (⋃ i : Fin N, ⋃ j : Fin N, {P | i ≠ j ∧ zP i P = zP j P}).Finite := by
    refine Set.finite_iUnion fun i => Set.finite_iUnion fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · refine (finite_coincidences_place_comap_of_ne hF hK (z i) (z j) (zP i) (zP j) (hzP i) (hzP j) P₀
        (fun e => hij (hinj e))).subset fun P hP => hP.2
  have h2 : (⋃ j : Fin N, ⋃ Q ∈ (G.support : Set (HPlace k F)), {P | zP j P = Q}).Finite :=
    Set.finite_iUnion fun j => Set.Finite.biUnion G.support.finite_toSet fun Q _ =>
      finite_fiber_place_comap hF hK (z j) (zP j) (hzP j) Q
  have h3 : (⋃ j : Fin N, (fun P => zP j P) ⁻¹'
      {Q : HPlace k F | ¬ ∃ c : k, IsUnif Q (t - algebraMap k F c)}).Finite :=
    Set.finite_iUnion fun j => hS.preimage' fun Q _ => finite_fiber_place_comap hF hK (z j) (zP j) (hzP j) Q
  refine ((h1.union h2).union h3).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, IsAdmissibleMovingPlace, not_and_or] at hP
  rcases hP with hP | hP | hP
  · left; left
    simp only [Function.Injective, not_forall] at hP
    obtain ⟨i, j, he, hij⟩ := hP
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨hij, he⟩⟩⟩
  · left; right
    push Not at hP
    obtain ⟨j, hj⟩ := hP
    refine Set.mem_iUnion.2 ⟨j, Set.mem_biUnion (x := zP j P) ?_ rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff]; exact hj
  · right
    push Not at hP
    obtain ⟨j, hj⟩ := hP
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists]
    exact hj

end G
end PadicSections
end
