import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.RamifiedPlaceStatements
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main

noncomputable section

namespace PadicSections
namespace G

open B

private theorem valuation_lt_one_iff_inv_notMem₅ {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, not_le, A.valuation.one_lt_val_iff (inv_ne_zero hx), inv_inv]

private theorem galoisInertiaSet_eq_one_of_algEquiv {L M M' : Type} [Field L] [Field M] [Field M'] [Algebra L M]
    [Algebra L M'] (e : M ≃ₐ[L] M') (w : ValuationSubring M)
    (h : galoisInertiaSet L M' (w.comap (e.symm.toRingEquiv : M' →+* M)) = {1}) : galoisInertiaSet L M w = {1} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨fun a => Iff.rfl, fun a _ => by simp⟩, ?_⟩
  intro σ hσ
  let σ' : M' ≃ₐ[L] M' := (e.symm.trans σ).trans e
  have hs : ∀ y, e.symm (σ' y) = σ (e.symm y) := fun y => by simp [σ']
  have hσ' : σ' ∈ galoisInertiaSet L M' (w.comap (e.symm.toRingEquiv : M' →+* M)) := by
    constructor
    · intro a
      simp only [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, hs]
      exact hσ.1 _
    · intro a ha
      simp only [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv] at ha
      have hv := hσ.2 _ ha
      by_cases hy : σ' a - a = 0
      · rw [hy, map_zero]; exact zero_lt_one
      · have hy' : e.symm (σ' a - a) = σ (e.symm a) - e.symm a := by rw [map_sub, hs]
        have hne : σ (e.symm a) - e.symm a ≠ 0 := by
          rw [← hy']; exact fun h0 => hy (e.symm.injective (by rw [h0, map_zero]))
        rw [valuation_lt_one_iff_inv_notMem₅ _ hy]
        simp only [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, map_inv₀, hy']
        exact (valuation_lt_one_iff_inv_notMem₅ _ hne).1 hv
  rw [h] at hσ'
  have h1 : σ' = 1 := hσ'
  ext x
  have := congrArg (fun τ : M' ≃ₐ[L] M' => e.symm (τ (e x))) h1
  simpa [hs] using this

theorem layerUnramifiedOffCusps_holds : LayerUnramifiedOffCusps := by
  intro hT hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hS N hN V hV
  obtain ⟨w, hwt, hwc, hwi⟩ := hV
  by_contra hVS
  apply hwi
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k₁ p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hbase : twBase k₁ L A l := ⟨‹IsAlgClosed k₁›, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
  haveI := hN.1
  let e := IntermediateField.equivMap N (twT k₁ L A l (Set.range S)).val
  have le_preimage_slice_box : N.map (twT k₁ L A l (Set.range S)).val ≤ twT k₁ L A l (Set.range S) := by
    rintro x ⟨y, -, rfl⟩; exact y.2
  have hEfd : FiniteDimensional L (N.map (twT k₁ L A l (Set.range S)).val) :=
    LinearEquiv.finiteDimensional e.toLinearEquiv
  have hU := ((towerUnramifiedOutside_holds k₁ L A l (Set.range S) hbase).1 _ le_preimage_slice_box hEfd).1
  apply galoisInertiaSet_eq_one_of_algEquiv e w
  apply hU
  · intro h
    refine hwt (top_unique fun x _ => ?_)
    have hx : e x ∈ w.comap (e.symm.toRingEquiv : _ →+* N) := by rw [h]; exact ValuationSubring.mem_top _
    simpa [ValuationSubring.mem_comap] using hx
  · intro c
    have hc := V.2.1 c
    rw [← hwc, ValuationSubring.mem_comap] at hc
    simp only [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    exact hc
  · rintro ⟨V', ⟨i, rfl⟩, he⟩
    apply hVS
    refine ⟨i, Subtype.ext ?_⟩
    rw [← he, ← hwc, ValuationSubring.comap_comap]
    congr 1
    ext x
    simp

end G
end PadicSections
