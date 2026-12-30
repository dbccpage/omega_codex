import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.UniquenessUnramified
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.GaloisSubextension
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

theorem cFDenL_holds : FrobeniusMeetsEveryCoset := by
  intro p hp ka K _ _ _ _ _ hK N hN g S
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨L, hfd, hgal, hLN⟩ := exists_finite_isGalois_fixingSubgroup_le N hN
  have hx : ∀ τ : L ≃ₐ[K] L, ∃ x : L, τ ≠ 1 → τ x ≠ x := by
    intro τ
    by_cases h1 : τ = 1
    · exact ⟨0, fun h => absurd h1 h⟩
    · obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x := by
        by_contra hne
        push Not at hne
        exact h1 (AlgEquiv.ext hne)
      exact ⟨x, fun _ => hx⟩
  choose x hx using hx
  let e : (L ≃ₐ[K] L) → L := fun τ => (τ (x τ) - x τ)⁻¹
  let bad : L → Set (B.HPlace ka K) := fun y =>
    ⋃ i : Fin ((minpoly K y).natDegree + 1), {v | (minpoly K y).coeff i ∉ v.1}
  have hbad : ∀ y, (bad y).Finite := fun y =>
    Set.finite_iUnion (fun _ => finite_places_not_mem₄ hK _)
  have hbad' : ∀ y (v : B.HPlace ka K), v ∉ bad y → ∀ n, (minpoly K y).coeff n ∈ v.1 := by
    intro y v hv n
    by_cases hn : n ≤ (minpoly K y).natDegree
    · by_contra h
      exact hv (Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩, h⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hn)]; exact v.1.zero_mem
  set Bd : Set (B.HPlace ka K) := (S : Set (B.HPlace ka K)) ∪
    ⋃ τ : L ≃ₐ[K] L, (bad (x τ) ∪ bad (e τ)) with hBdef
  have hB : Bd.Finite := S.finite_toSet.union (Set.finite_iUnion fun τ => (hbad _).union (hbad _))
  have hB' : (Subtype.val '' Bd : Set (ValuationSubring K)).Finite := hB.image _
  set σ : L ≃ₐ[K] L := g.restrictNormal L with hσdef
  have hC := FunctionFieldChebotarev.weak_chebotarev_holds ka K L hK hfd hgal σ
  obtain ⟨v, ⟨hvt, w, hw, hk, hf⟩, hvB⟩ := (hC.sdiff hB').nonempty
  let x0 : B.HPlace ka K := ⟨v, fun c => algebraMap_finiteField_mem_valuationSubring₃ hp v c, hvt⟩
  have hx0B : x0 ∉ Bd := fun h => hvB ⟨x0, h, rfl⟩
  obtain ⟨W, hmem, hsmall⟩ := exists_valuationSubring_closure_extending L w
  have hbW : HE.below W = v := by
    rw [← hw]
    ext f
    show algebraMap K (HE.Cl K) f ∈ W ↔ algebraMap K L f ∈ w
    rw [hmem]
    rfl
  have hWt : W ≠ ⊤ := by
    rintro rfl
    apply hvt
    rw [← hbW]
    ext f
    simp [HE.below]
  have hfin := finite_residueField_below hK W hWt
  obtain ⟨F, hFk, hFf⟩ := exists_frobenius_algClosure_pow_card W 1
  have hq := congrArg (fun V : ValuationSubring K => Nat.card (IsLocalRing.ResidueField V)) hbW
  simp only [pow_one] at hFf
  set q := Nat.card (IsLocalRing.ResidueField (HE.below W)) with hqdef
  let φ0 : ka →+* HE.below W := (algebraMap ka K).codRestrict (HE.below W)
    (fun c => algebraMap_finite_mem_below W c)
  let φ : ka →+* IsLocalRing.ResidueField (HE.below W) := (IsLocalRing.residue (HE.below W)).comp φ0
  have : CharP (IsLocalRing.ResidueField (HE.below W)) p := charP_of_injective_ringHom φ.injective p
  let _ : Fintype (IsLocalRing.ResidueField (HE.below W)) := Fintype.ofFinite _
  obtain ⟨n, _, hcard⟩ := FiniteField.card (IsLocalRing.ResidueField (HE.below W)) p
  have hqn : q = p ^ (n : ℕ) := by rw [hqdef, Nat.card_eq_fintype_card, hcard]
  set Fr' : L ≃ₐ[K] L := F.restrictNormal L with hFr'def
  have hFr' : ∀ a : L, ((Fr' a : L) : HE.Cl K) = F a := fun a => AlgEquiv.restrictNormal_commutes F L a
  have hFw : ∀ a : L, Fr' a ∈ w ↔ a ∈ w := by
    intro a; rw [hmem, hmem, hFr']; exact hFk _
  have hFv : ∀ a ∈ w, w.valuation (Fr' a - a ^ q) < 1 := by
    intro a ha
    have hm : Fr' a - a ^ q ∈ w := w.sub_mem ((hFw a).mpr ha) (w.pow_mem ha _)
    rw [hsmall _ hm]
    have := hFf _ ((hmem a).mp ha)
    simpa [hFr'] using this
  have hf' : ∀ a ∈ w, w.valuation (σ a - a ^ q) < 1 := by
    intro a ha
    have := hf a ha
    convert this using 4
  have hw' : w.comap (algebraMap K L) = x0.1 := hw
  have hFσ : Fr' = σ := by
    refine frobenius_element_unique_of_unramified L x hx w (fun τ m => ?_) (fun τ m => ?_) σ Fr' q n hqn hk hf' hFw hFv
    · rw [hw']
      exact hbad' _ _ (fun h => hx0B (Or.inr (Set.mem_iUnion.mpr ⟨τ, Or.inl h⟩))) m
    · rw [hw']
      exact hbad' _ _ (fun h => hx0B (Or.inr (Set.mem_iUnion.mpr ⟨τ, Or.inr h⟩))) m
  refine ⟨x0, fun h => hx0B (Or.inl h), F, ⟨W, hbW, hFk, hFf⟩, ?_⟩
  apply hLN
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have h2 := hFr' ⟨y, hy⟩
  rw [hFσ] at h2
  have h3 : ((σ ⟨y, hy⟩ : L) : HE.Cl K) = g y := AlgEquiv.restrictNormal_commutes g L ⟨y, hy⟩
  rw [AlgEquiv.mul_apply, ← h2, h3]
  exact g.symm_apply_apply y

end FunctionFieldLFunctionRoots
end G
end PadicSections
