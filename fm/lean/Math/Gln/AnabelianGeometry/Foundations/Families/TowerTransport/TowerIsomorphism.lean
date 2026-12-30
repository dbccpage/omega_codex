import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.TowerTransport.ImageField

noncomputable section

namespace PadicSections
namespace G
namespace TowerImageFieldTransport

open B

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']

section Pred

variable (τk : k ≃+* k') (τL : L ≃+* L') (τA : A ≃+* A')
    (hk : ∀ c, τL (algebraMap k L c) = algebraMap k' L' (τk c))
    (hA : ∀ x, τA (algebraMap L A x) = algebraMap L' A' (τL x))

def imageFieldConjAut (E : IntermediateField L A) (σ' : imF τL τA hA E ≃ₐ[L'] imF τL τA hA E) : E ≃ₐ[L] E :=
  AlgEquiv.ofRingEquiv (f := (eE τL τA hA E).trans (σ'.toRingEquiv.trans (eE τL τA hA E).symm))
    (fun z => by
      simp only [RingEquiv.trans_apply, imageFieldEquiv_algebraMap, AlgEquiv.coe_ringEquiv,
        AlgEquiv.commutes, eE_symm_algebraMap, RingEquiv.symm_apply_apply])

theorem imageFieldConjAut_apply (E : IntermediateField L A) (σ' : imF τL τA hA E ≃ₐ[L'] imF τL τA hA E) (x : E) :
    eE τL τA hA E (imageFieldConjAut τL τA hA E σ' x) = σ' (eE τL τA hA E x) := by
  simp [imageFieldConjAut]

variable {τL τA hA} in
theorem galoisInertiaSet_trivial_of_comap (E : IntermediateField L A) (W' : ValuationSubring (imF τL τA hA E))
    (hI : galoisInertiaSet L E (W'.comap (eE τL τA hA E : E →+* imF τL τA hA E)) = {1}) :
    galoisInertiaSet L' (imF τL τA hA E) W' = {1} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨fun a => Iff.rfl, fun a _ => by simp⟩, ?_⟩
  intro σ' hσ'
  have hmem : imageFieldConjAut τL τA hA E σ' ∈ galoisInertiaSet L E (W'.comap (eE τL τA hA E : E →+* imF τL τA hA E)) := by
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
      change eE τL τA hA E (imageFieldConjAut τL τA hA E σ' a) ∈ W' ↔ eE τL τA hA E a ∈ W'
      rw [imageFieldConjAut_apply]
      exact hσ'.1 _
    · rw [ValuationComapStrict.comap_lt_one]
      change W'.valuation (eE τL τA hA E (imageFieldConjAut τL τA hA E σ' a - a)) < 1
      rw [map_sub, imageFieldConjAut_apply]
      exact hσ'.2 _ (ValuationSubring.mem_comap.1 ha)
  rw [hI] at hmem
  have h1 : imageFieldConjAut τL τA hA E σ' = 1 := hmem
  ext y
  have := congrArg (fun f : E ≃ₐ[L] E => eE τL τA hA E (f ((eE τL τA hA E).symm y))) h1
  simp only [imageFieldConjAut_apply, RingEquiv.apply_symm_apply, AlgEquiv.one_apply] at this
  simp [this]

def IsTowerLayerField (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (E : IntermediateField L A) : Prop :=
  FiniteDimensional L E ∧ IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E

include hk in
theorem pred_imp (l : ℕ) (S : Set (HPlace k L)) (S' : Set (HPlace k' L'))
    (hS : ∀ V : ValuationSubring L, (∃ P ∈ S, P.1 = V) →
      ∃ P' ∈ S', P'.1 = V.comap (τL.symm : L' →+* L))
    (E : IntermediateField L A) (hE : IsTowerLayerField k L A l S E) :
    IsTowerLayerField k' L' A' l S' (imF τL τA hA E) := by
  obtain ⟨hfd, hgal, ⟨a, ha⟩, hun⟩ := hE
  have hc := algebraMap_comp_eq_eE_comp τL τA hA E
  refine ⟨Module.Finite.of_equiv_equiv τL (eE τL τA hA E) hc,
    IsGalois.of_equiv_equiv (f := τL) (g := eE τL τA hA E) hc, ⟨a, ?_⟩, ?_⟩
  · rw [← ha]
    exact (Algebra.finrank_eq_of_equiv_equiv τL (eE τL τA hA E) hc).symm
  · intro W' hW' hc' hno
    apply galoisInertiaSet_trivial_of_comap
    refine hun _ (ValuationComapStrict.comap_ne_top W' (eE τL τA hA E) hW') (fun c => ?_) ?_
    · rw [ValuationSubring.mem_comap]
      change eE τL τA hA E (algebraMap L E (algebraMap k L c)) ∈ W'
      rw [imageFieldEquiv_algebraMap, hk]
      exact hc' _
    · rintro ⟨V, hV, hWV⟩
      apply hno
      obtain ⟨P', hP', hP'V⟩ := hS V.1 ⟨V, hV, rfl⟩
      refine ⟨P', hP', ?_⟩
      rw [hP'V, ← hWV]
      ext y
      simp only [ValuationSubring.mem_comap]
      change _ ↔ eE τL τA hA E (algebraMap L E (τL.symm y)) ∈ W'
      rw [imageFieldEquiv_algebraMap, RingEquiv.apply_symm_apply]

end Pred

section Eq

variable (τk : k ≃+* k') (τL : L ≃+* L') (τA : A ≃+* A')
    (hk : ∀ c, τL (algebraMap k L c) = algebraMap k' L' (τk c))
    (hA : ∀ x, τA (algebraMap L A x) = algebraMap L' A' (τL x))

include hk in
theorem symm_algebraMap_constants_compat : ∀ c, τL.symm (algebraMap k' L' c) = algebraMap k L (τk.symm c) := by
  intro c
  apply τL.injective
  simp [hk]

include hk in
theorem tower_eq_imageField (l : ℕ) (S : Set (HPlace k L)) (S' : Set (HPlace k' L'))
    (hS : ∀ V : ValuationSubring L, (∃ P ∈ S, P.1 = V) →
      ∃ P' ∈ S', P'.1 = V.comap (τL.symm : L' →+* L))
    (hS' : ∀ V : ValuationSubring L', (∃ P ∈ S', P.1 = V) →
      ∃ P' ∈ S, P'.1 = V.comap (τL : L →+* L')) :
    twT k' L' A' l S' = imF τL τA hA (twT k L A l S) := by
  have hS'' : ∀ V : ValuationSubring L', (∃ P ∈ S', P.1 = V) →
      ∃ P' ∈ S, P'.1 = V.comap (τL.symm.symm : L →+* L') := by
    simpa using hS'
  unfold twT
  change _ = imageFieldOrderIso τL τA hA (⨆ E : {E : IntermediateField L A // IsTowerLayerField k L A l S E}, E.1)
  rw [OrderIso.map_iSup]
  apply le_antisymm
  · refine iSup_le fun E' => ?_
    have hP : IsTowerLayerField k L A l S (imF τL.symm τA.symm (symm_algebraMap_compat τL τA hA) E'.1) :=
      pred_imp τk.symm τL.symm τA.symm (symm_algebraMap_constants_compat τk τL hk) (symm_algebraMap_compat τL τA hA) l S' S hS'' E'.1 E'.2
    refine le_iSup_of_le ⟨_, hP⟩ ?_
    change E'.1 ≤ imF τL τA hA (imF τL.symm τA.symm (symm_algebraMap_compat τL τA hA) E'.1)
    rw [imageField_imageField_symm]
  · refine iSup_le fun E => le_iSup_of_le ⟨imF τL τA hA E.1, pred_imp τk τL τA hk hA l S S' hS E.1 E.2⟩ ?_
    exact le_rfl

include hk hA in
theorem exists_tower_ringEquiv (l : ℕ) (S : Set (HPlace k L)) (S' : Set (HPlace k' L'))
    (hS : ∀ V : ValuationSubring L, (∃ P ∈ S, P.1 = V) →
      ∃ P' ∈ S', P'.1 = V.comap (τL.symm : L' →+* L))
    (hS' : ∀ V : ValuationSubring L', (∃ P ∈ S', P.1 = V) →
      ∃ P' ∈ S, P'.1 = V.comap (τL : L →+* L')) :
    ∃ e : twT k L A l S ≃+* twT k' L' A' l S', ∀ x, (e x : A') = τA x :=
  ⟨(eE τL τA hA _).trans
    (IntermediateField.equivOfEq (tower_eq_imageField τk τL τA hk hA l S S' hS hS').symm).toRingEquiv,
    fun _ => rfl⟩

end Eq

end TowerImageFieldTransport
end G
end PadicSections
