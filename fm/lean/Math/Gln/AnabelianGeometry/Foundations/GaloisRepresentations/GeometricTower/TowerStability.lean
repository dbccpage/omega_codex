import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.StablePlaces
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.InertiaTransport

noncomputable section

namespace PadicSections
namespace G

open B GeometricTowerFields

theorem conj_mem_unramified_tower {p : ℕ} {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (f : Finset (B.HPlace ka K)) {L' : IntermediateField K (HE.Cl K)} [Algebra (kk p K) L']
    (hc : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (hL : ∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') {l : ℕ}
    (σ : HE.GK K) (E : IntermediateField L' (HE.Cl K))
    (hE : FiniteDimensional L' E ∧ IsGalois L' E ∧
      (∃ a : ℕ, Module.finrank L' E = l ^ a) ∧
      twUnramOff (kk p K) L' (HE.Cl K) (PlacesOverFinsetOfPlaces (p := p) f L') E)
    {x : HE.Cl K} (hx : x ∈ E) : σ x ∈ twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L') := by
  obtain ⟨hfin, hgal, ⟨a, ha⟩, hun⟩ := hE
  let E1 : IntermediateField K (HE.Cl K) :=
    (E.restrictScalars K).map (σ : HE.Cl K →ₐ[K] HE.Cl K)
  have hKE : L' ≤ E1 := by
    intro y hy
    refine ⟨σ.symm y, ?_, by simp⟩
    show σ.symm y ∈ E
    have h1 : σ.symm y ∈ L' := by simpa using hL σ⁻¹ ⟨y, hy⟩
    simpa using E.algebraMap_mem ⟨σ.symm y, h1⟩
  let E' : IntermediateField L' (HE.Cl K) := IntermediateField.extendScalars hKE
  have memE' : ∀ y ∈ E, σ y ∈ E' := fun y hy => ⟨y, hy, rfl⟩
  have memE'' : ∀ y ∈ E', σ.symm y ∈ E := by
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  let i : L' ≃+* L' := StableFieldRestrictAut hL σ
  let j : E ≃+* E' :=
    { toFun := fun y => ⟨σ y, memE' y y.2⟩
      invFun := fun y => ⟨σ.symm y, memE'' y y.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp)
      map_add' := fun y z => Subtype.ext (by simp) }
  have hcc : (algebraMap L' E').comp i.toRingHom = j.toRingHom.comp (algebraMap L' E) := by
    ext y
    rfl
  have hr := Algebra.finrank_eq_of_equiv_equiv i j hcc
  have hg : IsGalois L' E' := IsGalois.of_equiv_equiv (f := i) (g := j) (by ext y; rfl)
  have hfin' : FiniteDimensional L' E' :=
    Module.finite_of_finrank_pos (by rw [← hr]; exact Module.finrank_pos)
  have hun' : twUnramOff (kk p K) L' (HE.Cl K) (PlacesOverFinsetOfPlaces (p := p) f L') E' := by
    intro W' hW' hk' hS
    have h1 : W'.comap j.toRingHom ≠ ⊤ := by
      intro h
      apply hW'
      ext z
      constructor
      · intro _; trivial
      · intro _
        have : j.symm z ∈ W'.comap j.toRingHom := by rw [h]; trivial
        simpa [ValuationSubring.mem_comap] using this
    have h2 : ∀ c : kk p K,
        algebraMap L' E (algebraMap (kk p K) L' c) ∈ W'.comap j.toRingHom := by
      intro c
      rw [ValuationSubring.mem_comap]
      have e : j.toRingHom (algebraMap L' E (algebraMap (kk p K) L' c)) =
          algebraMap L' E' (algebraMap (kk p K) L'
            ⟨σ c, FrobeniusTowerRestriction.constantsGaloisStable₂_holds p K σ c c.2⟩) := by
        apply Subtype.ext
        show σ ((algebraMap (kk p K) L' c : L') : HE.Cl K) = ((algebraMap (kk p K) L' _ : L') : HE.Cl K)
        rw [hc, hc]
      rw [e]
      exact hk' _
    have h3 : ¬ twOverSet (kk p K) L' (PlacesOverFinsetOfPlaces (p := p) f L') E (W'.comap j.toRingHom) := by
      intro hov
      apply hS
      rw [overSet_placesOverConductor_iff] at hov ⊢
      have e : (W'.comap j.toRingHom).comap (algebraMap L' E) =
          (W'.comap (algebraMap L' E')).comap i.toRingHom := by
        rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap, hcc]
      rw [e] at hov
      exact (isPlaceOverFinsetOfPlaces_iff f hc hL σ _).2 hov
    exact inertiaSet_eq_singleton_of_comap i j (fun f => rfl) W' (hun _ h1 h2 h3)
  have hle : E' ≤ twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L') := by
    simp only [twT]
    exact le_iSup (fun E : {E : IntermediateField L' (HE.Cl K) // FiniteDimensional L' E ∧
      IsGalois L' E ∧ (∃ a : ℕ, Module.finrank L' E = l ^ a) ∧
      twUnramOff (kk p K) L' (HE.Cl K) (PlacesOverFinsetOfPlaces (p := p) f L') E} => E.1)
      ⟨E', hfin', hg, ⟨a, by rw [← hr, ha]⟩, hun'⟩
  exact hle (memE' x hx)


theorem towerStableUnderGroup_holds : TowerStableUnderGroup := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK f L' _ hc hFun hL σ x
  have eq : (twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')).restrictScalars K =
      IntermediateField.adjoin K (((L' : IntermediateField K (HE.Cl K)) : Set (HE.Cl K)) ∪
        ⋃ E : {E : IntermediateField L' (HE.Cl K) // FiniteDimensional L' E ∧
      IsGalois L' E ∧ (∃ a : ℕ, Module.finrank L' E = l ^ a) ∧
      twUnramOff (kk p K) L' (HE.Cl K) (PlacesOverFinsetOfPlaces (p := p) f L') E}, (E.1 : Set (HE.Cl K))) := by
    rw [twT, IntermediateField.iSup_eq_adjoin, IntermediateField.restrictScalars_adjoin]
  have hmap : ((twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')).restrictScalars K).map
      (σ : HE.Cl K →ₐ[K] HE.Cl K) ≤
      (twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')).restrictScalars K := by
    conv_lhs => rw [eq]
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with hy | hy
    · exact (IntermediateField.mem_restrictScalars _).2
        ((twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')).algebraMap_mem ⟨σ y, hL σ ⟨y, hy⟩⟩)
    · obtain ⟨E, hyE⟩ := Set.mem_iUnion.1 hy
      exact (IntermediateField.mem_restrictScalars _).2 (conj_mem_unramified_tower f hc hL σ E.1 E.2 hyE)
  exact hmap ⟨x, (IntermediateField.mem_restrictScalars _).2 x.2, rfl⟩

end G
end PadicSections
