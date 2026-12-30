import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlacesOver
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.InertiaTransport
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusExistence

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTowerRestriction

open B GeometricTowerFields

theorem tr_mem {p : ℕ} {K : Type} [Field K] {l : ℕ} {S : Set (ValuationSubring K)}
    (σ : HE.GK K) (E : IntermediateField (LL p K) (HE.Cl K))
    (hE : FiniteDimensional (LL p K) E ∧ IsGalois (LL p K) E ∧
      (∃ a : ℕ, Module.finrank (LL p K) E = l ^ a) ∧
      twUnramOff (kk p K) (LL p K) (HE.Cl K) (SL p K S) E)
    {x : HE.Cl K} (hx : x ∈ E) : σ x ∈ TT p K l S := by
  obtain ⟨hfin, hgal, ⟨a, ha⟩, hun⟩ := hE
  let E1 : IntermediateField K (HE.Cl K) :=
    (E.restrictScalars K).map (σ : HE.Cl K →ₐ[K] HE.Cl K)
  have hKE : LL p K ≤ E1 := by
    intro y hy
    refine ⟨σ.symm y, ?_, by simp⟩
    show σ.symm y ∈ E
    simpa using E.algebraMap_mem ⟨σ.symm y, constantExtensionGaloisStable_holds p K σ.symm y hy⟩
  let E' : IntermediateField (LL p K) (HE.Cl K) := IntermediateField.extendScalars hKE
  have memE' : ∀ y ∈ E, σ y ∈ E' := fun y hy => ⟨y, hy, rfl⟩
  have memE'' : ∀ y ∈ E', σ.symm y ∈ E := by
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  let i : LL p K ≃+* LL p K := iS (p := p) σ
  let j : E ≃+* E' :=
    { toFun := fun y => ⟨σ y, memE' y y.2⟩
      invFun := fun y => ⟨σ.symm y, memE'' y y.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp)
      map_add' := fun y z => Subtype.ext (by simp) }
  have hc : (algebraMap (LL p K) E').comp i.toRingHom =
      j.toRingHom.comp (algebraMap (LL p K) E) := by
    ext y
    rfl
  have hr := Algebra.finrank_eq_of_equiv_equiv i j hc
  have hg : IsGalois (LL p K) E' := IsGalois.of_equiv_equiv (f := i) (g := j) (by ext y; rfl)
  have hfin' : FiniteDimensional (LL p K) E' :=
    Module.finite_of_finrank_pos (by rw [← hr]; exact Module.finrank_pos)
  have hun' : twUnramOff (kk p K) (LL p K) (HE.Cl K) (SL p K S) E' := by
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
        algebraMap (LL p K) E (algebraMap (kk p K) (LL p K) c) ∈ W'.comap j.toRingHom := by
      intro c
      rw [ValuationSubring.mem_comap]
      have e : j.toRingHom (algebraMap (LL p K) E (algebraMap (kk p K) (LL p K) c)) =
          algebraMap (LL p K) E' (algebraMap (kk p K) (LL p K)
            ⟨σ c, constantsGaloisStable₂_holds p K σ c c.2⟩) := Subtype.ext rfl
      rw [e]
      exact hk' _
    have h3 : ¬ twOverSet (kk p K) (LL p K) (SL p K S) E (W'.comap j.toRingHom) := by
      intro hov
      apply hS
      rw [over_iff] at hov ⊢
      have e : (W'.comap j.toRingHom).comap (algebraMap (LL p K) E) =
          (W'.comap (algebraMap (LL p K) E')).comap i.toRingHom := by
        rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap, hc]
      rw [e] at hov
      exact (isGeometricPlaceOver_iff_comap σ _).2 hov
    exact inertiaSet_eq_singleton_of_comap i j (fun f => rfl) W' (hun _ h1 h2 h3)
  have hle : E' ≤ TT p K l S := by
    simp only [TT, twT]
    exact le_iSup (fun E : {E : IntermediateField (LL p K) (HE.Cl K) // FiniteDimensional (LL p K) E ∧
      IsGalois (LL p K) E ∧ (∃ a : ℕ, Module.finrank (LL p K) E = l ^ a) ∧
      twUnramOff (kk p K) (LL p K) (HE.Cl K) (SL p K S) E} => E.1) ⟨E', hfin', hg, ⟨a, by rw [← hr, ha]⟩, hun'⟩
  exact hle (memE' x hx)

theorem ttSt_holds : TtSt := by
  intro p K _ l S σ x hx
  have eq : (TT p K l S).restrictScalars K = IntermediateField.adjoin K
      (((LL p K : IntermediateField K (HE.Cl K)) : Set (HE.Cl K)) ∪
        ⋃ E : {E : IntermediateField (LL p K) (HE.Cl K) // FiniteDimensional (LL p K) E ∧
      IsGalois (LL p K) E ∧ (∃ a : ℕ, Module.finrank (LL p K) E = l ^ a) ∧
      twUnramOff (kk p K) (LL p K) (HE.Cl K) (SL p K S) E}, (E.1 : Set (HE.Cl K))) := by
    show (twT (kk p K) (LL p K) (HE.Cl K) l (SL p K S)).restrictScalars K = _
    rw [twT, IntermediateField.iSup_eq_adjoin, IntermediateField.restrictScalars_adjoin]
  have hmap : ((TT p K l S).restrictScalars K).map (σ : HE.Cl K →ₐ[K] HE.Cl K) ≤
      (TT p K l S).restrictScalars K := by
    conv_lhs => rw [eq]
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with hy | hy
    · exact (IntermediateField.mem_restrictScalars _).2
        ((TT p K l S).algebraMap_mem ⟨σ y, constantExtensionGaloisStable_holds p K σ y hy⟩)
    · obtain ⟨E, hyE⟩ := Set.mem_iUnion.1 hy
      exact (IntermediateField.mem_restrictScalars _).2 (tr_mem σ E.1 E.2 hyE)
  exact hmap ⟨x, (IntermediateField.mem_restrictScalars _).2 hx, rfl⟩

theorem geometricTower_frobenius_holds : GeometricTowerFields.PhP :=
  glue_main ttSt_holds constantExtensionGaloisStable_holds exists_frobenius_holds frobeniusLiftFiniteOrbits_holds geometricTower_placesOver_holds

end FrobeniusTowerRestriction
end G
end PadicSections
