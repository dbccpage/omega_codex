import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def PlaceBelowFiniteExtension {k Fb Fb' : Type} [Field k] [Field Fb] [Field Fb'] [Algebra k Fb]
    [Algebra Fb Fb'] [Algebra k Fb'] [IsScalarTower k Fb Fb'] [FiniteDimensional Fb Fb']
    (W' : HPlace k Fb') : HPlace k Fb :=
  ⟨W'.1.comap (algebraMap Fb Fb'), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact W'.2.1 c,
    comap_ne_top_of_finiteDimensional _ W'.2.2⟩

def PlaceComapRelativeAut {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F]
    [Algebra F F'] [Algebra E F'] [IsScalarTower E F F'] (σ : F' ≃ₐ[F] F') (V : HPlace E F') :
    HPlace E F' :=
  ⟨V.1.comap (σ : F' →+* F'), fun c => by
    rw [ValuationSubring.mem_comap, IsScalarTower.algebraMap_apply E F F']
    show σ (algebraMap F F' (algebraMap E F c)) ∈ V.1
    rw [σ.commutes, ← IsScalarTower.algebraMap_apply]; exact V.2.1 c, by
    intro h
    apply V.2.2
    rw [eq_top_iff]
    intro x _
    have : σ.symm x ∈ V.1.comap (σ : F' →+* F') := by
      rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at this
    simpa using this⟩

theorem reduced_set_of_galois_transitive (hT : GaloisTransitiveOnValuationSubrings) : ReductionOfPlacesOver := by
  intro E _ O F _ _ Fb _ _ S hS R F' _ _ _ _ _ _ Fb' _ _ _ _ _ _ R' hA hU hC hRed φ hφ
  have : IsAlgClosed E := hS.1
  ext W'
  simp only [GoodReductionWithPlaces.redSet, PlacesOverSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P', ⟨P, hPS, hP'⟩, hRW⟩
    exact ⟨PlaceBelowFiniteExtension W', ⟨P, hPS, hC P' W' P _ hP'.symm rfl hRW⟩, rfl⟩
  · rintro ⟨W, ⟨P, hPS, hPW⟩, hW'⟩
    obtain ⟨B, hB⟩ := exists_valuationSubring_comap_eq₇ (algebraMap F F') P.1
    let P0 : HPlace E F' := ⟨B, fun c => by
      rw [IsScalarTower.algebraMap_apply E F F', ← ValuationSubring.mem_comap, hB]
      exact P.2.1 c, by
      intro h
      apply P.2.2
      rw [← hB, h]
      ext a; simp⟩
    have hdeg0 : P0.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ R'.Gr.fun_F P0
    have hdegP : P.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ R.Gr.fun_F P
    obtain ⟨⟨W'', hRW'', -⟩, -⟩ := R'.h P0 hdeg0
    have hW0 : PlaceBelowFiniteExtension W'' = W :=
      (R.h P hdegP).2 _ _ (hC P0 W'' P _ hB.symm rfl hRW'') hPW
    have hcm : W''.1.comap (algebraMap Fb Fb') = W'.1.comap (algebraMap Fb Fb') := by
      rw [hW']; exact congrArg Subtype.val hW0
    obtain ⟨τ, hτ⟩ := hT Fb Fb' W''.1 W'.1 hcm
    set σ := φ.symm τ with hσ
    have hστ : φ σ = τ := by simp [σ]
    have hAσ : ∀ x, x ∈ R'.Gr.A → σ x ∈ R'.Gr.A := by
      have hc : (R'.Gr.A.comap (σ.symm : F' →+* F')).comap (algebraMap F F') = R.Gr.A := by
        ext a
        rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
        show σ.symm (algebraMap F F' a) ∈ R'.Gr.A ↔ _
        rw [σ.symm.commutes, ← hA, ValuationSubring.mem_comap]
      have he := hU _ hc
      intro x hx
      have : σ x ∈ R'.Gr.A.comap (σ.symm : F' →+* F') := by
        rw [ValuationSubring.mem_comap]
        show σ.symm (σ x) ∈ _
        simpa using hx
      rwa [he] at this
    obtain ⟨f, hfA, hfreg, hfW⟩ := hRW''
    refine ⟨PlaceComapRelativeAut σ.symm P0, ⟨P, hPS, ?_⟩, σ f, hAσ f hfA, ?_, ?_⟩
    · ext a
      rw [ValuationSubring.mem_comap]
      show σ.symm (algebraMap F F' a) ∈ B ↔ _
      rw [σ.symm.commutes, ← hB, ValuationSubring.mem_comap]
    · intro V hV
      have hne : PlaceComapRelativeAut σ V ≠ P0 := by
        intro h
        apply hV
        apply Subtype.ext
        ext x
        show x ∈ V.1 ↔ σ.symm x ∈ P0.1
        rw [← h]
        show _ ↔ σ (σ.symm x) ∈ V.1
        simp
      exact hfreg _ hne
    · rw [hφ σ f hfA, hστ]
      intro hmem
      apply hfW
      rw [hτ, ValuationSubring.mem_comap] at hmem
      simpa using hmem

end G
end PadicSections
