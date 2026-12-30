import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.CompositumAgreement
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

theorem places_over_constant_point_conjugate {k L A F M T : Type} [Field k] [Field L] [Field A] [Field F] [Field M] [Field T]
    [Algebra k L] [Algebra k A] [Algebra A F] [Algebra L F] [Algebra F M] [Algebra L T]
    [IsGalois F M] (hadj : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (hk : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (io : T →+* M) (hio : ∀ a : L, io (algebraMap L T a) = algebraMap F M (algebraMap L F a))
    (V : ValuationSubring T)
    (hres : ∀ v ∈ V, ∃ c : k, V.valuation (v - algebraMap L T (algebraMap k L c)) < 1)
    (W W' : ValuationSubring M) (hA : ∀ a, algebraMap F M (algebraMap A F a) ∈ W)
    (hA' : ∀ a, algebraMap F M (algebraMap A F a) ∈ W') (hWV : W.comap io = V)
    (hWV' : W'.comap io = V) :
    ∃ j : M ≃ₐ[F] M, (∀ y, j (io y) = io y) ∧ ∀ m, j m ∈ W' ↔ m ∈ W := by
  let α : A →+* M := (algebraMap F M).comp (algebraMap A F)
  let κ : k →+* T := (algebraMap L T).comp (algebraMap k L)
  have hκ : ∀ c, α (algebraMap k A c) = io (κ c) := fun c => by
    simp only [α, κ, RingHom.comp_apply, hk, hio]
  let C : Subfield M := Subfield.closure (Set.range α ∪ Set.range io)
  have hFC : ∀ f : F, algebraMap F M f ∈ C := by
    let Fc : Subfield F := C.comap (algebraMap F M)
    have hAc : ∀ a, algebraMap A F a ∈ Fc := fun a =>
      Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    let FcI : IntermediateField A F := Fc.toIntermediateField hAc
    have hle : IntermediateField.adjoin A (Set.range (algebraMap L F)) ≤ FcI := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      show algebraMap F M (algebraMap L F c) ∈ C
      rw [← hio]
      exact Subfield.subset_closure (Or.inr ⟨_, rfl⟩)
    rw [hadj] at hle
    intro f
    exact hle (IntermediateField.mem_top (x := f))
  let CI : IntermediateField F M := C.toIntermediateField hFC
  let Kf : IntermediateField F M := IntermediateField.adjoin F (Set.range io)
  have hKf : Kf ≤ CI := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨y, rfl⟩)
  have hG : IsGalois Kf M := IsGalois.tower_top_of_isGalois F Kf M
  have htr : ∀ a : Kf, algebraMap Kf M a ∈ W ↔ algebraMap Kf M a ∈ W' := fun a =>
    mem_iff_mem_of_comap_eq_compositum hκ V hres W W' hA hA' hWV hWV' (hKf a.2)
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main Kf M hG W W' htr
  refine ⟨σ.restrictScalars F, fun y => ?_, hσ⟩
  exact σ.commutes ⟨io y, IntermediateField.subset_adjoin F _ ⟨y, rfl⟩⟩

end G
end PadicSections
