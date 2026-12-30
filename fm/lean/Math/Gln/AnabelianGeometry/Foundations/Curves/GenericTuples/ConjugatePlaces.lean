import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Part01

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem map_pointField_le_pointField_conj (C : Cv K Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : (∀ a : Ω, (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a)) ∧ ∀ f ∈ C.F₀, (C.lift σ).σ f = f) (L : IntermediateField K Ω)
    (hfix : ∀ c ∈ L, σ c = c) (V : C.CurvePlace₂) :
    (C.ptF L V).map σ.toAlgHom ≤ C.ptF L (C.gp σ V) := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_map]
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  rcases ha with ha | ⟨f, hf, hfV, rfl⟩
  · apply IntermediateField.subset_adjoin
    left
    change σ a ∈ L
    rw [hfix a ha]
    exact ha
  · apply IntermediateField.subset_adjoin
    right
    refine ⟨(C.lift σ).σ f, lift_apply_mem_FL C σ hσ (fun a ha => by rw [hfix a ha]; exact ha) hf,
      (mem_iff_lift_mem_gp C σ V f).1 hfV, ?_⟩
    change σ (C.vl V f) = _
    rw [placeValue_gp_lift C σ hσ V f]

theorem gp_eq_of_placeValue_agree (C : Cv K Ω)
    (hsep : ∀ V W : C.CurvePlace₂, (∀ f ∈ C.F₀, f ∈ W.1 → f ∈ V.1 ∧ C.vl V f = C.vl W f) → V = W)
    (σ σ' : Ω ≃ₐ[K] Ω) (hσ : (∀ a : Ω, (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a)) ∧ ∀ f ∈ C.F₀, (C.lift σ).σ f = f) (hσ' : (∀ a : Ω, (C.lift σ').σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ' a)) ∧ ∀ f ∈ C.F₀, (C.lift σ').σ f = f) (V : C.CurvePlace₂)
    (hag : ∀ f ∈ C.F₀, f ∈ V.1 → σ (C.vl V f) = σ' (C.vl V f)) : C.gp σ V = C.gp σ' V := by
  apply hsep
  intro f hf hfW
  have hV : f ∈ V.1 := by
    rw [mem_iff_lift_mem_gp C σ' V f, hσ'.2 f hf]
    exact hfW
  refine ⟨by rw [← hσ.2 f hf]; exact (mem_iff_lift_mem_gp C σ V f).1 hV, ?_⟩
  calc C.vl (C.gp σ V) f = C.vl (C.gp σ V) ((C.lift σ).σ f) := by rw [hσ.2 f hf]
    _ = σ (C.vl V f) := placeValue_gp_lift C σ hσ V f
    _ = σ' (C.vl V f) := hag f hf hV
    _ = C.vl (C.gp σ' V) ((C.lift σ').σ f) := (placeValue_gp_lift C σ' hσ' V f).symm
    _ = C.vl (C.gp σ' V) f := by rw [hσ'.2 f hf]

end PadicSections.G.ThetaVarieties
