import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesGalois
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsAlgebra
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsRosati

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Matrix Family Semisimple

variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem Faltings.hasProjectors (faltings : Faltings p) (hΩ : IsPeriodMatrix Ω) (hS : IsDefinedOver ∅ Ω)
    {Γ : Set (Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[p])}
    (hΓ : ∀ᶠ σ in globalGalois ℂ, ∀ γ, IsTateMatrix σ Ω Ω γ → γ ∈ Γ)
    (comm : ∀ γ ∈ Γ, ∀ φ, IsHom Ω Ω φ → Commute (φ.map Int.cast) γ) :
    HasProjectors (extend '' Γ) (Submodule.span (PadicAlgCl p)
      ((Matrix.map · (Int.cast : ℤ → PadicAlgCl p)) '' {φ | IsHom Ω Ω φ})) := by
  obtain ⟨semisimple, commutant⟩ := faltings g Ω hΩ hS
  let f := (PadicInt.Coe.ringHom (p := p)).mapMatrix (m := Fin (g + g))
  have h : HasProjectors (f '' Γ) (f '' Γ).centralizer := fun W hW => by
    obtain ⟨e, he, h₁, rfl⟩ := semisimple W (hΓ.mono fun σ hσ γ hγ => hW _ ⟨γ, hσ γ hγ, rfl⟩)
    refine ⟨e, Set.forall_mem_image.2 fun γ hγ => ?_, fun x => ⟨x, rfl⟩, fun _ ⟨x, hx⟩ => ?_⟩
    · exact (Commute.span_left (Set.forall_mem_image.2 fun φ hφ => (comm γ hγ φ hφ).map f) e he).symm
    · simp [← hx, h₁]
  replace h := h.baseChange (PadicAlgCl p)
  rw [Set.image_image] at h
  refine h.mono (Submodule.span_le.2 (Set.image_subset_iff.2 fun M hM => ?_))
  have := Submodule.apply_mem_span_image_of_mem_span (Algebra.ofId ℚ_[p] (PadicAlgCl p)).mapMatrix.toLinearMap
    (commutant M (hΓ.mono fun σ hσ γ hγ => (hM _ ⟨γ, hσ γ hγ, rfl⟩).symm))
  refine Submodule.span_subset_span ℚ_[p] _ _ ?_
  simpa [Set.image_image, Function.comp_def] using this

theorem subquotientsAreEigenspaces (hp : p ≠ 2) (faltings : Faltings p) :
    SubquotientsAreEigenspaces p := by
  rintro k _ κ V _ _ _ R hR ⟨g, Ω, W, π, hΩ, hS, hπ, h⟩
  obtain ⟨G, hG, h⟩ :=
    (h.and (Subvarieties.eventually_of_ringEquiv κ (Subvarieties.eventually_isConjugate Ω))).exists_mem
  choose γ hγ hW using fun σ : G => (h σ σ.2).1
  have comm (σ : G) (φ) (hφ : IsHom Ω Ω φ) : Commute (φ.map Int.cast) (γ σ) :=
    have conj := (h σ σ.2).2 (κ.symm.trans (σ.1.trans κ)) (by simp)
    ((Varieties.isConjugateHom_self hΩ hΩ conj conj hφ).tate hp hΩ hΩ (hγ σ) (hγ σ)).symm
  have projectors := faltings.hasProjectors hΩ hS (Γ := Set.range γ) (by
    filter_upwards [Subvarieties.eventually_of_ringEquiv κ.symm hG] with σ hσ δ hδ
    let s : G := ⟨κ.trans (σ.trans κ.symm), hσ _ (by simp)⟩
    have : κ.symm.trans (s.1.trans κ) = σ := by ext; simp [s]
    exact ⟨s, Varieties.isTateMatrix_unique hp hΩ hΩ (this ▸ hγ s) hδ⟩) (Set.forall_mem_range.2 comm)
  rw [← Set.range_comp] at projectors
  have hE : ∀ x ∈ (Matrix.map · (Int.cast : ℤ → PadicAlgCl p)) '' {φ | IsHom Ω Ω φ}, ∀ σ,
      Commute x (extend (γ σ)) := Set.forall_mem_image.2 fun φ hφ σ => by
    convert (comm σ φ hφ).map ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).mapMatrix <;>
      ext <;> simp
  obtain ⟨i, hi, inj⟩ := exists_summand hE projectors hπ hW
  obtain ⟨x, hx, c, f, hf, inj, range⟩ :=
    exists_eigenspace (Set.image_eq_range R G ▸ hR G hG) hE projectors hi inj
  obtain ⟨φ, hφ, rfl⟩ : x ∈ (Subalgebra.toSubmodule (endomorphisms Ω)).map
    (Int.castAddHom (PadicAlgCl p)).mapMatrix.toIntLinearMap := Submodule.span_le.2 subset_rfl hx
  refine ⟨g, Ω, hΩ, by simpa using hS, φ, hφ, c, f, inj, fun y => ?_, ?_⟩
  · rw [range]
    exact Module.End.mem_eigenspace_iff
  · filter_upwards [hG] with σ hσ σ' hσ'
    obtain rfl : σ' = κ.symm.trans (σ.trans κ) := RingEquiv.ext fun z => by simpa using hσ' (κ.symm z)
    exact ⟨_, hγ ⟨σ, hσ⟩, hf ⟨σ, hσ⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Motives
