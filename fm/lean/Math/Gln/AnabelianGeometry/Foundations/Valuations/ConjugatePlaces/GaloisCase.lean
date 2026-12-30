import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugatePlaces.SameValuationRing

noncomputable section

namespace PadicSections.G.HR

theorem exists_algEquiv_conj_places (K L Ω : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [Field Ω] (W₁ W₂ : ValuationSubring L) (π₁ : W₁ →+* Ω) (π₂ : W₂ →+* Ω)
    [IsLocalHom π₁] [IsLocalHom π₂]
    (htr : ∀ a : K, algebraMap K L a ∈ W₁ ↔ algebraMap K L a ∈ W₂)
    (hval : ∀ (a : K) (h₁ : algebraMap K L a ∈ W₁) (h₂ : algebraMap K L a ∈ W₂),
      π₁ ⟨_, h₁⟩ = π₂ ⟨_, h₂⟩) :
    ∃ g : L ≃ₐ[K] L, (∀ x, x ∈ W₁ ↔ g x ∈ W₂) ∧
      ∀ (x : L) (h : x ∈ W₁) (h' : g x ∈ W₂), π₂ ⟨g x, h'⟩ = π₁ ⟨x, h⟩ := by
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main K L inferInstance W₁ W₂ htr
  let s : W₁ →+* W₂ :=
    { toFun := fun x => ⟨σ x, (hσ x).mpr x.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y => Subtype.ext (map_mul σ (x : L) y)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ (x : L) y) }
  let s' : W₂ →+* W₁ :=
    { toFun := fun y => ⟨σ.symm y, (hσ _).mp (by rw [AlgEquiv.apply_symm_apply]; exact y.2)⟩
      map_one' := Subtype.ext (map_one σ.symm)
      map_mul' := fun x y => Subtype.ext (map_mul σ.symm (x : L) y)
      map_zero' := Subtype.ext (map_zero σ.symm)
      map_add' := fun x y => Subtype.ext (map_add σ.symm (x : L) y) }
  have hss : ∀ x, s' (s x) = x := fun x => Subtype.ext (σ.symm_apply_apply _)
  let π₃ := π₂.comp s
  have : IsLocalHom π₃ := ⟨fun x hx => by
    have h1 : IsUnit (s x) := IsLocalHom.map_nonunit (f := π₂) _ hx
    have h2 := h1.map s'
    rwa [hss] at h2⟩
  obtain ⟨τ, hτW, hτπ⟩ := exists_algEquiv_stabilizer_conj_residue_maps K L Ω W₁ π₁ π₃ (fun a ha hA => by
    obtain ⟨k, hk⟩ := (Subring.mem_inf.mp hA).2
    subst hk
    have h2 : algebraMap K L k ∈ W₂ := (htr k).mp ha
    rw [hval k ha h2]
    show π₂ _ = π₂ ⟨σ (algebraMap K L k), _⟩
    congr 1
    exact Subtype.ext (σ.commutes k).symm)
  refine ⟨τ.trans σ, fun x => ?_, fun x h h' => ?_⟩
  · rw [AlgEquiv.trans_apply, hσ]; exact hτW x
  · exact hτπ x h ((hτW x).mp h)

end PadicSections.G.HR
