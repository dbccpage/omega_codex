import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Specialise.Taylor
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Specialise.Torsion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix MumfordTateTateForms.LG Specialise

theorem endomorphismsSpecialise : EndomorphismsSpecialise := by
  rintro K₀ n g Φ Z c l _ hS hF w hw φ ⟨a, hφ⟩
  obtain ⟨o, e, H, N, h⟩ := exists_formulas hS hF hw (φ := φ) hφ
  generalize LevelRing.dRm Φ w φ = D at h
  obtain ⟨F, hFin⟩ := Set.Finite.exists_finset_coe (s :=
    {(Φ.θ o w 0)⁻¹, (LevelRing.frm Φ w (H o) 0)⁻¹} ∪ (⋃ i, Set.range (a i)) ∪ (⋃ i, Set.range (D i)) ∪
      (⋃ j, ((H j).coeffs : Set ℂ)) ∪ ⋃ i, ((N i).coeffs : Set ℂ)) (by
    simp only [Set.finite_union]
    refine ⟨⟨⟨⟨Set.toFinite _, ?_⟩, ?_⟩, Set.toFinite _⟩, Set.toFinite _⟩ <;>
      exact Set.finite_iUnion fun _ => Set.finite_range _)
  refine ⟨F, fun R ψ s hs (hR : (F : Set ℂ) ⊆ R) hQ hψ => ?_⟩
  simp only [hFin, Set.union_subset_iff, Set.iUnion_subset_iff, Set.range_subset_iff,
    Set.insert_subset_iff, Set.singleton_subset_iff] at hR
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, ha⟩, hD⟩, hH⟩, hN⟩ := hR
  have lift : ∀ {J : Type} (Q : J → MvPolynomial Φ.ι ℂ), (∀ j, ((Q j).coeffs : Set ℂ) ⊆ R) →
      ∃ Q' : J → MvPolynomial Φ.ι R, (fun j => (Q' j).map R.subtype) = Q := fun Q hQ => by
    choose Q' hQ' using fun j => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := R.subtype)).2
      fun x hx => ⟨⟨x, hQ j hx⟩, rfl⟩
    exact ⟨Q', funext hQ'⟩
  obtain ⟨H, rfl⟩ := lift H hH
  obtain ⟨N, rfl⟩ := lift N hN
  have h' := AreFormulas.map (a := of fun i j => ⟨_, ha i j⟩) (D := of fun i j => ⟨_, hD i j⟩)
    (H := H) (N := N) h (specialises_theta hS hF hw hs hQ hψ) h₁ h₂
  obtain ⟨φ', hφ', hD'⟩ := h'.exists_hom hS hF hs
  exact ⟨φ', ⟨_, hφ'⟩, fun i j => ⟨hD i j, by rw [hD']; rfl⟩,
    fun t γ h₀ ht hγ => AreFormulas.tate hF hw hs hψ ht hγ hS h₀ h h' hφ hφ'⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
