import Gln.AnabelianGeometry.TeichmullerForms.Moduli.MarkedCurves
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SliceExistence
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Kummer

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Transfer Slices

namespace GenericCurve
variable {g : ℕ} {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N N' : OpenNormalSubgroup P}
  {w : Point 𝒳.K}

theorem exists_localModel_of_trait (S : Slice Qbar g (Deck N)) {ψ : S.A →ₐ[Qbar] w.trait.O}
    (hψ : w.trait.special.comp ψ = S.centre) (h : ψ S.boundary ≠ 0)
    (j : (𝒳.curve.level N).Presentation ((S.fibre ψ).map (algebraMap w.trait.O w.trait.K))) :
    ∃ h j, (LocalModel.mk S (w.rationalPlace.integers.val.comp ψ) h j).HasCentre w S.centre := by
  rw [Cover.map_map] at j
  exact ⟨S.isCoordinates_coordinate.injective_iff.2 ((S.isGeneric_iff_isTranscendenceBasis
    (η := w.rationalPlace.integers.val.comp ψ) (by simpa using h) j).1 ((𝒳.curve.isGeneric_level_iff N Qbar).2 𝒳.isGeneric)).1,
    j, (w.exists_lift_trait_iff _ _).1 ⟨ψ, rfl, hψ⟩⟩

variable (𝒳 N w) in
theorem exists_localModel (hg : 2 ≤ g) : ∃ M : 𝒳.LocalModel N, M.HasCentre w M.centre := by
  obtain ⟨S, ψ, hψ, h, ⟨j⟩⟩ := (𝒳.curve.level N).exists_slice_trait (T := w.trait) hg
  obtain ⟨_, _, h⟩ := exists_localModel_of_trait S hψ h j
  exact ⟨_, h⟩

namespace LocalModel
variable (M : 𝒳.LocalModel N)

theorem exists_hasCentre (t : M.A →ₐ[Qbar] Qbar) : ∃ w, M.HasCentre w t :=
  Point.exists_of_specializes M.embed t fun a ha => by rw [(map_eq_zero_iff _ M.injective).1 ha, map_zero]

theorem exists_refinement (_ : 2 ≤ g) {R : Type} [CommRing R] [Algebra Qbar R] (φ : M.A →ₐ[Qbar] R)
    (hφ : φ.toRingHom.Etale) (η : R →ₐ[Qbar] 𝒳.K) (hη : η.comp φ = M.embed) (hw : ∀ r, η r ∈ w.ring) :
    ∃ (M' : 𝒳.LocalModel N) (ψ : R →ₐ[Qbar] M'.A), M'.HasCentre w M'.centre ∧ ψ.toRingHom.Etale ∧
      M'.embed.comp ψ = η := by
  obtain ⟨η, rfl⟩ : ∃ ψ : R →ₐ[Qbar] w.trait.O, w.rationalPlace.integers.val.comp ψ = η := ⟨η.codRestrict _ hw, rfl⟩
  obtain ⟨V, T, ψ, hψ, ht, hT, hx⟩ := M.toSlice.exists_refinement hφ (w.trait.special.comp η)
  obtain ⟨θ, hθ, e⟩ := T.etale.exists_trait_lift w.trait T.centre (z := fun i => η (φ (M.coordinate i)))
    fun i => hx i ▸ congr($ht _).symm
  obtain rfl : θ.comp ψ = η := (M.isCoordinates_coordinate.comp hφ).hom_ext (fun i => by rw [← e, ← hx]; rfl) w.trait.special
    (by rw [← ht, ← hθ]; rfl)
  obtain ⟨hi, j, h⟩ := exists_localModel_of_trait T.slice hθ (by
    refine (map_prod θ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun l _ h => ?_)
    refine (M.isCoordinates_coordinate.injective_iff.1 M.injective).ne_zero (T.node l) ?_
    rw [← hη]
    exact congrArg Subtype.val ((e _).symm.trans h)) (by
    rw [Slice.fibre, hT, Cover.map_map, Cover.map_map]
    have j := M.presentation
    rwa [← hη] at j)
  exact ⟨⟨_, _, hi, j⟩, ψ, h, hψ, rfl⟩

theorem exists_kummer (_ : 2 ≤ g) (h : N' ≤ N) (hw : M.HasCentre w M.centre) :
    ∃ (M' : 𝒳.LocalModel N') (φ : M.A →ₐ[Qbar] M'.A) (e : Fin M.chart.nodes ≃ Fin M'.chart.nodes)
      (r : Fin (3 * g - 3) → ℕ), M'.HasCentre w M'.centre ∧ M'.embed.comp φ = M.embed ∧
      (∀ i, φ (M.coordinate i) = M'.coordinate i ^ r i) ∧ (∀ i ∉ Set.range M.node, r i = 1) ∧
      ∀ l, M'.node (e l) = M.node l ∧ M'.chart.index (e l) = M.chart.index l * r (M.node l) := by
  obtain ⟨η, hη, hc⟩ := (w.exists_lift_trait_iff _ _).2 hw
  obtain ⟨ι, -, h₁, h₂⟩ := 𝒳.curve.exists_transition h
  have hι : (𝒳.curve.level N).IsQuotient (Deck.map h) (𝒳.curve.level N') ι :=
    ⟨Function.Surjective.of_comp (g := Deck.mk N') QuotientGroup.mk_surjective, h₁, fun f => (h₂ f).2⟩
  have hW := M.chart.isStable_fibre_map (η.comp M.restrict)
  have hΔ := (M.chart.separable_map_iff (M.embed.comp M.restrict)).2 (.mk0 _
    ((map_ne_zero_iff _ M.injective).2 (M.restrict_chart_boundary.trans_ne M.boundary_ne_zero)))
  have j := M.presentation
  rw [← Slice.fibre_eq_chart_fibre] at hW
  rw [← hη, AlgHom.comp_assoc, AlgHom.comp_toRingHom, ← Polynomial.map_map] at hΔ
  rw [← hη, Slice.fibre, AlgHom.comp_toRingHom, ← Cover.map_map] at j
  obtain ⟨W, j', hW', hQ, -⟩ := hι.exists_stable_model (T := w.trait) hW hΔ j
  obtain ⟨V, T, φ, θ, e, r, hθ, rfl, rfl, -, H⟩ := M.toSlice.exists_kummer w.trait hc hW' hΔ hQ
  rw [Slice.fibre_eq_chart_fibre] at hW'
  obtain ⟨hi, j, h⟩ := exists_localModel_of_trait T.slice hθ
    (T.slice.restrict_chart_boundary ▸ V.boundary_ne_zero_of_separable w.trait hW' hΔ) j'
  exact ⟨⟨_, _, hi, j⟩, φ, e, r, h, hη, H⟩

end LocalModel
end GenericCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli
