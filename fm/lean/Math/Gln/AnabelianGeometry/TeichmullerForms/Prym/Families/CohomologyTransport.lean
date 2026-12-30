import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.NearbyFibreFunctions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families
open Moduli Series Polynomial Topology Filter

variable {G : Type} [Group G] [Fintype G] {n d : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] {W : Cover G n A}
  {Δ : A[X]} (t : (Fin d → ℂ) → A →+* ℂ) (z₀ : Fin d → ℂ)

variable (W Δ) in
structure Transport where
  map : ∀ z, (Point (W.map (t z₀)) (Δ.map (t z₀)) → ℂ × ℂ) →+ Point (W.map (t z)) (Δ.map (t z)) → ℂ × ℂ
  map_self : ∀ α ∈ cocycles _ _, map z₀ α = α
  map_mem : ∀ α ∈ cocycles _ _, ∀ᶠ z in 𝓝 z₀, map z α ∈ cocycles _ _
  map_deck : ∀ α ∈ cocycles _ _, ∀ γ : G, ∀ᶠ z in 𝓝 z₀, map z (α ∘ deck γ) = map z α ∘ deck γ
  cup_map : ∀ α ∈ cocycles _ _, ∀ β ∈ cocycles _ _, ∀ᶠ z in 𝓝 z₀, cup (map z α) (map z β) = cup α β
  analyticAt : ∀ α ∈ cocycles _ _, ∀ u ∈ etaleRing W Δ,
    AnalyticAt ℂ (fun z => period (map z α) (Series.map (t z) u)) z₀
  fderiv_eq : ∀ (ζ : Fin d → ℂ) (δ : A →+ ℂ), (∀ a, δ a = fderiv ℂ (fun z => t z a) z₀ ζ) → ∀ u ∈ etaleRing W Δ,
    mapCoeff δ u ∈ etaleRing (W.map (t z₀)) (Δ.map (t z₀)) ∧ ∀ α ∈ cocycles _ _,
      fderiv ℂ (fun z => period (map z α) (Series.map (t z) u)) z₀ ζ = period α (mapCoeff δ u)

theorem nonempty_transport (hW : W.IsAdmissible Δ) (ht : ∀ a, AnalyticAt ℂ (fun z => t z a) z₀) :
    Nonempty (Transport W Δ t z₀) := by
  obtain ⟨S⟩ := Etale.nonempty_separator (Etale.etale_lineMap hW)
  exact ⟨{
    map z := .mk' (Etale.carry S (t z) 0) (Etale.carry_add S)
    map_self _ _ := Etale.carry_self S hW.monic
    map_mem := fun _ ⟨_, h⟩ => (Etale.isLogDerivative_carry S hW ht h).mono fun _ h => ⟨_, h⟩
    map_deck := fun _ ⟨_, h⟩ => Etale.carry_deck S hW ht h
    cup_map := fun _ ⟨_, h⟩ β _ => Etale.cup_carry S hW ht h β
    analyticAt := fun _ ⟨_, h⟩ u hu => (Etale.analyticAt_period S hW ht h ⟨u, hu⟩).1
    fderiv_eq ζ δ hδ u hu := ⟨Etale.mapCoeff_mem hW (Etale.leibniz_of_fderiv ht hδ) ⟨u, hu⟩,
      fun _ ⟨_, h⟩ => (Etale.analyticAt_period S hW ht h ⟨u, hu⟩).2 ζ δ hδ⟩ }⟩

end MainClauses.AnabelianReciprocity.Forms.Prym.Families
