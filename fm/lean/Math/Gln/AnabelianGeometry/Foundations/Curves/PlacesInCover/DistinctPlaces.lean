import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlacesInCover.FinitePoles

noncomputable section
open Classical

namespace PadicSections.G.PlaceComapCount
open PadicSections.B

variable {Ω F F' F'' : Type} [Field Ω] [Field F] [Field F'] [Field F''] [Algebra Ω F] [Algebra Ω F']
  [Algebra Ω F''] [Algebra F F'] [Algebra F F''] [IsScalarTower Ω F F'] [IsScalarTower Ω F F'']

theorem card_eq [CharZero F] [FiniteDimensional F F'] [FiniteDimensional F F''] {d : ℕ}
    (eF : Fin d → (F' →ₐ[F] F'')) (hbij : Function.Bijective eF) (hd : 0 < d)
    (hfix : ∀ a : F'', (∀ σ : F'' ≃ₐ[F] F'', σ a = a) → a ∈ Set.range (algebraMap F F'')) :
    d = Module.finrank F F' := by
  have : IsGalois F F'' := IsGalois.of_fixedField_eq_bot F F'' (by
    rw [eq_bot_iff]
    intro a ha
    rw [IntermediateField.mem_fixedField_iff] at ha
    obtain ⟨b, hb⟩ := hfix a fun σ => ha σ (Subgroup.mem_top σ)
    exact IntermediateField.mem_bot.2 ⟨b, hb⟩)
  have h1 := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin] at h1
  rw [h1, AlgHom.card_of_splits F F' F'' fun x => ?_]
  rw [← minpoly.algHom_eq (eF ⟨0, hd⟩) (eF ⟨0, hd⟩).injective x]
  exact Normal.splits inferInstance _

theorem dist [IsAlgClosed Ω] (hF' : IsFunField Ω F') {d : ℕ} (e : Fin d → (F' →ₐ[Ω] F'')) (θ : F')
    (R : ValuationSubring F'') (h1 : ∀ k, e k θ ∈ R)
    (h2 : ∀ k j, k ≠ j → R.valuation (e k θ - e j θ) = 1)
    (W : Fin d → HPlace Ω F') (hW : ∀ k, (W k).1 = R.comap (e k).toRingHom) :
    Function.Injective fun k => R.comap (e k).toRingHom := by
  intro k j hkj
  by_contra hne
  have hθ : θ ∈ (W k).1 := by rw [hW k, ValuationSubring.mem_comap]; exact h1 k
  obtain ⟨a, ha⟩ := PadicSections.G.ModCC1A.valAt_exists hF' (W k) θ
  have hk := ha.1 hθ
  rw [hW k] at hk
  have hj := hk
  simp only at hkj
  rw [hkj] at hj
  have hk' := lt_one_comap R _ _ hk
  have hj' := lt_one_comap R _ _ hj
  have hs : ∀ i, (e i).toRingHom (θ - algebraMap Ω F' a) = e i θ - algebraMap Ω F'' a := fun i => by
    show e i (θ - algebraMap Ω F' a) = _
    rw [map_sub, AlgHom.commutes]
  rw [hs] at hk' hj'
  have hsub : e k θ - e j θ = (e k θ - algebraMap Ω F'' a) - (e j θ - algebraMap Ω F'' a) :=
    (sub_sub_sub_cancel_right _ _ _).symm
  have hlt : R.valuation (e k θ - e j θ) < 1 := by
    rw [hsub]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hk' hj')
  rw [h2 k j hne] at hlt
  exact lt_irrefl _ hlt

end PadicSections.G.PlaceComapCount
