import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

namespace ArtinAllFieldsLemmas.KatzArtinLValues

theorem totallyComplex {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E]
    {ιE : E →+* ℂ} (h : ArtinAllFieldsProofs.Z.Std ι E ιE) (K : Type) [Field K] [NumberField K] [Algebra E K] :
    IsTotallyComplex K :=
  haveI := h.imag
  isTotallyComplex_of_algebra E K

theorem finite_of_card {α : Type} {n : ℕ} (hn : 0 < n) (h : Nat.card α = n) : Finite α :=
  Nat.finite_of_card_ne_zero (by omega)

theorem combine {α : Type} [Finite α] (u a b : ℂ) (f g : α → ℂ) (ha : a = ∏ᶠ i, f i) (hb : b = u * ∏ᶠ i, g i) :
    a * b = u * ∏ᶠ i, f i * g i := by
  rw [ha, hb, finprod_mul_distrib (Set.toFinite _) (Set.toFinite _), mul_left_comm]

end ArtinAllFieldsLemmas.KatzArtinLValues

open ArtinAllFieldsLemmas.KatzArtinLValues in
theorem ArtinAllFieldsProofs.Z.B.headLJoin_holds : ArtinAllFieldsProofs.Z.B.HeadLJoin := by
  unfold ArtinAllFieldsProofs.Z.B.HeadLJoin
  intro hC hE hG hR hT p _ ι E _ _ ιE hStd K _ _ _ K₁ _ _ _ _ _ hAb
  obtain ⟨u, hu, hGam⟩ := hG hR hT p ι E ιE hStd K K₁ hAb
  refine ⟨u, hu, fun S hS hU N hN => ?_⟩
  have hc := hC hR p K K₁ hAb (totallyComplex hStd K) S hS.finite hU N hN
  haveI := finite_of_card Module.finrank_pos hc
  refine ⟨hc, fun χ k hχ hk => ?_⟩
  filter_upwards [hE hR p ι E ιE hStd K K₁ hAb S hS hU N hN χ k hχ hk,
    hGam S hS hU N hN χ k hχ hk] with s h1 h2
  exact combine u _ _ _ _ h1 h2
