import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.ShiftMultisets
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entLocC
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par

theorem two_card {K : Type} [Field K] [NumberField K] (hK : ∀ w : InfinitePlace K, ¬ w.IsReal) :
    2 * Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  have h0 : InfinitePlace.nrRealPlaces K = 0 := by
    have : IsTotallyComplex K := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 (hK w)⟩
    exact NumberField.nrRealPlaces_eq_zero_iff.2 this
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h0, zero_add,
    ← InfinitePlace.card_add_two_mul_card_eq_rank, h0, zero_add]

theorem deg_tower {k K : DworkFamily.St.Fld} [NumberField k] [NumberField K] (h : k ≤ K) :
    letI := ArtinGalois.alg h
    Module.finrank ℚ k * Module.finrank k K = Module.finrank ℚ K := by
  let _ := ArtinGalois.alg h
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact Module.finrank_mul_finrank ℚ k K

theorem sum_inj {m r : ℕ} (c : Fin m → Fin r) (hc : Function.Injective c) (g : Fin r → ℕ) :
    ∑ i, g (c i) ≤ ∑ j, g j := by
  have e : ∑ i, g (c i) = ∑ j ∈ Finset.univ.map ⟨c, hc⟩, g j := by rw [Finset.sum_map]; rfl
  rw [e]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end ArtinGaloisProofs.entLocC
