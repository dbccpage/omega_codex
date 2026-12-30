import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlacesAbove

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationFiniteSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

theorem main : St_fs := by
  intro F K _ _ _ _ _ v
  have hfin : {w : Pl K | w.under (𝓞 F) = v}.Finite :=
    (PlacesAbove₅.finite_over ({v} : Finset (Pl F))).subset fun w hw => by simpa using hw
  refine ⟨hfin, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_attach]
  let i : {w // w ∈ hfin.toFinset} → v.asIdeal.primesOver (𝓞 K) := fun w =>
    ⟨w.1.asIdeal, w.1.isPrime, ⟨congrArg (fun z : Pl F => z.asIdeal) (hfin.mem_toFinset.1 w.2).symm⟩⟩
  have hi : Function.Injective i := fun a b hab =>
    Subtype.ext (HeightOneSpectrum.ext (congrArg (fun z => z.1) hab))
  have h1 := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 K)
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← h1]
  calc ∑ w ∈ hfin.toFinset.attach, w.1.asIdeal.inertiaDeg (𝓞 F)
      = ∑ q ∈ hfin.toFinset.attach.image i, q.1.inertiaDeg (𝓞 F) :=
        (Finset.sum_image (f := fun q : v.asIdeal.primesOver (𝓞 K) => q.1.inertiaDeg (𝓞 F)) fun a _ b _ h => hi h).symm
    _ ≤ ∑ q : v.asIdeal.primesOver (𝓞 K), q.1.inertiaDeg (𝓞 F) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := Finset.sum_le_sum fun q _ => by
        haveI := q.2.1
        exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)

end GeneralLinearForms.Proofs₂.SeparationFiniteSets
