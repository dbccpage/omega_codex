import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationPowerSumLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

theorem bind_one (a : Multiset ℂ) : a.bind (Polynomial.nthRoots 1) = a := by
  have h : (Polynomial.nthRoots 1 : ℂ → Multiset ℂ) = fun z => {z} := by
    funext z
    simp [Polynomial.nthRoots, Polynomial.roots_X_sub_C]
  rw [h, Multiset.bind_singleton, Multiset.map_id']

theorem main : St_em → DegreeOnePlaceGaloisEmbeddings := by
  intro hem F K M _ _ _ _ _ _ _ _ _ o N₁ SM hS u hu hp b
  obtain ⟨hb, _, hpl⟩ := hem F K M o N₁ SM hS u hu hp
  unfold WhittakerExponentBound.ind
  have h1 : (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = u.under (𝓞 F)}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))
      = ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = u.under (𝓞 F)}, b w := by
    refine finsum_mem_congr rfl (fun w hw => ?_)
    have h := hpl w hw
    unfold HasResidueDegreeOne at h
    rw [h, bind_one]
  rw [h1, ← finsum_mem_eq_of_bijOn (fun g : K →ₐ[F] M => gU g u) hb (fun g _ => rfl), finsum_mem_univ, finsum_eq_sum_of_fintype]

end GeneralLinearForms.Proofs₂.SeparationPowerSumLemma
