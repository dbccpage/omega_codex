import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.LocalConditions.PlaceUniquenessStatement

set_option autoImplicit false

open scoped NumberField
open NumberField DworkFamily.St IsDedekindDomain
open LocalCorrespondence (lf)

noncomputable section

namespace ArtinAllFieldsLemmas.ContinuousExtensionPlaceUniqueness

theorem norm_lt_one {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] {τ : K →+* Ql p} {v : RamanujanSelberg.Pl K}
    (h : ∃ τ' : (lf v).K →+* Ql p, Continuous τ' ∧ τ'.comp (algebraMap K (lf v).K) = τ)
    {a : 𝓞 K} (ha : a ∈ v.asIdeal) : ‖τ (algebraMap (𝓞 K) K a)‖ < 1 := by
  obtain ⟨τ', hc, rfl⟩ := h
  have hx : ‖algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a)‖ < 1 :=
    (FinitePlace.norm_lt_one_iff_mem (K := K) v a).2 ha
  have h2 := ((hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx))
  rw [map_zero] at h2
  refine tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 ?_
  exact h2.congr fun n => map_pow τ' _ n

theorem place_eq_of_continuous_extension {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] {τ : K →+* Ql p} {v w : RamanujanSelberg.Pl K}
    (hv : ∃ τ' : (lf v).K →+* Ql p, Continuous τ' ∧ τ'.comp (algebraMap K (lf v).K) = τ)
    (hw : ∃ τ' : (lf w).K →+* Ql p, Continuous τ' ∧ τ'.comp (algebraMap K (lf w).K) = τ) : v = w := by
  by_contra hne
  have hsup : v.asIdeal ⊔ w.asIdeal = ⊤ :=
    v.isMaximal.coprime_of_ne w.isMaximal fun e => hne (HeightOneSpectrum.ext e)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hsup ▸ (Submodule.mem_top : (1 : 𝓞 K) ∈ ⊤))
  have h1 := norm_lt_one hv ha
  have h2 := norm_lt_one hw hb
  have h := (IsUltrametricDist.norm_add_le_max (τ (algebraMap (𝓞 K) K a)) (τ (algebraMap (𝓞 K) K b))).trans_lt
    (max_lt h1 h2)
  rw [← map_add, ← map_add, hab, map_one, map_one, norm_one] at h
  exact lt_irrefl 1 h

end ArtinAllFieldsLemmas.ContinuousExtensionPlaceUniqueness

theorem ArtinAllFieldsProofs.Top.placeUnique_holds : ArtinAllFieldsProofs.Top.PlaceUnique := by
  unfold ArtinAllFieldsProofs.Top.PlaceUnique
  intro p _ K _ τ v w hv hw
  exact ArtinAllFieldsLemmas.ContinuousExtensionPlaceUniqueness.place_eq_of_continuous_extension hv hw
