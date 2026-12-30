import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.SatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)

theorem baseChangeUnramifiedOfMultOne_holds : BaseChangeUnramifiedOfMultOne := by
  intro _ hI hL K K' _ _ _ h l σ η hl hc _ _ _ n φ φ' hbc w' w f a hov hs
  letI := ArtinGaloisProofs.F8B_loc.alg h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨ψ, -, -, hψ⟩ := hs
    have ha : a = 0 := Multiset.card_eq_zero.1 hψ.1
    subst ha
    rw [Multiset.map_zero]
    exact ⟨φ', ArtinGaloisProofs.F8B_loc.cuspForm_mem_formSpace_self hbc.2.1 hbc.2.2.2.1, hbc.2.1.ne, ArtinGaloisProofs.F8B_loc.sat_zero w' φ'⟩
  · have hcu : IsAlmostSphericalCuspForm φ := ⟨hbc.1, hbc.2.2.1⟩
    obtain ⟨-, -, ψ, -, hψc, hψs⟩ := hI K n φ hn hcu
    obtain ⟨S, hSr, hSu, hSs, -⟩ := ArtinGaloisProofs.F8B_loc.c6 h hl hc ⟨n, hn, ψ, hψc.1⟩
    change S.rank = n at hSr
    have hu : w'.under (𝓞 K) = w := HeightOneSpectrum.ext (ArtinGaloisProofs.F8B_loc.under_of_liesOver h hov.1)
    have hf := ArtinGaloisProofs.F8B_loc.f_eq h hov
    have hw' : S.HasIsobaricSatakeParameters w' (a.map (· ^ f)) := by
      rw [hf]
      exact hSs w' a (by rw [hu]; exact hψs w a hs)
    have hae : ∀ᶠ u : RamanujanSelberg.Pl K' in cofinite, ∀ b, RamanujanSelberg.Sat u φ' b → S.HasIsobaricSatakeParameters u b := by
      filter_upwards [hbc.2.2.2.2, ArtinGaloisProofs.F8B_loc.ev_under h hbc.2.2.1] with u h1 hc1 b hb
      obtain ⟨c, hc'⟩ := hc1
      have h2 := h1 _ _ c (ArtinGaloisProofs.F8B_loc.ovDeg_under h u) hc'
      rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hbc.2.1.ne hb h2]
      exact hSs u c (hψs _ c (ArtinGaloisProofs.F8B_loc.satAt_self hbc.1 hbc.2.2.1 hc'))
    have hmem : ∀ j, ArtinGalois.Aut.Sph (S.f j).φ := by
      intro j
      filter_upwards [ArtinGaloisProofs.F8B_loc.ev_under h hψc.2] with u hc1
      obtain ⟨c, hc'⟩ := hc1
      obtain ⟨b, hb, -⟩ := hSs u c hc'
      exact ⟨b j, hb j⟩
    have hr : S.r = 1 := by
      by_contra hne
      rcases Nat.lt_or_ge S.r 2 with h2 | h2
      · have h0 : S.r = 0 := by omega
        have hS := hSr
        rw [RamanujanSelberg.RealIsobaricSum.rank, Finset.univ_eq_empty_iff.2 (by rw [h0]; infer_instance), Finset.sum_empty] at hS
        omega
      · exact hL K' ⟨n, hn, φ', hbc.2.1⟩ S hbc.2.2.2.1 hmem h2 hae
    have hsat1 : ∀ u b, S.HasIsobaricSatakeParameters u b → RamanujanSelberg.Sat u (S.f ⟨0, by omega⟩).φ b :=
      fun u b hb ↦ ArtinGaloisProofs.F8B_loc.satake_of_isobaric_one_member_unitary S hr hSu hb
    have hn0 : (S.f ⟨0, by omega⟩).n = n := by
      rw [← hSr, RamanujanSelberg.RealIsobaricSum.rank, Fintype.sum_eq_single ⟨0, by omega⟩ (fun i hi ↦ absurd (Fin.ext (by have := i.2; omega)) hi)]
    rcases hg : S.f ⟨0, by omega⟩ with ⟨m, hm, χ, hχ⟩
    rw [hg] at hn0 hsat1
    dsimp only at hn0 hsat1
    subst hn0
    exact ⟨χ, Submodule.subset_span ⟨hbc.2.2.2.1, hχ, hae.mono fun u hu b hb ↦ hsat1 u b (hu b hb)⟩, hχ.ne,
      hsat1 w' _ hw'⟩

theorem baseChangeLocalOfFiniteInfinite_holds : BaseChangeLocalOfFiniteInfinite := by
  intro hF hB K K' _ _ _ h l σ η hl hc h1 h2 h3 n
  exact ⟨fun φ φ' hb ↦ ⟨hF K K' h l σ η hl hc h1 h2 h3 n φ φ' hb, (hB K K' h l σ η hl hc h1 h2 h3 n).1 φ φ' hb⟩,
    (hB K K' h l σ η hl hc h1 h2 h3 n).2⟩

end ArtinGalois.Fam
