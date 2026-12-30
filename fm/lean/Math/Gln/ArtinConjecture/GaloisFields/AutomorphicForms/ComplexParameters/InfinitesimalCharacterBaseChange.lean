import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.SatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.all false
noncomputable section
namespace ArtinGaloisProofs.F8B_inf
open DworkFamily.St (Fld)

theorem exists_baseChange_rep_infChar {K K' : Fld} [NumberField K] [NumberField K'] [IsTotallyComplex K] (h : K ≤ K') {l : ℕ}
    (hl : l.Prime) (hc : ArtinGalois.Data.CycExt l K K') (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) {n : ℕ} (hn : 0 < n)
    {φ : RamanujanSelberg.G K n → ℂ} {φ' : RamanujanSelberg.G K' n → ℂ} (hbc : ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ') :
    ∃ (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (π' : AutomorphicRepresentationsGL.Cusp K' (Fin n)), π.Unitary ∧ π'.Unitary ∧
      (∀ w hw P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P ↔ P = qC π w hw) ∧ (∀ w hw P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ' P ↔ P = qC π' w hw) ∧
      ∀ τ : K' →+* ℂ, π'.inf τ = π.inf (ArtinGalois.Fam.rs h τ) := by
  letI := ArtinGaloisProofs.F8B_loc.alg h
  obtain ⟨π, hu, hP, -, χ, hcχ, hsχ, hev, hinf⟩ := core hn φ hbc.1 hbc.2.2.1
  obtain ⟨S, hSr, hSu, hSs, hSi⟩ := ArtinGaloisProofs.F8B_loc.c6 h hl hc ⟨n, hn, χ, hcχ⟩
  change S.rank = n at hSr
  have hae : ∀ᶠ u : RamanujanSelberg.Pl K' in cofinite, ∀ b, RamanujanSelberg.Sat u φ' b → S.HasIsobaricSatakeParameters u b := by
    filter_upwards [hbc.2.2.2.2, ArtinGaloisProofs.F8B_loc.ev_under h (hbc.2.2.1.and hev)] with u h1 hc1 b hb
    obtain ⟨⟨c, hc'⟩, hiff⟩ := hc1
    have h2 := h1 _ _ c (ArtinGaloisProofs.F8B_loc.ovDeg_under h u) hc'
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hbc.2.1.ne hb h2]
    exact hSs u c ((hiff c).1 hc')
  have hmem : ∀ j, ArtinGalois.Aut.Sph (S.f j).φ := by
    intro j
    filter_upwards [ArtinGaloisProofs.F8B_loc.ev_under h hsχ] with u hc1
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
  have hinf1 : ∀ τ l, S.HasIsobaricInfinitesimalCharacter τ l → RamanujanSelberg.HasInfinitesimalCharacter τ (S.f ⟨0, by omega⟩).φ l := by
    rintro τ l ⟨b, hb, rfl⟩
    rw [Fintype.sum_eq_single ⟨0, by omega⟩ (fun i hi ↦ absurd (Fin.ext (by have := i.2; omega)) hi), hSu]
    simpa using hb ⟨0, by omega⟩
  have hs0 := hmem ⟨0, by omega⟩
  have hn0 : (S.f ⟨0, by omega⟩).n = n := by
    rw [← hSr, RamanujanSelberg.RealIsobaricSum.rank, Fintype.sum_eq_single ⟨0, by omega⟩ (fun i hi ↦ absurd (Fin.ext (by have := i.2; omega)) hi)]
  rcases hg : S.f ⟨0, by omega⟩ with ⟨m, hm, χ0, hχ0⟩
  rw [hg] at hn0 hsat1 hinf1 hs0
  dsimp only at hn0 hsat1 hinf1 hs0
  subst hn0
  have hiff : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ' a ↔ RamanujanSelberg.Sat u χ0 a := by
    filter_upwards [hae, hbc.2.2.2.1] with u hu hc1 a
    obtain ⟨c, hc'⟩ := hc1
    refine ⟨fun ha => hsat1 u a (hu a ha), fun ha => ?_⟩
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hχ0.ne ha (hsat1 u c (hu c hc'))]
    exact hc'
  have hsp := ArtinGaloisProofs.StepInfinitesimalCharacter.sp_eq hbc.2.2.2.1 hs0 hiff
  obtain ⟨π', hu', hP', hl', -⟩ := core hm χ0 hχ0 hs0
  refine ⟨π, π', hu, hu', hP, fun w hw P => ?_, fun τ => hl' τ _ (hinf1 τ _ (hSi τ _ (hinf (ArtinGalois.Fam.rs h τ))))⟩
  unfold ArtinGalois.Aut.HasComplexLocalParameter
  rw [hsp]
  exact hP' w hw P

end ArtinGaloisProofs.F8B_inf
