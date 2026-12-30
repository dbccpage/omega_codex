import Gln.ArtinConjecture.GaloisFields.FieldTheory.CyclicTowers.TotallyComplexChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerPolynomials.SatakeParameters
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerBaseChangeForm
open DworkFamily.St (Fld Qb Gal AbsGaloisRat)
open ArtinGalois.Pair (EqAtAlmostAllPlaces isobaricSumDatum cuspFormDatum Near sat ps)
open ArtinGaloisProofs.WeakTransferDataEquality (tot isobaric_satake_iff sumDatum_eq_powerSum_total sat_eq sat_spec sat_zero eq_of_ps)


theorem inf_part {K' : Fld} [NumberField K'] {N : ℕ} (pos : 0 < N) {φ' : RamanujanSelberg.G K' N → ℂ} (c' : RamanujanSelberg.IsCuspForm φ')
    (s' : ArtinGalois.Aut.Sph φ') (S : RamanujanSelberg.RealIsobaricSum K') (hu : S.Unitary) (hrk : S.rank = N)
    (hS : ∀ᶠ w in cofinite, ∃ c, S.HasIsobaricSatakeParameters w c ∧ RamanujanSelberg.Sat w φ' c) (σ' : K' →+* ℂ) (L : Multiset ℂ)
    (hL : S.HasIsobaricInfinitesimalCharacter σ' L) : ∃ ψ : RamanujanSelberg.G K' N → ℂ, RamanujanSelberg.IsCuspForm ψ ∧
      (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ' a → RamanujanSelberg.Sat v ψ a) ∧ RamanujanSelberg.HasInfinitesimalCharacter σ' ψ L := by
  have hsph : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ := fun i => hS.mono fun w ⟨c, h, _⟩ => ((isobaric_satake_iff hu w c).1 h).1 i
  let S1 : RamanujanSelberg.RealIsobaricSum K' := ⟨1, fun _ => ⟨N, pos, φ', c'⟩, fun _ => 0⟩
  have hAE : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum S1) := by
    filter_upwards [hS] with w ⟨c, h1, h2⟩ m _
    rw [sumDatum_eq_powerSum_total hu, sumDatum_eq_powerSum_total (S := S1) (fun _ => rfl)]
    have e1 := ((isobaric_satake_iff hu w c).1 h1).2
    have e2 : tot S1 w = c := by
      rw [← sat_eq ⟨N, pos, φ', c'⟩ h2]
      simp [tot, S1]
    rw [← e1, e2]
  obtain ⟨e, he⟩ := ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric S S1 hsph (fun _ => s') hAE
  set i0 := e.symm 0
  have uniq : ∀ j, j = i0 := fun j => e.injective (Subsingleton.elim _ _)
  obtain ⟨b, hb, hLb⟩ := hL
  have hL' : L = b i0 := by
    rw [hLb, Finset.sum_eq_single i0 (fun j _ hj => absurd (uniq j) hj) (by simp)]
    simp [hu i0]
  have hn : (S.f i0).n = N := by
    rw [← hrk, RamanujanSelberg.RealIsobaricSum.rank, Finset.sum_eq_single i0 (fun j _ hj => absurd (uniq j) hj) (by simp)]
  have key : ∀ g : RamanujanSelberg.Form K', g.n = N → ArtinGalois.Aut.Sph g.φ → Near g ⟨N, pos, φ', c'⟩ → RamanujanSelberg.HasInfinitesimalCharacter σ' g.φ L →
      ∃ ψ : RamanujanSelberg.G K' N → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ' a → RamanujanSelberg.Sat v ψ a) ∧
        RamanujanSelberg.HasInfinitesimalCharacter σ' ψ L := by
    rintro ⟨n, gp, ψ, gc⟩ hn hs hnear hinf
    dsimp only at hn
    subst hn
    refine ⟨ψ, gc, ?_, hinf⟩
    filter_upwards [hnear, hs] with v hv ⟨d, hd⟩ a ha
    have e3 : sat ψ v = sat φ' v :=
      eq_of_ps (sat_zero gc.ne (sat_spec ⟨d, hd⟩)) (sat_zero c'.ne (sat_spec ⟨a, ha⟩)) hv
    rw [sat_eq ⟨_, pos, φ', c'⟩ ha] at e3
    rw [← e3]
    exact sat_spec ⟨d, hd⟩
  exact key (S.f i0) hn (hsph i0) (he i0).2 (hL' ▸ hb i0)

theorem exists_form_baseChange_tower {K K' : Fld} [NumberField K] [NumberField K'] [IsTotallyComplex K] (hle : K ≤ K')
    (ht : letI := ArtinGalois.alg hle; SolubleTowers.IsTower K K') {N : ℕ} {φ : RamanujanSelberg.G K N → ℂ} {φ' : RamanujanSelberg.G K' N → ℂ}
    (hbc : ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ') (π : ArtinSoluble.Z.Form) (hπ : ArtinGalois.ZW.IsOf π φ) :
    ∃ π' : ArtinSoluble.Z.Form, ArtinGalois.ZW.IsOf π' φ' ∧ π.IsBC π' := by
  letI := ArtinGalois.alg hle
  have h6 : RamanujanSelberg.BaseChangeExists K K' := ((CyclicBaseChange.baseChangeC K K').1 ht).2
  obtain ⟨c, c', s, s', hb⟩ := hbc
  obtain ⟨pos, cusp, odd, sph, k, inf, rfl⟩ := hπ
  have hinf : ∀ σ' : K' →+* ℂ, ∃ ψ : RamanujanSelberg.G K' N → ℂ, RamanujanSelberg.IsCuspForm ψ ∧
      (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ' a → RamanujanSelberg.Sat v ψ a) ∧
      RamanujanSelberg.HasInfinitesimalCharacter σ' ψ ((k (σ'.comp (algebraMap K K'))).val.map fun z : ℤ => (z : ℂ) - ((0 : ℝ) : ℂ)) := by
    intro σ'
    obtain ⟨ψ0, c0, n0, i0⟩ := inf (σ'.comp (algebraMap K K'))
    obtain ⟨S, hr, hu, hsat, hiS⟩ := h6 ⟨N, pos, ψ0, c0⟩
    refine inf_part pos c' s' S hu hr ?_ σ' _ (hiS σ' _ i0)
    filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (F := K) (K := K') (s.and n0), hb] with w ⟨⟨a, ha⟩, hn⟩ hbw
    exact ⟨_, hsat w a (hn a ha), hbw _ _ a (ArtinGaloisProofs.F8B_loc.ovDeg_under hle w) ha⟩
  let π' : ArtinSoluble.Z.Form := ⟨K', ⟨N, pos, φ', c'⟩, 0, odd, s', fun σ' => k (σ'.comp (algebraMap K K')), hinf⟩
  refine ⟨π', ⟨pos, c', odd, s', _, hinf, rfl⟩, IntermediateField.fixingSubgroup_antitone hle, ?_⟩
  filter_upwards [(ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite K).eventually s, (ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite K').eventually hb]
    with v ⟨a, ha⟩ hv
  have ha' := hv _ _ a (ArtinSoluble.Main.LayerFamilies.ovDeg hle v) ha
  obtain ⟨-, e1, -, -⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt (π := ⟨K, ⟨N, pos, φ, cusp⟩, 0, odd, sph, k, inf⟩) rfl
    (ArtinSoluble.Main.LayerFamilies.satAt cusp s ha)
  obtain ⟨-, e2, -, -⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt (π := π') rfl (ArtinSoluble.Main.LayerFamilies.satAt c' s' ha')
  exact ⟨a, e1, e2⟩

theorem chain_le {F : ℕ → Fld} {e : ℕ → ℕ} {m : ℕ} (hc : ∀ i < m, ArtinGalois.Data.CycExt (e i) (F i) (F (i + 1))) :
    F 0 ≤ F m := by
  have : ∀ i ≤ m, F 0 ≤ F i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => exact fun hi => (ih (by omega)).trans (hc i (by omega)).1
  exact this m le_rfl

end ArtinGaloisProofs.CyclicTowerBaseChangeForm
