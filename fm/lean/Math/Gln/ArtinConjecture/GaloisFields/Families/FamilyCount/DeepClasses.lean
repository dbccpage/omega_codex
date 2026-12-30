import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.LocalCountAtPlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

theorem half_pow (P : ℝ) (hP : 0 ≤ P) (N : ℕ) : (P ^ 2) ^ ((N : ℝ) / 2) = P ^ N := by
  rw [← Real.rpow_natCast P 2, ← Real.rpow_mul hP, ← Real.rpow_natCast P N]
  congr 1
  push_cast
  ring

theorem deepClasses_of (h3 : ArtinGalois.AutomorphicHeckeAnalysis.PolarizationHalfOfPlaces) (h4 : ArtinGalois.AutomorphicHeckeAnalysis.CompEllP) (h5 : ArtinGalois.AutomorphicHeckeAnalysis.LocCountP)
    (h6 : ArtinGalois.AutomorphicHeckeAnalysis.TwFibreP) : ArtinGalois.AutomorphicHeckeAnalysis.DeepClassesP := by
  intro pr k _ _ hk Tw
  have tr := tree_of_prem pr
  have e1 : ArtinGalois.EllipticPrimeRank.E1 := pr.e1
  obtain ⟨H, hHS, hcov, hT, hH⟩ := h3 pr k hk Tw
  have hN : 1 ≤ Tw.N := Tw.prime.one_lt.le
  have hloc := fun w : RamanujanSelberg.Pl k => h5 e1 (LocalCorrespondence.lf w) Tw.N hN
  choose Cw hCw using hloc
  obtain ⟨M, hM⟩ := h6 pr k hk Tw H hHS hcov
  refine ⟨(⌈M⌉₊ : ℝ) * ∏ w ∈ H, max (Cw w) 0, fun e s hs hsep => ?_⟩
  have key := pigeon s (fun a b => ∀ w ∈ H, UnramifiedTwistEquivalentAt Tw e w a b)
    (fun a ha w hw => rw_refl tr w)
    (fun a ha b hb h w hw => rw_symm (h w hw))
    (fun a ha b hb c hc h h' w hw => rw_trans tr (hs hb) (h w hw) (h' w hw))
    (∏ w ∈ H, (max (Cw w) 0 * RamanujanSelberg.q w ^ (e * Tw.N))) M
    (fun u hu hp => prod_count u H (fun w a b => UnramifiedTwistEquivalentAt Tw e w a b) (fun w hw a ha => rw_refl tr w)
        (fun w hw a ha b hb h => rw_symm h) (fun w hw a ha b hb c hc h h' => rw_trans tr (hs (hu hb)) h h')
        hp _ (fun w hw v hv hpv => (loc_count pr h4 hk (hHS hw) (hCw w e) v
          ((Finset.coe_subset.2 (hv.trans hu)).trans hs) hpv).trans (by
            have : (0 : ℝ) ≤ RamanujanSelberg.q w ^ (e * Tw.N) := by unfold RamanujanSelberg.q; positivity
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) this)))
    (fun u hu hp => hM e u ((Finset.coe_subset.2 hu).trans hs)
        (fun a ha b hb => twAt_of tr (hs (hu ha)) (hs (hu hb)) (hp a ha b hb))
        (fun a ha b hb h => hsep a (hu ha) b (hu hb) h))
  have hP : 0 ≤ ∏ w ∈ H, RamanujanSelberg.q w ^ e := Finset.prod_nonneg fun w _ => by unfold RamanujanSelberg.q; positivity
  calc (s.card : ℝ) ≤ (⌈M⌉₊ : ℝ) * ∏ w ∈ H, (max (Cw w) 0 * RamanujanSelberg.q w ^ (e * Tw.N)) := key
    _ = (⌈M⌉₊ : ℝ) * (∏ w ∈ H, max (Cw w) 0) * (∏ w ∈ H, RamanujanSelberg.q w ^ e) ^ Tw.N := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_pow]
        simp only [pow_mul]
        ring
    _ = (⌈M⌉₊ : ℝ) * (∏ w ∈ H, max (Cw w) 0) * Tw.T e ^ ((Tw.N : ℝ) / 2) := by
        rw [hT e, half_pow _ hP]

end ArtinGaloisProofs.FamilyCount
