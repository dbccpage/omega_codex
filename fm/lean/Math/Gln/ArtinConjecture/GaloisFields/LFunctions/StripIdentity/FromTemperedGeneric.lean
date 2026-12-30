import Gln.ArtinConjecture.GaloisFields.LFunctions.StripIdentity.LocalRatio
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.StripIdentityTempered
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StripIdentityFromTemperedGeneric
open ArtinGaloisProofs.StripRatioFactors
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem strip_body (hPG : ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.ParGen) (hGU : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.GamUnr2) (hTG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.TemperedIsGeneric) (hRP : RootsPt) (hRB : RootBd) (hEI : ExpId)
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (r : ℕ) (hr : r ≤ R) (hr1 : 0 < r) (hrn : r ≤ 2 * n + 1) (hn : 1 ≤ n)
    (hSR : ∀ π : (base T).Form, (base T).rank ((base T).star π) = (base T).rank π)
    (hprob : ∀ w, IsProbabilityMeasure ((W0 T Tw n gc).hμ w)) :
    StripIdB T gc g R n O κ Tw S r := by
  intro i μ hoff f hf1 hf2 hpure v hv c t
  have hbd := bd hRB T hr hSR c v.1
  have hfm : Measurable (f v) := f_meas (W0 T Tw n gc) hn i μ f hf1 hf2 v
  refine ⟨?_, ?_⟩
  · intro h a ε rr hL S' hPt σ₁ σb σ₂ hS1 hSb hTrp ω E htest hunif hdual hpex
    obtain ⟨p, hpm, hpmap, hp⟩ := hpex
    have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
    have hPG' := hPG k k' L K hS T r c t S' hPt a ε rr hL (g.Qs v h).w
    have hg1 : σ₁.Generic := (hPG'.1 σ₁ hS1).1
    have hg2 : σ₂.Generic := (hPG'.2 σb σ₂ hSb hTrp).1
    obtain ⟨c₁, e₁, f₁, hG1⟩ := hGU a ε rr hL _ (g.Qs v h).D r σ₁ hg1 hr1
    obtain ⟨c₂, e₂, f₂, hG2⟩ := hGU a ε rr hL _ (g.Qs v h).Dm r σ₂ hg2 hr1
    obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.DeterminantEqualityAllPlaces.exists_phi hL.1 (g.Qs v h).w
    have hRt := hRP k k' L K hS T r c t S' hPt a ε rr hL (g.Qs v h).w
    dsimp only at hRt
    have hF1 := hRt.1 σ₁ hS1 Φ hΦ
    have hF2 := hRt.2 σb σ₂ hSb hTrp Φ hΦ
    have hd1 := ArtinGaloisProofs.CharacterDualTrivial.dual_is (rr _ r σ₁)
    have hd2 := ArtinGaloisProofs.CharacterDualTrivial.dual_is (rr _ r σ₂)
    obtain ⟨ζc, hζc⟩ : ∃ ζc : ℂ, ζc = ((W0 T Tw n gc).ζ i v : ℂ) := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : E.Ω → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ, ∀ o, Z o = ζc • (p o).val.val :=
      ⟨_, fun _ => rfl⟩
    have hZu : ∀ o, Z o ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := fun o => by
      rw [hZ, hζc]; exact smul_unitary _ (Circle.norm_coe _) _ (p o).val.2
    obtain ⟨ts, hts⟩ : ∃ ts : E.Ω → Multiset ℂ, ∀ o, ts o = (Z o).charpoly.roots := ⟨_, fun _ => rfl⟩
    obtain ⟨tb, htb'⟩ : ∃ tb : E.Ω → Multiset ℂ, ∀ o, tb o = ((Z o).map (starRingEnd ℂ)).charpoly.roots :=
      ⟨_, fun _ => rfl⟩
    have htb : ∀ o, (ts o).map (·⁻¹) = tb o := fun o => by rw [hts, htb']; exact roots_inv_eq _ (hZu o)
    have hprod : ∀ o, (ts o).prod = ζc ^ (2 * n + 1) := by
      intro o
      rw [hts, prod_roots, hZ, Matrix.det_smul, Fintype.card_fin, ArtinGaloisProofs.SystemCentralCharacter.grpDet n _ (p o), mul_one]
    have hprodb : ∀ o, (tb o).prod = (ζc ^ (2 * n + 1))⁻¹ := by
      intro o; rw [← htb, Multiset.prod_map_inv, Multiset.map_id', hprod]
    have hts_ne : ∀ o, ∀ x ∈ ts o, x ≠ 0 := fun o x hx => root_ne _ (hZu o) (hts o ▸ hx)
    have htb_ne : ∀ o, ∀ x ∈ tb o, x ≠ 0 := by
      intro o x hx; rw [← htb] at hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact inv_ne_zero (hts_ne o y hy)
    have hcard : ∀ o, (ts o).card = 2 * n + 1 := fun o => by rw [hts, card_roots]
    have hcardb : ∀ o, (tb o).card = 2 * n + 1 := fun o => by rw [← htb, Multiset.card_map, hcard]
    have hunr1 : ∀ o, IsUnramifiedWithPowerSums (E.τ₁ o) (psum (ts o)) := by
      intro o
      have e : psum (ts o) = fun m => ((Z o) ^ m).trace := funext fun m => by rw [hts]; exact psum_roots _ m
      rw [e, hZ, hζc]; exact (hp o).2
    have galoisSubgroup_isOpen := fun o => hG1 (2 * n + 1) (E.τ₁ o) (ts o) hrn
      (hTG a ε rr hL _ _ (E.τ₁ o) (Nat.succ_pos _) (E.temp a ε rr hL o).1) (hcard o) (hts_ne o) (E.temp a ε rr hL o).1 (hunr1 o)
    have hunr2 : ∀ o, IsUnramifiedWithPowerSums (E.τ₂ o) (psum (tb o)) := by
      intro o; rw [← htb]; exact (galoisSubgroup_isOpen o).2.2 (E.τ₂ o) (hdual o)
    have hG2o := fun o => hG2 (2 * n + 1) (E.τ₂ o) (tb o) hrn
      (hTG a ε rr hL _ _ (E.τ₂ o) (Nat.succ_pos _) (E.temp a ε rr hL o).2) (hcardb o) (htb_ne o) (E.temp a ε rr hL o).2 (hunr2 o)
    haveI := E.prob
    have hne : Nonempty E.Ω := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h1 := (E.prob).measure_univ
      rw [Set.univ_eq_empty_iff.2 hne, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨o₀⟩ := hne
    have hq0 : (((g.Qs v h).x.q : ℕ) : ℂ) ≠ 0 := by
      rw [q_cast]; exact_mod_cast (q_pos (g.Qs v h).w).ne'
    have hdq : ∀ m : ℂ, Differentiable ℂ fun u : ℂ => (((g.Qs v h).x.q : ℕ) : ℂ) ^ (m * (1 / 2 + u)) :=
      fun m => Differentiable.const_cpow (by fun_prop) (Or.inl hq0)
    refine ⟨fun u => rankinSelbergEpsilon (g.Qs v h).D (E.τ₁ o₀) σ₁ (1 / 2 + u) * rankinSelbergEpsilon (g.Qs v h).Dm (E.τ₂ o₀) σ₂ (1 / 2 + u),
      ?_, ?_, ?_⟩
    · simp only [(galoisSubgroup_isOpen o₀).1, (hG2o o₀).1]
      exact ((differentiable_const _).mul (hdq _)).mul ((differentiable_const _).mul (hdq _))
    · intro o u
      simp only [(galoisSubgroup_isOpen o₀).1, (hG2o o₀).1, (galoisSubgroup_isOpen o).1, (hG2o o).1, hprod, hprodb]
    · intro u hu
      have heps : ∀ o, rankinSelbergEpsilon (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + u) * rankinSelbergEpsilon (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + u) =
          rankinSelbergEpsilon (g.Qs v h).D (E.τ₁ o₀) σ₁ (1 / 2 + u) * rankinSelbergEpsilon (g.Qs v h).Dm (E.τ₂ o₀) σ₂ (1 / 2 + u) := by
        intro o; simp only [(galoisSubgroup_isOpen o₀).1, (hG2o o₀).1, (galoisSubgroup_isOpen o).1, (hG2o o).1, hprod, hprodb]
      have hqc' : (((g.Qs v h).x.q : ℕ) : ℂ) = ((RamanujanSelberg.q (conjOf (g.Qs v h).w) : ℝ) : ℂ) := by
        rw [q_cast, ArtinGaloisProofs.SplitPlacesMass.q_conjOf]
      have hn1 : ∀ o, frobeniusDetProduct (rr _ r σ₁) Φ (ts o) (1 / 2 + u) = localGammaNumerator T c.2.1 t (g.Qs v h).w (ts o) u :=
        fun o => numeratorDet_eq_prod_pairDeterminant _ _ _ _ _ _ _ (q_cast _) hF1.1
      have hn2 : ∀ o, frobeniusDetProduct (rr _ r σ₂) Φ (tb o) (1 / 2 + u) = localGammaNumerator T c.2.1 t (conjOf (g.Qs v h).w) (tb o) u :=
        fun o => numeratorDet_eq_prod_pairDeterminant _ _ _ _ _ _ _ hqc' hF2.1
      have hm : -(1 - (1 / 2 + u)) = u - 1 / 2 := by ring
      have hd1' : ∀ o, dualFrobeniusDetProduct (ArtinGaloisProofs.CharacterDualTrivial.dual (rr _ r σ₁)) Φ (ts o) (1 / 2 + u) =
          localGammaDenominator T c.2.1 t (g.Qs v h).w (ts o) u := fun o => by
        rw [denominatorDet_eq_prod_pairDeterminant _ _ _ _ _ _ _ (q_cast _) (hF1.2 _ hd1), hm]; rfl
      have hd2' : ∀ o, dualFrobeniusDetProduct (ArtinGaloisProofs.CharacterDualTrivial.dual (rr _ r σ₂)) Φ (tb o) (1 / 2 + u) =
          localGammaDenominator T c.2.1 t (conjOf (g.Qs v h).w) (tb o) u := fun o => by
        rw [denominatorDet_eq_prod_pairDeterminant _ _ _ _ _ _ _ hqc' (hF2.2 _ hd2), hm]; rfl
      have hrat : ∀ o, ratio T Tw n gc i v c.2.1 t (Function.update 1 v (p o)) u =
          localGammaNumerator T c.2.1 t (g.Qs v h).w (ts o) u * localGammaNumerator T c.2.1 t (conjOf (g.Qs v h).w) (tb o) u /
            (localGammaDenominator T c.2.1 t (g.Qs v h).w (ts o) u * localGammaDenominator T c.2.1 t (conjOf (g.Qs v h).w) (tb o) u) := by
        intro o
        rw [ratio_split T Tw n gc i v c.2.1 t h (p o) u, hts, htb', hZ, hζc, hw]
      have hint : ∀ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + u) *
            rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + u)) =
          (rankinSelbergEpsilon (g.Qs v h).D (E.τ₁ o₀) σ₁ (1 / 2 + u) * rankinSelbergEpsilon (g.Qs v h).Dm (E.τ₂ o₀) σ₂ (1 / 2 + u) *
            LocalExponentialFactor v (DualShiftDifference (W0 T Tw n gc) c.2.1 t u)) *
          (f v (p o) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ (W0 T Tw n gc) i v (DualShiftDifference (W0 T Tw n gc) c.2.1 t u) (Function.update 1 v (p o))) := by
        intro o
        rw [(galoisSubgroup_isOpen o).2.1 Φ hΦ _ hd1, (hG2o o).2.1 Φ hΦ _ hd2, hn1, hn2, hd1', hd2', (hp o).1]
        have e := hEI k k' L K hS T gc Tw n R r i v c t hv hbd (Function.update 1 v (p o)) u hu
        rw [hrat] at e
        calc _ = f v (p o) * (rankinSelbergEpsilon (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + u) * rankinSelbergEpsilon (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + u)) *
              (localGammaNumerator T c.2.1 t (g.Qs v h).w (ts o) u * localGammaNumerator T c.2.1 t (conjOf (g.Qs v h).w) (tb o) u /
                (localGammaDenominator T c.2.1 t (g.Qs v h).w (ts o) u * localGammaDenominator T c.2.1 t (conjOf (g.Qs v h).w) (tb o) u)) := by ring
          _ = _ := by rw [heps o, e]; ring
      have hH : Measurable fun y => f v y *
          ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ (W0 T Tw n gc) i v (DualShiftDifference (W0 T Tw n gc) c.2.1 t u) (Function.update 1 v y) :=
        hfm.mul (measurable_localValue_update_one (W0 T Tw n gc) i v _)
      rw [integral_congr_ae (Filter.Eventually.of_forall hint), integral_const_mul,
        transfer (W0 T Tw n gc) hprob E.μ v p hpm hpmap _ hH]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [← localValue_eq_update_one]
  · intro h a ε rr hL S' hPt σ' hS1 ω E htest hunif hpex
    obtain ⟨p, hpm, hpmap, hp⟩ := hpex
    have hw : (g.Qi v h).w = v.1 := (g.hi v h).1
    have hPG' := hPG k k' L K hS T r c t S' hPt a ε rr hL (g.Qi v h).w
    have hg1 : σ'.Generic := (hPG'.1 σ' hS1).1
    obtain ⟨c₁, e₁, f₁, hG1⟩ := hGU a ε rr hL _ (g.Qi v h).Dx r σ' hg1 hr1
    obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.DeterminantEqualityAllPlaces.exists_phi hL.1 (g.Qi v h).w
    have hRt := hRP k k' L K hS T r c t S' hPt a ε rr hL (g.Qi v h).w
    dsimp only at hRt
    have hF1 := hRt.1 σ' hS1 Φ hΦ
    have hd1 := ArtinGaloisProofs.CharacterDualTrivial.dual_is (rr _ r σ')
    obtain ⟨Z, hZ⟩ : ∃ Z : E.Ω → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ, ∀ o, Z o = (p o).val.val :=
      ⟨_, fun _ => rfl⟩
    have hZu : ∀ o, Z o ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := fun o => by rw [hZ]; exact (p o).val.2
    obtain ⟨ts, hts⟩ : ∃ ts : E.Ω → Multiset ℂ, ∀ o, ts o = (Z o).charpoly.roots := ⟨_, fun _ => rfl⟩
    have hprod : ∀ o, (ts o).prod = 1 := by
      intro o
      rw [hts, prod_roots, hZ, ArtinGaloisProofs.SystemCentralCharacter.grpDet n _ (p o)]
    have hts_ne : ∀ o, ∀ x ∈ ts o, x ≠ 0 := fun o x hx => root_ne _ (hZu o) (hts o ▸ hx)
    have hcard : ∀ o, (ts o).card = 2 * n + 1 := fun o => by rw [hts, card_roots]
    have hunr1 : ∀ o, IsUnramifiedWithPowerSums (E.τ o) (psum (ts o)) := by
      intro o
      have e : psum (ts o) = fun m => ((Z o) ^ m).trace := funext fun m => by rw [hts]; exact psum_roots _ m
      rw [e, hZ]; exact (hp o).2
    have galoisSubgroup_isOpen := fun o => hG1 (2 * n + 1) (E.τ o) (ts o) hrn
      (hTG a ε rr hL _ _ (E.τ o) (Nat.succ_pos _) (E.temp a ε rr hL o)) (hcard o) (hts_ne o) (E.temp a ε rr hL o) (hunr1 o)
    haveI := E.prob
    have hne : Nonempty E.Ω := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h1 := (E.prob).measure_univ
      rw [Set.univ_eq_empty_iff.2 hne, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨o₀⟩ := hne
    have hq0 : (((g.Qi v h).x.q : ℕ) : ℂ) ≠ 0 := by
      rw [q_cast]; exact_mod_cast (q_pos (g.Qi v h).w).ne'
    have hdq : ∀ m : ℂ, Differentiable ℂ fun u : ℂ => (((g.Qi v h).x.q : ℕ) : ℂ) ^ (m * (1 / 2 + u)) :=
      fun m => Differentiable.const_cpow (by fun_prop) (Or.inl hq0)
    refine ⟨fun u => rankinSelbergEpsilon (g.Qi v h).Dx (E.τ o₀) σ' (1 / 2 + u), ?_, ?_, ?_⟩
    · simp only [(galoisSubgroup_isOpen o₀).1]
      exact (differentiable_const _).mul (hdq _)
    · intro o u
      simp only [(galoisSubgroup_isOpen o₀).1, (galoisSubgroup_isOpen o).1, hprod]
    · intro u hu
      have heps : ∀ o, rankinSelbergEpsilon (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + u) = rankinSelbergEpsilon (g.Qi v h).Dx (E.τ o₀) σ' (1 / 2 + u) := by
        intro o; simp only [(galoisSubgroup_isOpen o₀).1, (galoisSubgroup_isOpen o).1, hprod]
      have hn1 : ∀ o, frobeniusDetProduct (rr _ r σ') Φ (ts o) (1 / 2 + u) = localGammaNumerator T c.2.1 t (g.Qi v h).w (ts o) u :=
        fun o => numeratorDet_eq_prod_pairDeterminant _ _ _ _ _ _ _ (q_cast _) hF1.1
      have hm : -(1 - (1 / 2 + u)) = u - 1 / 2 := by ring
      have hd1' : ∀ o, dualFrobeniusDetProduct (ArtinGaloisProofs.CharacterDualTrivial.dual (rr _ r σ')) Φ (ts o) (1 / 2 + u) =
          localGammaDenominator T c.2.1 t (g.Qi v h).w (ts o) u := fun o => by
        rw [denominatorDet_eq_prod_pairDeterminant _ _ _ _ _ _ _ (q_cast _) (hF1.2 _ hd1), hm]; rfl
      have hrat : ∀ o, ratio T Tw n gc i v c.2.1 t (Function.update 1 v (p o)) u =
          localGammaNumerator T c.2.1 t (g.Qi v h).w (ts o) u / localGammaDenominator T c.2.1 t (g.Qi v h).w (ts o) u := by
        intro o
        rw [ratio_inert T Tw n gc i v c.2.1 t h (p o) u, hts, hZ, hw]
      have hint : ∀ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + u) =
          (rankinSelbergEpsilon (g.Qi v h).Dx (E.τ o₀) σ' (1 / 2 + u) * LocalExponentialFactor v (DualShiftDifference (W0 T Tw n gc) c.2.1 t u)) *
          (f v (p o) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ (W0 T Tw n gc) i v (DualShiftDifference (W0 T Tw n gc) c.2.1 t u) (Function.update 1 v (p o))) := by
        intro o
        rw [(galoisSubgroup_isOpen o).2.1 Φ hΦ _ hd1, hn1, hd1', (hp o).1]
        have e := hEI k k' L K hS T gc Tw n R r i v c t hv hbd (Function.update 1 v (p o)) u hu
        rw [hrat] at e
        calc _ = f v (p o) * rankinSelbergEpsilon (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + u) *
              (localGammaNumerator T c.2.1 t (g.Qi v h).w (ts o) u / localGammaDenominator T c.2.1 t (g.Qi v h).w (ts o) u) := by ring
          _ = _ := by rw [heps o, e]; ring
      have hH : Measurable fun y => f v y *
          ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ (W0 T Tw n gc) i v (DualShiftDifference (W0 T Tw n gc) c.2.1 t u) (Function.update 1 v y) :=
        hfm.mul (measurable_localValue_update_one (W0 T Tw n gc) i v _)
      rw [integral_congr_ae (Filter.Eventually.of_forall hint), integral_const_mul,
        transfer (W0 T Tw n gc) hprob E.μ v p hpm hpmap _ hH]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [← localValue_eq_update_one]

end body
end ArtinGaloisProofs.StripIdentityFromTemperedGeneric
