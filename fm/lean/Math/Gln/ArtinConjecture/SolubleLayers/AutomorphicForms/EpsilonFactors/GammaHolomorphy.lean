import Gln.ArtinConjecture.GaloisFields.LFunctions.StripIdentity.UnramifiedGamma
import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.Holomorphy
import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.Unramified
set_option maxHeartbeats 800000
noncomputable section
open NumberField MeasureTheory Complex
open scoped Classical
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity

namespace ArtinSoluble.X.L7

def GammaHolomorphy.Unr (m : ℕ) : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x)
    (σ : LocalCorrespondence.Irr x m), σ.Generic → ∃ (c₀ : ℂ) (e f : ℤ), ∀ (N : ℕ) (τ : LocalCorrespondence.Irr x N) (ts : Multiset ℂ), m ≤ N →
    ts.card = N → (∀ t ∈ ts, t ≠ 0) → (rr x N τ).IsTemperedParameter → IsUnramifiedWithPowerSums τ (psum ts) →
    (∀ s, rankinSelbergEpsilon D τ σ s = c₀ ^ N * ts.prod ^ e * (x.q : ℂ) ^ (((N : ℤ) * f : ℤ) * s)) ∧
    (∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 → ∀ Vd : LocalCorrespondence.WD x m, (rr x m σ).IsDual Vd →
      ∀ s, rankinSelbergGamma D τ σ s = rankinSelbergEpsilon D τ σ s * frobeniusDetProduct (rr x m σ) Φ ts s / dualFrobeniusDetProduct Vd Φ ts s) ∧
    ∀ τ' : LocalCorrespondence.Irr x N, τ.IsDual τ' → IsUnramifiedWithPowerSums τ' (psum (ts.map (·⁻¹)))

theorem GammaHolomorphy.unr (hG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.GamUnr2) (hTG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.TemperedIsGeneric) {m} (pos : 0 < m) : GammaHolomorphy.Unr m := fun a ε rr L x D σ g =>
  let ⟨c, e, f, h⟩ := hG a ε rr L x D m σ g pos
  ⟨c, e, f, fun N τ ts le cd ne t => h N τ ts le (hTG a ε rr L x N τ (pos.trans_le le) t) cd ne t⟩

section
open ArtinGaloisProofs.StripRatioFactors
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem GammaHolomorphy.body {r : ℕ} (hPG : ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.ParGen) (hGU : GammaHolomorphy.Unr r) (hRP : RootsPt) (hRB : RootBd) (hEI : ExpId)
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (hr : r ≤ R) (hrn : r ≤ 2 * n + 1) (hn : 1 ≤ n)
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
    obtain ⟨c₁, e₁, f₁, hG1⟩ := hGU a ε rr hL _ (g.Qs v h).D σ₁ hg1
    obtain ⟨c₂, e₂, f₂, hG2⟩ := hGU a ε rr hL _ (g.Qs v h).Dm σ₂ hg2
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
    have galoisSubgroup_isOpen := fun o => hG1 (2 * n + 1) (E.τ₁ o) (ts o) hrn (hcard o) (hts_ne o) (E.temp a ε rr hL o).1 (hunr1 o)
    have hunr2 : ∀ o, IsUnramifiedWithPowerSums (E.τ₂ o) (psum (tb o)) := by
      intro o; rw [← htb]; exact (galoisSubgroup_isOpen o).2.2 (E.τ₂ o) (hdual o)
    have hG2o := fun o => hG2 (2 * n + 1) (E.τ₂ o) (tb o) hrn (hcardb o) (htb_ne o) (E.temp a ε rr hL o).2 (hunr2 o)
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
    obtain ⟨c₁, e₁, f₁, hG1⟩ := hGU a ε rr hL _ (g.Qi v h).Dx σ' hg1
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
    have galoisSubgroup_isOpen := fun o => hG1 (2 * n + 1) (E.τ o) (ts o) hrn (hcard o) (hts_ne o) (E.temp a ε rr hL o) (hunr1 o)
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

theorem StripId9_holds (hPG : ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.ParGen) (hG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.GamUnr2) (hTG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.TemperedIsGeneric) (hRP : RootsPt) (hRB : RootBd) (hEI : ExpId) (hB41 : SatakeBoundAndDual) : StripId9 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity.StripId9 ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hBF g R
  refine ⟨R + 1, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw _ S M _ _ _ r hr => ?_⟩⟩⟩
  have hr' := Finset.mem_Icc.1 hr
  have hSR : ∀ π : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank ((ArtinGalois.PW.base T).star π) = (ArtinGalois.PW.base T).rank π :=
    fun π => ((hB41 k k' L K hS T gc hBF).2 π).2.1
  have hprob : ∀ w, IsProbabilityMeasure ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).hμ w) := by
    intro w
    have e : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).hμ w = if h : ∃ μ : Measure (ArtinGalois.AW.grp n ((ArtinGalois.PW.places k).split w)),
        IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant then h.choose else 0 := rfl
    rw [e, dif_pos (ArtinGaloisProofs.CompactGroupHaarGrading.haar_exists _ _)]
    exact (Classical.choose_spec (ArtinGaloisProofs.CompactGroupHaarGrading.haar_exists _ _)).1
  exact GammaHolomorphy.body hPG (GammaHolomorphy.unr hG hTG hr'.1) hRP hRB hEI T gc g R n O κ Tw S hr'.2 (by omega) (by omega) hSR hprob

end

open ArtinGaloisProofs.GammaFactorHolomorphy₂

theorem GammaHolomorphy.pack {m : ℕ} {x : LocalCorrespondence.LF} {θ A : ℝ} (hθ : 0 < θ) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (hGU : GammaHolomorphy.Unr m) (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x m) (hgen : σ.Generic) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (hN : ∃ d, Good A d (fun X => LocalCorrespondence.detOn (1 - X • (rr x m σ).ρ Φ) (rr x m σ).inertiaInvariantsKerMonodromy))
    (hD : ∀ Vd : LocalCorrespondence.WD x m, (rr x m σ).IsDual Vd → ∃ d, Good A d (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy))
    (hA0 : 0 ≤ A) (hA : A ≤ (x.q : ℝ) ^ ((1 : ℝ) / 2 - θ)) (N : ℕ) (hmN : m ≤ N) :
    ∃ B : ℝ → ℝ, ∀ K, 0 ≤ K → ∀ (τ : LocalCorrespondence.Irr x N) (ts : Multiset ℂ), Multiset.card ts = N → (∀ t ∈ ts, ‖t‖ = 1) →
      (rr x N τ).IsTemperedParameter → ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums τ (psum ts) →
      DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s)) (strip K θ) ∧
      (∀ s ∈ strip K θ, ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s)‖ ≤ B K) ∧
      ∀ τ' : LocalCorrespondence.Irr x N, τ.IsDual τ' → ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums τ' (psum (ts.map (·⁻¹))) := by
  obtain ⟨c₀, e, f, hG⟩ := hGU a ε rr hL x D σ hgen
  obtain ⟨Vd, hVd⟩ := dual_ex (rr x m σ)
  obtain ⟨d₁, h₁⟩ := hN
  obtain ⟨d₂, h₂⟩ := hD Vd hVd
  refine ⟨fun K => gammaFactorBound x.q θ K c₀ N ((N : ℤ) * f) A d₁ d₂, fun K hK τ ts hc hts hT hU => ?_⟩
  have hnz := (norm_inv_eq_one_and_ne_zero_of_norm_eq_one ts hts).2.1
  obtain ⟨heps, hform, hdual⟩ := hG N τ ts hmN hc hnz hT hU
  have hfs := fac_strip (q_two x) hθ hK D σ (rr x m σ) Vd Φ c₀ e f h₁ h₂ hA0 hA τ ts hts hc
    (hform Φ hΦ Vd hVd) heps
  exact ⟨hfs.1, hfs.2, hdual⟩

theorem gamHol (hPG : ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.ParGen) (hG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.GamUnr2) (hTG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.TemperedIsGeneric) (hRP : RootsPt) (hRB : RootBd) (hB41 : SatakeBoundAndDual) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.GamHolB T gc g R n O κ Tw S M r := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hBF g R
  refine ⟨R, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw _ S M _ _ _ r hr => ?_⟩⟩⟩
  beta_reduce
  unfold ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.GamHolB
  intro W i μ _ f _ _ _ v c t _
  have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
  have hθ : 0 < th R := by unfold th; positivity
  have hrk : ∀ b, (base T).rank (c.2.1 b) ≤ R := fun b =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans (c.2.2.le.trans hrR)
  have hrk' : ∀ b, (base T).rank ((base T).star (c.2.1 b)) ≤ R := fun b =>
    ((hB41 k k' L K hS T gc hBF).2 (c.2.1 b)).2.1.le.trans (hrk b)
  have hB := hRB k k' L K hS T R
  refine ⟨fun h a ε rr hL S' hPt σ₁ σb σ₂ h1 h2 hTr ω E _ _ hDual hp => ?_,
    fun h a ε rr hL S' hPt σ' h1 ω E _ _ hp => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := frob_ex hL.1 (g.Qs v h).D
    have hgen := hPG k k' L K hS T r c t S' hPt a ε rr hL (g.Qs v h).w
    have hR := hRP k k' L K hS T r c t S' hPt a ε rr hL (g.Qs v h).w
    have hN1 := hR.1 σ₁ h1 Φ hΦ
    have hN2 := hR.2 σb σ₂ h2 hTr Φ hΦ
    have hA0 : (0 : ℝ) ≤ RamanujanSelberg.q (g.Qs v h).w ^ ((1 : ℝ) / 2 - th R) := Real.rpow_nonneg (q_pos (g.Qs v h).w).le _
    have g1N := good_of_form hN1.1 (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qs v h).w) (t b)).2) (fun b α hα => hB _ (hrk b) (g.Qs v h).w α hα)
    have g1D : ∀ Vd, (rr (LocalCorrespondence.lf (g.Qs v h).w) r σ₁).IsDual Vd → ∃ d, Good (RamanujanSelberg.q (g.Qs v h).w ^ ((1 : ℝ) / 2 - th R)) d
        (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy) := fun Vd hVd =>
      good_of_form (hN1.2 Vd hVd) (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qs v h).w) (t b)).1)
        (fun b α hα => (hB _ (hrk' b) (conjOf (g.Qs v h).w) α hα).trans_eq (by rw [q_conj]))
    have g2N := good_of_form hN2.1 (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (conjOf (g.Qs v h).w)) (t b)).2)
      (fun b α hα => (hB _ (hrk b) (conjOf (g.Qs v h).w) α hα).trans_eq (by rw [q_conj]))
    have g2D : ∀ Vd, (rr (LocalCorrespondence.lf (g.Qs v h).w) r σ₂).IsDual Vd → ∃ d, Good (RamanujanSelberg.q (g.Qs v h).w ^ ((1 : ℝ) / 2 - th R)) d
        (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy) := fun Vd hVd =>
      good_of_form (hN2.2 Vd hVd) (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (conjOf (g.Qs v h).w)) (t b)).1)
        (fun b α hα => (hB _ (hrk' b) (conjOf (conjOf (g.Qs v h).w)) α hα).trans_eq (by rw [q_conj, q_conj]))
    obtain ⟨B₁, hB₁⟩ := GammaHolomorphy.pack hθ hL (GammaHolomorphy.unr hG hTG (Finset.mem_Icc.1 hr).1) (g.Qs v h).D σ₁ (hgen.1 σ₁ h1).1 Φ hΦ g1N g1D hA0 le_rfl
      (2 * n + 1) (by omega)
    obtain ⟨B₂, hB₂⟩ := GammaHolomorphy.pack hθ hL (GammaHolomorphy.unr hG hTG (Finset.mem_Icc.1 hr).1) (g.Qs v h).Dm σ₂ (hgen.2 σb σ₂ h2 hTr).1 Φ hΦ g2N g2D hA0 le_rfl
      (2 * n + 1) (by omega)
    obtain ⟨p, -, -, hpo⟩ := hp
    have := E.prob
    have hfm : AEStronglyMeasurable E.f E.μ := by
      have h0 := (E.integ 1 1).aestronglyMeasurable
      have e : (fun o => E.f o * E.W₁ o 1 * E.W₂ o 1) = E.f :=
        funext fun o => by rw [(E.one o).1, (E.one o).2, mul_one, mul_one]
      rwa [e] at h0
    obtain ⟨Cf, hCf⟩ := E.fb
    apply diffOn_half
    intro K hK
    have key : ∀ o, DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
        ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) (strip K (th R)) ∧
        ∀ s ∈ strip K (th R), ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)‖ ≤ B₁ K * B₂ K := by
      intro o
      obtain ⟨hc, hnm, hps⟩ := charpoly_roots_of_unitary _ (unit_smul (W.ζ i v) (p o).val)
      have hU := (hpo o).2
      rw [hps] at hU
      have F1 := hB₁ K hK (E.τ₁ o) _ hc hnm (E.temp a ε rr hL o).1 hU
      have F2 := hB₂ K hK (E.τ₂ o) _ (by rw [Multiset.card_map, hc]) (norm_inv_eq_one_and_ne_zero_of_norm_eq_one _ hnm).1 (E.temp a ε rr hL o).2
        (F1.2.2 (E.τ₂ o) (hDual o))
      refine ⟨F1.1.mul F2.1, fun s hs => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (F1.2.1 s hs) (F2.2.1 s hs) (norm_nonneg _) ((norm_nonneg _).trans (F1.2.1 s hs))
    exact integral_strip E.μ E.f hfm Cf hCf _ (strip K (th R)) (isOpen_strip K (th R))
      (fun s _ => (E.gmeas r σ₁ σ₂ (1 / 2 + s)).aestronglyMeasurable) (B₁ K * B₂ K)
      (fun s hs o => (key o).2 s hs) (fun o => (key o).1)
  · obtain ⟨Φ, hΦ⟩ := frob_ex hL.1 (g.Qi v h).Dx
    have hgen := hPG k k' L K hS T r c t S' hPt a ε rr hL (g.Qi v h).w
    have hR := hRP k k' L K hS T r c t S' hPt a ε rr hL (g.Qi v h).w
    have hN1 := hR.1 σ' h1 Φ hΦ
    have hA0 : (0 : ℝ) ≤ RamanujanSelberg.q (g.Qi v h).w ^ ((1 : ℝ) / 2 - th R) := Real.rpow_nonneg (q_pos _).le _
    have g1N := good_of_form hN1.1 (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qi v h).w) (t b)).2)
      (fun b α hα => hB _ (hrk b) (g.Qi v h).w α hα)
    have g1D : ∀ Vd, (rr (LocalCorrespondence.lf (g.Qi v h).w) r σ').IsDual Vd → ∃ d, Good (RamanujanSelberg.q (g.Qi v h).w ^ ((1 : ℝ) / 2 - th R)) d
        (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy) := fun Vd hVd =>
      good_of_form (hN1.2 Vd hVd) (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qi v h).w) (t b)).1)
        (fun b α hα => (hB _ (hrk' b) (conjOf (g.Qi v h).w) α hα).trans_eq (by rw [q_conj]))
    obtain ⟨B₁, hB₁⟩ := GammaHolomorphy.pack hθ hL (GammaHolomorphy.unr hG hTG (Finset.mem_Icc.1 hr).1) (g.Qi v h).Dx σ' (hgen.1 σ' h1).1 Φ hΦ g1N g1D hA0 le_rfl
      (2 * n + 1) (by omega)
    obtain ⟨p, -, -, hpo⟩ := hp
    have := E.prob
    obtain ⟨Cf, hCf⟩ := E.fmeas.2
    apply diffOn_half
    intro K hK
    have key : ∀ o, DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s))
        (strip K (th R)) ∧
        ∀ s ∈ strip K (th R), ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s)‖ ≤ B₁ K := by
      intro o
      obtain ⟨hc, hnm, hps⟩ := charpoly_roots_of_unitary _ (unit_one (p o).val)
      have hU := (hpo o).2
      rw [hps] at hU
      have F1 := hB₁ K hK (E.τ o) _ hc hnm (E.temp a ε rr hL o) hU
      exact ⟨F1.1, F1.2.1⟩
    exact integral_strip E.μ E.f E.fmeas.1.aestronglyMeasurable Cf hCf _ (strip K (th R)) (isOpen_strip K (th R))
      (fun s _ => (E.gmeas r σ' (1 / 2 + s)).aestronglyMeasurable) (B₁ K)
      (fun s hs o => (key o).2 s hs) (fun o => (key o).1)


end ArtinSoluble.X.L7
