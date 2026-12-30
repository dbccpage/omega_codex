import Gln.Functoriality.TensorProducts.GlobalIntegral.ArchimedeanStep
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InductionDatum
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z
namespace GlobalIntegralLemmas
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)

set_option maxHeartbeats 800000 in
theorem globalIntegral_implication_proof : GlobalPoleOrderImplication := by
  intro hA hG hR hLk hDR hDC hLL k _ n m π π' P Pd ε f hmn hm uπ uπ' JF df lf s₀ hs0 hs1
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
  have hI : IwasawaMeasureFormula := CyclicBaseChange.I.hI
  obtain ⟨CR, eR, LR, SR, hchR, blR, hblR⟩ := hDR
  obtain ⟨CC, eC, LC, SC, hchC, blC, hblC⟩ := hDC
  obtain ⟨e, l, kk, c, bk, par, ord, sml, hpR, hpC, HL⟩ := hLk k (m + d + 1) π true CR eR CC eC (by omega) uπ hchR hchC
  obtain ⟨e', l', kk', c', bk', par', ord', sml', hpR', hpC', HL'⟩ := hLk k m π' false CR eR CC eC hm uπ' hchR hchC
  have datA := fun v => hblR (m + d + 1) (e v) (kk v) (c.1 v) (fun i hi => bk v i hi) (fun i j h1 h2 => par v i j h1 h2)
  have datB := fun v => hblR m (e' v) (kk' v) (c'.1 v) (fun i hi => bk' v i hi) (fun i j h1 h2 => par' v i j h1 h2)
  have datCA := fun v => hblC (m + d + 1) (l v) (c.2 v)
  have datCB := fun v => hblC m (l' v) (c'.2 v)
  have locR := fun v => hLL ℝ CR LR SR (blR (e v) (kk v) (c.1 v)) (blR (e' v) (kk' v) (c'.1 v)) m d
    (fun i => (eR (wr (e v) (kk v) (c.1 v) i).1, (wr (e v) (kk v) (c.1 v) i).2))
    (fun i => (eR (wr (e' v) (kk' v) (c'.1 v) i).1, (wr (e' v) (kk' v) (c'.1 v) i).2)) (eR 0) s₀
    ((datA v).2.1 (ord.1 v) (fun i => (sml i).1 v)) ((datB v).2.1 (ord'.1 v) (fun i => (sml' i).1 v)) (datA v).1 (datB v).1
  have locC := fun v => hLL ℂ CC LC SC (blC (l v) (c.2 v)) (blC (l' v) (c'.2 v)) m d
    (fun i => (eC (l v i), c.2 v i)) (fun i => (eC (l' v i), c'.2 v i)) (eC 0) s₀
    ((datCA v).2.1 (ord.2 v) (fun i => (sml i).2 v)) ((datCB v).2.1 (ord'.2 v) (fun i => (sml' i).2 v)) (datCA v).1 (datCB v).1
  choose TR ΦR dR 𝒞R lamR hLkR contR using locR
  choose TC ΦC dC 𝒞C lamC hLkC contC using locC
  obtain ⟨W, W', hWR, hWC, F1⟩ := HL dR 𝒞R lamR dC 𝒞C lamC hLkR hLkC
  choose dR' 𝒞R' lamR' hLkR' contR' using fun v => contR v (W v) (hWR v)
  choose dC' 𝒞C' lamC' hLkC' contC' using fun v => contC v (W' v) (hWC v)
  obtain ⟨w, w', hwR, hwC, F2⟩ := HL' dR' 𝒞R' lamR' dC' 𝒞C' lamC' hLkR' hLkC'
  have finR := fun v => contR' v (w v) (hwR v)
  have finC := fun v => contC' v (w' v) (hwC v)
  choose αR αR0 hαR using fun v => (finR v).1
  choose βR βR0 hβR using fun v => (finR v).2.1
  choose hhR dhR h0R hPR using fun v => (finR v).2.2
  choose αC αC0 hαC using fun v => (finC v).1
  choose βC βC0 hβC using fun v => (finC v).2.1
  choose hhC dhC h0C hPC using fun v => (finC v).2.2
  obtain ⟨α, a0, hαv, hαv'⟩ : ∃ α : ℝ, 0 ≤ α ∧ (∀ v, αR v ≤ α) ∧ ∀ v, αC v ≤ α := by
    refine ⟨(∑ v, αR v) + ∑ v, αC v, add_nonneg (Finset.sum_nonneg fun v _ => αR0 v) (Finset.sum_nonneg fun v _ => αC0 v),
      fun v => ?_, fun v => ?_⟩
    · have := Finset.single_le_sum (f := αR) (fun v _ => αR0 v) (Finset.mem_univ v)
      have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => αC0 v
      linarith
    · have := Finset.single_le_sum (f := αC) (fun v _ => αC0 v) (Finset.mem_univ v)
      have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => αR0 v
      linarith
  obtain ⟨α', a0', hβv, hβv'⟩ : ∃ α : ℝ, 0 ≤ α ∧ (∀ v, βR v ≤ α) ∧ ∀ v, βC v ≤ α := by
    refine ⟨(∑ v, βR v) + ∑ v, βC v, add_nonneg (Finset.sum_nonneg fun v _ => βR0 v) (Finset.sum_nonneg fun v _ => βC0 v),
      fun v => ?_, fun v => ?_⟩
    · have := Finset.single_le_sum (f := βR) (fun v _ => βR0 v) (Finset.mem_univ v)
      have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => βC0 v
      linarith
    · have := Finset.single_le_sum (f := βC) (fun v _ => βC0 v) (Finset.mem_univ v)
      have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => βR0 v
      linarith
  have key := core hI hG hR hm uπ uπ' ⟨P, Pd, ε, JF, df, lf⟩ CR CC (eR 0) (eC 0) a0 a0' W W' w w'
    (fun v => ⟨whittaker_mono_exponent (hαR v) (hαv v), whittaker_mono_exponent (hβR v) (hβv v)⟩) (fun v => ⟨whittaker_mono_exponent (hαC v) (hαv' v), whittaker_mono_exponent (hβC v) (hβv' v)⟩)
    F1 F2 ΦR ΦC TR TC (fun v => SR.tot (blR (e v) (kk v) (c.1 v)) (blR (e' v) (kk' v) (c'.1 v)) s₀)
    (fun v => SC.tot (blC (l v) (c.2 v)) (blC (l' v) (c'.2 v)) s₀) s₀ hhR hhC dhR dhC h0R h0C hPR hPC
  have aR : ∀ v, AnalyticAt ℂ (CyclicBaseChange.C.iLR (π.parR v) (π'.parR v)) s₀ := fun v => (CyclicBaseChange.C.AutomorphicInductionNiceness.differentiable_invLReal _ _).analyticAt _
  have aC : ∀ v, AnalyticAt ℂ (CyclicBaseChange.C.iLC (π.parC v) (π'.parC v)) s₀ := fun v => (CyclicBaseChange.C.AutomorphicInductionNiceness.differentiable_invLComplex _ _).analyticAt _
  have oR := ord_fprod Finset.univ (f := fun v => CyclicBaseChange.C.iLR (π.parR v) (π'.parR v)) (z := s₀) aR
  have oC := ord_fprod Finset.univ (f := fun v => CyclicBaseChange.C.iLC (π.parC v) (π'.parC v)) (z := s₀) aC
  have e1 : analyticOrderAt (CyclicBaseChange.C.invArchRankinSelbergL π π') s₀ = (∑ v, ((SR.tot (blR (e v) (kk v) (c.1 v)) (blR (e' v) (kk' v) (c'.1 v)) s₀ : ℕ) : ℕ∞)) +
      ∑ v, ((SC.tot (blC (l v) (c.2 v)) (blC (l' v) (c'.2 v)) s₀ : ℕ) : ℕ∞) := by
    show analyticOrderAt ((fun s => ∏ v, CyclicBaseChange.C.iLR (π.parR v) (π'.parR v) s) * fun s => ∏ v, CyclicBaseChange.C.iLC (π.parC v) (π'.parC v) s) s₀ = _
    rw [analyticOrderAt_mul oR.1 oC.1, oR.2, oC.2]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [hpR v, hpR' v]
      exact (datA v).2.2 m (e' v) (kk' v) (c'.1 v) (fun i hi => bk' v i hi) (fun i j h1 h2 => par' v i j h1 h2) s₀
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [hpC v, hpC' v]
      exact (datCA v).2.2 m (l' v) (c'.2 v) s₀
  rw [e1]; exact key
end GlobalIntegralLemmas
theorem globalIntegral_implication_holds : GlobalPoleOrderImplication := GlobalIntegralLemmas.globalIntegral_implication_proof
end FontaineMazurTheory.Z
