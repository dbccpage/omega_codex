import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AddingOnePlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.CellIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergSupportCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃ GeneralLinearForms.Proofs₂.EulerProductOnePlace

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cut [AdeleTopologyProperties k] (K : AdelicBasicFacts) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (H : G k n → ℂ) (hH : Measurable H)
    (hz : IsInvariantUnipotentTrivialColumns 0 H) (hint : Integrable H (qm k n 0)) :
    HasSum (fun l : Fin n → ℤ => (q v : ℂ) ^ twoRhoPairing l * ∫ g in {g | NK v g}, H (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) ∂qm k n 0)
      (∫ g, H g ∂qm k n 0) := by
  have hi := K.iwasawaStatement
  have hm := K.mat
  have hb := K.bas k
  have hl := K.ln k
  have hcm := K.cmp k n
  have hq : 0 < q v := q_pos K v
  have mP := fun l => (P_clopen hi hb hcm v ϖ hϖ l).2.measurableSet
  have e : ∀ l, ∫ g in P v ϖ l, H g ∂qm k n 0 =
      (q v : ℂ) ^ twoRhoPairing l * ∫ g in {g | NK v g}, H (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) ∂qm k n 0 := by
    intro l
    have := (K.trans _ _ ((qm k n 0).restrict (P v ϖ l)) ((qm k n 0).restrict {g | NK v g}) H
      (fun g => H (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g))
      (q v ^ twoRhoPairing l) (by positivity) hH (hH.comp (measurable_const_mul _)) ?_).2
    · rw [this]; push_cast; rfl
    · intro h hh _
      exact pieceL hi hm K.mod hb hl hcm v hq ϖ hϖ l (fun g => h (H g)) (hh.comp hH) (fun y g hy => by simp only [hz y g hy])
  have := hasSum_integral_iUnion mP (P_disj hi v ϖ hϖ) (f := H) (μ := qm k n 0) hint.integrableOn
  rw [P_union hi v ϖ hϖ, Measure.restrict_univ] at this
  simpa only [e] using this

theorem unipotent_compact_mul_left_iff (K : AdelicBasicFacts) (w : Pl k) (y g : G k n) (hy : IsUnipotentTrivialColumns₂ 0 y) : NK w (y * g) ↔ NK w g := by
  have h := P_left K.mat w 1 0 y g hy
  rw [P_zero K.mat] at h
  exact h

theorem isClosed_unipotent_compact_away (K : AdelicBasicFacts) (T : Finset (Pl k)) : IsClosed {h : G k n | ∀ w ∉ T, NK w h} := by
  have : {h : G k n | ∀ w ∉ T, NK w h} = ⋂ w, ⋂ (_ : w ∉ T), {h | NK w h} := by ext; simp
  rw [this]
  refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  obtain ⟨ϖ, hϖ⟩ := unif_ex w
  rw [← P_zero K.mat w ϖ]
  exact (P_clopen K.iwasawaStatement (K.bas k) (K.cmp k n) w ϖ hϖ 0).1

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → ReductionTheory.St_eu1 → ConverseTheoremPreliminaries.St_L1 → WhittakerSummandGaugeDominated → ZetaIntegralInsertPlaceExpansion := by
  intro K hC _ hL1 hG k _ _ _ _ J c S a l F Θ aw φ Sg u ϖ ws hϖ hφ hSS hu g hg
  have hgY : g ∈ CentreMirabolicLocus S := mem_centreMirabolicSet_of_mem_trivialOnSet hg
  obtain ⟨hGg, hNE, -⟩ := hG k J c S a l F Θ aw ws g hgY
  obtain ⟨σ₀, hσ⟩ := hL1 k (J + 1) (RestrictedWhittakerTranslate c F g) hGg
  refine ⟨σ₀ + 1 / 2, fun s hs => ?_⟩
  have hs1 : s.re - 1 / 2 ≥ σ₀ := by linarith
  obtain ⟨hc, hI⟩ := integrable_mul_whittakerCoeff_mul_exp_logDet K hC c (RestrictedWhittakerTranslate c F g) hGg.1 φ hφ s (hσ _ hs1 _)
  have hB := unipotent_invariant_mul_whittakerCoeff K hC c (RestrictedWhittakerTranslate c F g) hNE φ φ.continuous hφ
  set f : G k (J + 1) → ℂ := fun h => RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h) with hf
  have hZ : IsInvariantUnipotentTrivialColumns 0 f := by
    intro y h hy
    have e : RestrictedWhittakerTranslate c F g (y * h) * co (-c) 0 φ (y * h) = RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h := hB y h hy
    show RestrictedWhittakerTranslate c F g (y * h) * co (-c) 0 φ (y * h) * exp ((s - 1 / 2) * lnd (y * h)) = _
    rw [logDet_mul₄ K.ln, logDet_eq_zero_of_unipotent K y hy.1, zero_add, e]
  set D' : Set (G k (J + 1)) := {h | ∀ w ∉ insert u Sg, NK w h} with hD'
  have mD : MeasurableSet D' := (isClosed_unipotent_compact_away K _).measurableSet
  have key := cut K u ϖ hϖ (D'.indicator f) (hc.measurable.indicator mD) ?_ (hI.indicator mD)
  · rw [integral_indicator mD] at key
    unfold PartialRankinSelbergIntegral
    convert key using 3 with lam
    have e1 : (fun x => D'.indicator f (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * x)) =
        D'.indicator fun x => f (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * x) := by
      funext x
      have : finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * x ∈ D' ↔ x ∈ D' := by
        refine forall₂_congr fun w hw => ?_
        have hwu : w ≠ u := fun h => hw (h ▸ Finset.mem_insert_self _ _)
        unfold NK
        rw [map_mul, ((K.cmp k (J + 1)).jF u _).2.2 w hwu, one_mul]
      by_cases hx : x ∈ D'
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (this.2 hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (this.1 h))]
    rw [e1, setIntegral_indicator mD]
    congr 2
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hD', Finset.mem_insert, not_or]
    constructor
    · intro h; exact ⟨h u hu, fun w hw => h w hw.2⟩
    · rintro ⟨h1, h2⟩ w hw
      by_cases hwu : w = u
      · subst hwu; exact h1
      · exact h2 w ⟨hwu, hw⟩
  · intro y h hy
    have : y * h ∈ D' ↔ h ∈ D' := forall₂_congr fun w _ => unipotent_compact_mul_left_iff K w y h hy
    by_cases hx : h ∈ D'
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (this.2 hx), hZ y h hy]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx (this.1 h'))]

end GeneralLinearForms.Proofs₂.RankinSelbergSupportCutoff
