import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem side_fac [AdeleTopologyProperties k] (ho : ReductionTheoryDef3) (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hl : AllIdeleLogNormProperties) (hp : St_psi) (hC : EisensteinSums.MirabolicCoefficientProperties) (h1 : St_eu1)
    (hfP : GlobalIntegralFactorisation₂) (c : k) (S₀ P : Finset (Pl k)) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (hϖ : ∀ u, Unif u (ϖ u)) (e : Pl k → ℂ)
    (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) W W' κ κ' (s : ℂ) (hd : Disjoint S₀ P)
    (hΦ : Continuous Φ) (qΦ : IsInvariantRationalUnipotentFromRow (m + 1) Φ) (hΞ : Continuous Ξ) (qΞ : IsInvariantRationalUnipotentFromRow m Ξ) (hg : IsGaugeDominated (wH c Φ)) (hχ : IsChar χ) (ht : IsTrivialAtInfinityAndOn₂ S₀ χ)
    (he : ∀ u ∉ S₀ ∪ P, IsUnramifiedWithValueAt χ u (e u)) (F1 : FactorsOverPlaces P (co c 0 Φ) W κ) (F2 : FactorsOverPlaces P (co (-c) 0 Ξ) W' κ')
    (hP : ∀ u ∈ P, IsLocalWhittakerType u c (W u) ∧ IsLocalWhittakerType u (-c) (W' u) ∧ ∃ t : u.adicCompletion k, t ≠ 0 ∧ IsCongruenceRightInvariant u t (W u) ∧ IsCongruenceRightInvariant u t (W' u) ∧
      ∀ x : (u.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ u x = 1)
    (hx : ∀ u ∈ P, ∃ x : GL (Fin m) (u.adicCompletion k), W u (up m.le_succ x) ≠ 0) (hx' : ∀ u ∈ P, ∃ x, W' u x ≠ 0)
    (hI : Integrable (RankinSelbergIntegrand c Φ Ξ χ s) (qm k m 0)) :
    ∫ h in UnipotentCompactOffPlaces k m (S₀ ∪ P), RankinSelbergIntegrand c Φ Ξ χ s h ∂qm k m 0 = (∏ u ∈ P, LocalTorusSeries u (ϖ u) (lf u (W u) (W' u) (cu χ u) s)) * RamifiedPartIntegral S₀ κ κ' s := by
  have hB := measurableSet_BT (m := m) h1 ϖ hϖ (S₀ ∪ P)
  have M := multiplicative_ph (m := m) ho hm hl hχ s
  have F1' := fp_up hm F1
  have cΞ := (hC k m (-c) Ξ m hΞ qΞ 0 (Nat.zero_le _)).1
  obtain ⟨Gf, hGf⟩ : ∃ Gf : G k m → ℂ, Gf = fun h => κ (up m.le_succ h) * κ' h * LocalFactorRemainder (ph χ s) P h := ⟨_, rfl⟩
  have gc : Continuous Gf := by
    rw [hGf]
    exact ((continuous_cofactor_of_factorisation hc hb P _ _ _ hg.1 F1' hx).mul (continuous_cofactor_of_factorisation hc hb P _ _ _ cΞ F2 hx')).mul (continuous_remainder M P hb hc)
  have fp0 : ∀ h, RankinSelbergIntegrand c Φ Ξ χ s h = (∏ u ∈ P, lf u (W u) (W' u) (cu χ u) s (gv u h)) * Gf h := by
    intro h
    have : ∏ u ∈ P, lf u (W u) (W' u) (cu χ u) s (gv u h) =
        (∏ u ∈ P, W u (up m.le_succ (gv u h))) * (∏ u ∈ P, W' u (gv u h)) * ∏ u ∈ P, ph χ s (finitePlaceEmbedding u (gv u h) : G k m) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      unfold lf
      rw [ph_jFin_eq_cu_mul_norm_det_cpow hb hc hm hl]; ring
    unfold RankinSelbergIntegrand
    rw [this, F1'.1 h, F2.1 h, eq_prod_local_mul_remainder M P h, hGf]
    ring
  have gi : ∀ u ∈ P, ∀ x h, Gf (h * finitePlaceEmbedding u x) = Gf h := by
    intro u hu x h
    rw [hGf]
    show κ (up m.le_succ (h * finitePlaceEmbedding u x)) * κ' (h * finitePlaceEmbedding u x) * LocalFactorRemainder (ph χ s) P (h * finitePlaceEmbedding u x) = _
    have a1 : κ (up m.le_succ (h * finitePlaceEmbedding u x)) = κ (up m.le_succ h) := F1'.2 u hu x h
    rw [a1, F2.2 u hu, remainder_mul_localEmbedding M P hc u hu]
  have key := hfP k m P ϖ ((UnipotentCompactOffPlaces k m (S₀ ∪ P)).indicator (RankinSelbergIntegrand c Φ Ξ χ s)) ((UnipotentCompactOffPlaces k m (S₀ ∪ P)).indicator Gf)
    (fun u => lf u (W u) (W' u) (cu χ u) s) hϖ ⟨fun h => ?_, fun u hu x h => ?_⟩ (fun u hu => ?_)
    ((continuous_rankinSelbergIntegrand ho hm hl hC c Φ Ξ hχ s hg hΞ qΞ).measurable.indicator hB) (gc.measurable.indicator hB) (fun y h hy => ?_) (hI.indicator hB)
  · rw [← integral_indicator hB, key]
    congr 1
    rw [setIntegral_indicator hB]
    unfold RamifiedPartIntegral
    have es : {h : G k m | ∀ u ∈ P, NK u h} ∩ UnipotentCompactOffPlaces k m (S₀ ∪ P) = UnipotentCompactOffPlaces k m S₀ := by
      ext h
      constructor
      · rintro ⟨a1, a2⟩ u hu
        by_cases hp : u ∈ P
        · exact a1 u hp
        · exact a2 u fun h' => (Finset.mem_union.1 h').elim hu hp
      · intro a
        exact ⟨fun u hu => a u (Finset.disjoint_right.1 hd hu), fun u hu => a u fun h' => hu (Finset.mem_union_left _ h')⟩
    rw [es]
    refine setIntegral_congr_fun (measurableSet_BT h1 ϖ hϖ S₀) fun h hh => ?_
    rw [hGf]
    show κ (up m.le_succ h) * κ' h * LocalFactorRemainder (ph χ s) P h = _
    rw [remainder_ph_eq_exp_lnd ho hb hc hm hl hχ hd ht he s h hh]
  · by_cases hh : h ∈ UnipotentCompactOffPlaces k m (S₀ ∪ P)
    · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh]; exact fp0 h
    · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh, mul_zero]
  · have mem : h * finitePlaceEmbedding u x ∈ UnipotentCompactOffPlaces k m (S₀ ∪ P) ↔ h ∈ UnipotentCompactOffPlaces k m (S₀ ∪ P) :=
      forall_congr' fun v => forall_congr' fun hv => unipotentCompact_mul_localEmbedding_iff hc u v (fun e => hv (e ▸ Finset.mem_union_right _ hu)) x h
    simp only [Set.indicator_apply, mem, gi u hu]
  · obtain ⟨w1, w2, t, t0, s1, s2, s3⟩ := hP u hu
    exact smN_lf_of_sml hb hc hm hp u c χ s (W u) (W' u) w1 w2 t t0 s1 s2 s3
  · have hy' : Uni y := (((hm _ m).z0 y).2.1).2 hy
    have mem : y * h ∈ UnipotentCompactOffPlaces k m (S₀ ∪ P) ↔ h ∈ UnipotentCompactOffPlaces k m (S₀ ∪ P) :=
      forall_congr' fun v => forall_congr' fun _ => unipotentCompact_unipotent_mul_iff hm v y h hy'
    have g2 : Gf (y * h) = Gf h := by
      rw [hGf]
      show κ (up m.le_succ (y * h)) * κ' (y * h) * LocalFactorRemainder (ph χ s) P (y * h) = _
      have a2 : κ (up m.le_succ (y * h)) * κ' (y * h) = κ (up m.le_succ h) * κ' h :=
        remainder_product_unipotent_invariant hc hm hp F1' F2 (NE_wH_of_continuous_of_invQ hm hC c Φ hΦ qΦ) (co_NE hm hC (-c) Ξ hΞ qΞ)
          (fun u hu => whittaker_upperBlock hm u c _ (hP u hu).1) (fun u hu => (hP u hu).2.1) hx hx' y h hy'
      rw [remainder_unipotent_mul M P hm y h hy', a2]
    simp only [Set.indicator_apply, mem, g2]

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
