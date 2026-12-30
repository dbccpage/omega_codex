import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.OneSide

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def orbit_fin cont_act inv_act moderateGrowth_act₂)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1)
open GeneralLinearForms.Proofs₂.BandIdentityComparison (logDet_mul_eq_add₂ logDet_continuous)
open GeneralLinearForms.Proofs₂.QuotientMeasureRightInvariance (invTranspose_mul₁₂ invTranspose_rational)

namespace GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem rel_tr {H : Type} [Group H] (μ : H →₀ ℂ) (F F' : H → ℂ) (s : Finset H) (cz : H → ℂ) (hF' : ∀ x, F' x = ∑ z ∈ s, cz z * F (x * z))
    (hcomm : ∀ z ∈ s, ∀ y ∈ μ.support, z * y = y * z) (o : ℂ) (hrel : ∀ x, (μ.sum fun y a => a * F (x * y⁻¹)) = o * F x) :
    ∀ x, (μ.sum fun y a => a * F' (x * y⁻¹)) = o * F' x := by
  intro x
  simp only [Finsupp.sum, hF', Finset.mul_sum] at hrel ⊢
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [mul_left_comm, ← hrel (x * z), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have : y⁻¹ * z = z * y⁻¹ := by
    have := hcomm z hz y hy
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← this, mul_assoc, mul_inv_cancel, mul_one]
  rw [mul_assoc x, this, ← mul_assoc x, mul_left_comm]

theorem theta_act (hl : AllIdeleLogNormProperties) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) (μ' : G k m →₀ ℂ) (Ξ : G k m → ℂ) (s' : ℂ) (x : G k m) :
    GammaMultiplicativity.tw (act μ' Ξ) χ x * exp (s' * lnd x) = ∑ z ∈ μ'.support, (μ' z * (χ (GeneralLinearGroup.det z))⁻¹ * exp (-(s' * lnd z))) *
      (GammaMultiplicativity.tw Ξ χ (x * z) * exp (s' * lnd (x * z))) := by
  simp only [GammaMultiplicativity.tw, act_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : χ (GeneralLinearGroup.det z) ≠ 0 := by
    intro h0
    have := hχ.abs (GeneralLinearGroup.det z)
    rw [h0] at this; simp at this
  rw [map_mul, map_mul, logDet_mul_eq_add₂ hl, Complex.ofReal_add, mul_add, exp_add, exp_neg]
  have he := exp_ne_zero (s' * lnd z)
  field_simp

theorem transposeInv_inv₂ {R : Type} [CommRing R] (g : GL (Fin n) R) : transposeInverse₃ g⁻¹ = (transposeInverse₃ g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← invTranspose_mul₁₂, inv_mul_cancel, GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.transposeInv_one_eq_one]

theorem rel_dual (hl : AllIdeleLogNormProperties) (μ : G k m →₀ ℂ) (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) (op : ℂ → ℂ)
    (hrel : ∀ s x, (μ.sum fun y a => a * (GammaMultiplicativity.tw Ξ χ (x * y⁻¹) * exp ((s - 1 / 2) * lnd (x * y⁻¹)))) = op s * (GammaMultiplicativity.tw Ξ χ x * exp ((s - 1 / 2) * lnd x))) :
    ∀ s x, ((μ.mapDomain transposeInverse₃).sum fun y a => a * (GammaMultiplicativity.tw (Ξ ∘ transposeInverse₃) (ci χ) (x * y⁻¹) * exp ((s - 1 / 2) * lnd (x * y⁻¹)))) =
      op (1 - s) * (GammaMultiplicativity.tw (Ξ ∘ transposeInverse₃) (ci χ) x * exp ((s - 1 / 2) * lnd x)) := by
  intro s x
  have key : ∀ x : G k m, GammaMultiplicativity.tw (Ξ ∘ transposeInverse₃) (ci χ) x * exp ((s - 1 / 2) * lnd x) = GammaMultiplicativity.tw Ξ χ (transposeInverse₃ x) * exp (((1 - s) - 1 / 2) * lnd (transposeInverse₃ x)) := by
    intro x
    rw [tw_comp_inverseTranspose, GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation.logNormDet_invTranspose (hl k)]
    simp only [Function.comp]
    congr 2
    push_cast; ring
  rw [Finsupp.sum_mapDomain_index (by simp) (by intro a b c; ring)]
  simp only [key, invTranspose_mul₁₂, transposeInv_inv₂, GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.transposeInv_transposeInv₆]
  exact hrel (1 - s) (transposeInverse₃ x)

theorem tensor_map_inv (a b : Multiset ℂ) : ten (a.map (·⁻¹)) (b.map (·⁻¹)) = (ten a b).map (·⁻¹) := by
  unfold ten
  rw [Multiset.map_bind, Multiset.bind_map]
  simp [Multiset.map_map, mul_comm]

theorem min2 {u : Pl k} {t₁ t₂ : u.adicCompletion k} (h1 : t₁ ≠ 0) (h2 : t₂ ≠ 0) : ∃ t : u.adicCompletion k, t ≠ 0 ∧ ‖t‖ ≤ ‖t₁‖ ∧ ‖t‖ ≤ ‖t₂‖ := by
  rcases le_total ‖t₁‖ ‖t₂‖ with h | h
  · exact ⟨t₁, h1, le_rfl, h⟩
  · exact ⟨t₂, h2, h, le_rfl⟩

open GeneralLinearForms.Proofs₂.GammaMultiplicativityPair (small_level_mono_of_norm_le) in
theorem exists_local_level_conductor (hthl : InvolutionPreservesLocalWhittaker) (hactl : TranslatesPreserveLocalWhittaker) (u : Pl k) (c : k) (w : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (w' : GL (Fin m) (u.adicCompletion k) → ℂ)
    (μ : GL (Fin (m + 1)) (u.adicCompletion k) →₀ ℂ) (μ' : GL (Fin m) (u.adicCompletion k) →₀ ℂ) (χ : (Ad k)ˣ →* ℂ) (h1 : IsLocalWhittakerType u c w) (h1' : IsLocalWhittakerType u (-c) w')
    (ht : ∃ t : u.adicCompletion k, t ≠ 0 ∧ IsCongruenceRightInvariant u t w ∧ IsCongruenceRightInvariant u t w') (hχ : ∃ t : u.adicCompletion k, t ≠ 0 ∧ ∀ x : (u.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ u x = 1) :
    (IsLocalWhittakerType u c (act μ w) ∧ IsLocalWhittakerType u (-c) (act μ' w') ∧ ∃ t : u.adicCompletion k, t ≠ 0 ∧ IsCongruenceRightInvariant u t (act μ w) ∧ IsCongruenceRightInvariant u t (act μ' w') ∧
      ∀ x : (u.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ u x = 1) ∧
    (IsLocalWhittakerType u c (act μ w ∘ th) ∧ IsLocalWhittakerType u (-c) (act μ' w' ∘ th) ∧ ∃ t : u.adicCompletion k, t ≠ 0 ∧ IsCongruenceRightInvariant u t (act μ w ∘ th) ∧ IsCongruenceRightInvariant u t (act μ' w' ∘ th) ∧
      ∀ x : (u.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu (ci χ) u x = 1) := by
  obtain ⟨t, ht0, hs, hs'⟩ := ht
  obtain ⟨t₁, ht1, hx⟩ := hχ
  obtain ⟨a1, -, a3⟩ := hactl k u (m + 1) c t w μ ht0
  obtain ⟨b1, -, b3⟩ := hactl k u m (-c) t w' μ' ht0
  obtain ⟨ta, hta, -, sa⟩ := a3 hs
  obtain ⟨tb, htb, -, sb⟩ := b3 hs'
  obtain ⟨t2, ht2, l1, l2⟩ := min2 hta htb
  obtain ⟨t3, ht3, l3, l4⟩ := min2 ht2 ht1
  have sa' := small_level_mono_of_norm_le sa (l3.trans l1)
  have sb' := small_level_mono_of_norm_le sb (l3.trans l2)
  have T := hthl k u (m + 1) c t3 (act μ w)
  have T' := hthl k u m (-c) t3 (act μ' w')
  refine ⟨⟨a1 h1, b1 h1', t3, ht3, sa', sb', fun x h => hx x (h.trans l4)⟩,
    T.1 (a1 h1), T'.1 (b1 h1'), t3, ht3, T.2.1 sa', T'.2.1 sb', fun x h => ?_⟩
  rw [GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.cu_ci_eq_inv, hx x (h.trans l4), inv_one]

theorem exists_cu_eq_one_of_near_one (hb : St_bas) {χ : (Ad k)ˣ →* ℂ} {v : Pl k} {e : ℂ} (h : IsUnramifiedWithValueAt χ v e) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) :
    ∃ t : v.adicCompletion k, t ≠ 0 ∧ ∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ v x = 1 := by
  refine ⟨ϖ.val, ϖ.ne_zero, fun x hx => GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.localCharacter_eq_one_of_norm_eq_one hb h x ?_⟩
  have hq := GeneralLinearForms.Proofs₂.GammaMultiplicativityPair.q_gt v
  have h1 : ‖ϖ.val‖ < 1 := by
    rw [(((hb k).nrm v ϖ.val).2.1 1).1 hϖ, _root_.zpow_neg, zpow_one]
    exact inv_lt_one_of_one_lt₀ hq
  have hlt : ‖x.val - 1‖ < 1 := lt_of_le_of_lt hx h1
  have u1 := (((hb k).nrm v (x.val - 1)).2.2 1).2
  have u2 := (((hb k).nrm v x.val).2.2 (-(x.val - 1))).2
  rw [sub_add_cancel, norm_one] at u1
  rw [norm_neg] at u2
  have e2 : x.val + -(x.val - 1) = 1 := by ring
  rw [e2, norm_one] at u2
  refine le_antisymm (u1.trans (max_le hlt.le le_rfl)) ?_
  rcases le_max_iff.1 u2 with h | h
  · exact h
  · exact absurd h (not_le.2 hlt)

end GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation
