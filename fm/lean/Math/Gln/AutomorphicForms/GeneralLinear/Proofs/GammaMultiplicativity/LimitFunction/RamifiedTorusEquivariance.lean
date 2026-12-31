import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.RamifiedLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LimitFunctionRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.Proofs₂.L_k37 GeneralLinearForms.Proofs₂.GammaLimitFunction
open GeneralLinearForms.Proofs₂.VanishingCaseRamified (localCharacter_inv_ne_zero cx_eq_one_of_near_one cx_inv_varpi_eq_one exists_level_localTwist localTwist_mid det_singleEntryDiagonal unitMean_twl_eq_akX_mul_cx)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}

theorem localCharacter_inv_inv (ξ : CharactersOfLevelTrivialAt v ϖ t) (x : (v.adicCompletion k)ˣ) : (cx v ξ.1⁻¹ x)⁻¹ = cx v ξ.1 x := by
  show (((ξ.1⁻¹ : (v.adicCompletion k)ˣ →* ℂˣ) x : ℂˣ) : ℂ)⁻¹ = ((ξ.1 x : ℂˣ) : ℂ)
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv]

theorem listCharacter_one (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (j : ℕ) : chL L j 1 = 1 := by
  unfold chL chX
  rw [map_one, unramifiedCharacter_one, one_mul]

theorem listCharacter_append_of_lt (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) (j : ℕ) (h : j < L.length) (τ : (v.adicCompletion k)ˣ) : chL (L ++ [x]) j τ = chL L j τ := by
  unfold chL chX chU
  beta_reduce
  rw [List.getD_append _ _ _ _ h, List.map_append, List.getD_append _ _ _ _ (by rw [List.length_map]; exact h)]

theorem listCharacter_append_length (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) (τ : (v.adicCompletion k)ˣ) (e : ℤ) (he : ‖τ.val‖ = q v ^ (-e)) : chL (L ++ [x]) L.length τ = cx v x.1.1 τ * x.2 ^ e := by
  unfold chL chX
  beta_reduce
  rw [unramifiedCharacter_eq_zpow _ _ _ e he, List.getD_append_right _ _ _ _ le_rfl, List.map_append, List.getD_append_right _ _ _ _ (by rw [List.length_map]), List.length_map]
  simp

theorem untwisted_torus_equivariance (hb : St_bas) (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (ξ : CharactersOfLevelTrivialAt v ϖ t) (hϖ : Unif v ϖ) {i : ℕ} (hi : i < n)
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hMid : Mid (auxiliaryLocalDatum₂ v ξ F)) {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0) {Ft' : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hL : IsEventualValue P ρ (ak v μ ϖ i (auxiliaryLocalDatum₂ v ξ F)) Ft') (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (hLen : L.length = i)
    (htor : ∀ (τ : Fin n → (v.adicCompletion k)ˣ) g, (∀ j, i ≤ j.val → τ j = 1) → F (dg τ * g) = (∏ j : Fin n, chL L j (τ j) * ((‖(τ j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F g)
    (τ : Fin n → (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) (ht : ∀ j, i + 1 ≤ j.val → τ j = 1) :
    UntwistedByDeterminant ξ Ft' (dg τ * g) = (∏ j : Fin n, chL (L ++ [(ξ, ρ * ((q v ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ))]) j (τ j) * ((‖(τ j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * UntwistedByDeterminant ξ Ft' g := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, ‖(τ ⟨i, hi⟩).val‖ = q v ^ (-e) := by
    have d0 : Valued.v (τ ⟨i, hi⟩).val ≠ 0 := (Valuation.ne_zero_iff _).2 (τ ⟨i, hi⟩).ne_zero
    exact ⟨-WithZero.log (Valued.v (τ ⟨i, hi⟩).val), (((hb k).nrm v _).2.1 _).1 (by rw [neg_neg, WithZero.exp_log d0])⟩
  have hq : 0 < q v := lt_trans zero_lt_one (GeneralLinearForms.Proofs₂.GammaMultiplicativityPair.q_gt v)
  have hu : ‖((ϖ ^ (-e) * τ ⟨i, hi⟩ : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = 1 := by
    rw [Units.val_mul, norm_mul, he, Units.val_zpow_eq_zpow_val, norm_zpow, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.nrm_unif hb v hϖ, _root_.inv_zpow', neg_neg, ← zpow_add₀ hq.ne']
    simp
  have hdec : dg τ = dg (fun j => if j.val < i then τ j else 1) * (ai n i (ϖ ^ e) * ai n i (ϖ ^ (-e) * τ ⟨i, hi⟩)) := by
    rw [← singleEntryDiagonal_mul hm, ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
    unfold ai
    rw [← ((hm _ n).dg).1]
    congr 1
    funext j
    simp only [Pi.mul_apply]
    rcases lt_trichotomy j.val i with h | h | h
    · simp [h, h.ne]
    · have : j = ⟨i, hi⟩ := Fin.ext h
      subst this; simp
    · rw [ht j h]
      simp [h.ne', not_lt.2 h.le]
  have h0 := fun g' => htor (fun j => if j.val < i then τ j else 1) g' fun j hj => by simp [not_lt.2 hj]
  have S1 := fun w => tp2 hlc hc hm μ ξ hi hMid hρ hL w (dg (fun j => if j.val < i then τ j else 1) * w) _ ⟨0, fun j _ u _ => by
    rw [← mul_assoc, show ai n i (ϖ ^ j * u) * dg (fun j => if j.val < i then τ j else 1) = dg (fun j => if j.val < i then τ j else 1) * ai n i (ϖ ^ j * u) from diagonal_mul_comm₂ hm _ _, mul_assoc, h0]⟩
  have S2 : ∀ w, UntwistedByDeterminant ξ Ft' (ai n i (ϖ ^ e) * w) = ρ ^ e * UntwistedByDeterminant ξ Ft' w := fun w => by
    unfold UntwistedByDeterminant
    rw [lim_zpow hm μ _ ϖ i hρ hL, cx_det_ai_mul hm ξ hi, map_zpow, cx_inv_varpi_eq_one, _root_.one_zpow, one_mul]; ring
  have S3 : UntwistedByDeterminant ξ Ft' (ai n i (ϖ ^ (-e) * τ ⟨i, hi⟩) * g) = cx v ξ.1 (τ ⟨i, hi⟩) * UntwistedByDeterminant ξ Ft' g := by
    unfold UntwistedByDeterminant
    rw [tr2 hρ hL g _ 1 ⟨0, fun j _ => by rw [one_mul]; exact unitMean_unit_mul hlc hm μ _ ϖ i _ hu g j⟩, one_mul, cx_det_ai_mul hm ξ hi, map_mul, map_zpow, cx_inv_varpi_eq_one, _root_.one_zpow, one_mul, mul_inv, localCharacter_inv_inv]; ring
  rw [hdec, mul_assoc, mul_assoc, S1, S2, S3, ← mul_assoc, ← mul_assoc]
  congr 1
  have hr : ρ ^ e * cx v ξ.1 (τ ⟨i, hi⟩) = ∏ j : Fin n, if j = ⟨i, hi⟩ then ρ ^ e * cx v ξ.1 (τ ⟨i, hi⟩) else 1 := by simp
  rw [mul_assoc, hr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy j.val i with h | h | h
  · have hj : j ≠ ⟨i, hi⟩ := fun h' => h.ne (congrArg Fin.val h')
    simp only [h, if_true, hj, if_false, mul_one]
    rw [listCharacter_append_of_lt _ _ _ (by rw [hLen]; exact h)]
  · have : j = ⟨i, hi⟩ := Fin.ext h
    subst this
    simp only [lt_irrefl, if_false, if_true, listCharacter_one, Units.val_one, norm_one, Real.one_rpow, Complex.ofReal_one, mul_one, one_mul]
    have := listCharacter_append_length L (ξ, ρ * ((q v ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ)) (τ ⟨i, hi⟩) e he
    rw [hLen] at this
    rw [this, he, mul_assoc, scal ρ _ e, mul_comm]
  · have hj : j ≠ ⟨i, hi⟩ := fun h' => h.ne' (congrArg Fin.val h')
    simp [ht j h, not_lt.2 h.le, hj, listCharacter_one]

end GeneralLinearForms.Proofs₂.LimitFunctionRamified
