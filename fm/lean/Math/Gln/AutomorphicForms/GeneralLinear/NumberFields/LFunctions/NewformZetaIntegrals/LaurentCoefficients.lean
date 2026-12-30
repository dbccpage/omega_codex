import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.LaurentPolynomials

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace NewformZetaDegree
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}
open NewformFunctionalEquation

theorem coef {S : Finset ℤ} {a : ℤ → ℂ} {j : ℤ} {p : ℂ[X]} (h : ∀ X ≠ (0 : ℂ), ∑ e ∈ S, a e * X ^ (j - e) = p.eval X) {i : ℤ} (hi : i ∈ S) (hj : j < i) : a i = 0 := by
  obtain ⟨b, hb⟩ := S.bddAbove
  have hb' : ∀ e ∈ S, e ≤ b := fun e he => hb he
  have bi := hb' i hi
  have : ∑ e ∈ S, Polynomial.monomial (b - e).toNat (a e) = p * Polynomial.X ^ (b - j).toNat := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun X hX => ?_)
    show _ = _
    rw [Polynomial.eval_mul, ← h X hX, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have := hb' e he
    rw [Polynomial.eval_monomial, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hX]
    congr 2; omega
  have := congrArg (·.coeff (b - i).toNat) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_mul_X_pow'] at this
  rw [ite_eq_right (by omega), Finset.sum_eq_single i (fun e he hn => ite_eq_right (by have := hb' e he; omega)) (fun h => absurd hi h), ite_eq_left rfl] at this
  exact this

theorem Psi_mem_testFunctions {t : kv v} (ht : t ≠ 0) (r : Fin (m + 1) → kv v) : Psi v t r ∈ TsF (kv v) (m + 1) := by
  have := (s_GodementJacquet_St_lcF k v).1
  have := LocalLevelDrop.ul (v := v) (adelic_analysis_basis_statement k)
  have c : IsClopen {x : Mx (m + 1) (kv v) | ‖x‖ ≤ 1 ∧ ‖x (Fin.last m) - r‖ ≤ ‖t‖} := by
    convert (IsUltrametricDist.isClopen_closedBall (0 : Mx (m + 1) (kv v)) one_ne_zero).inter
      ((IsUltrametricDist.isClopen_closedBall r (norm_ne_zero_iff.2 ht)).preimage (continuous_apply (Fin.last m))) using 1
    ext x; simp [dist_eq_norm]
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ?_, .intro (isCompact_closedBall 0 1) fun x hx => ite_eq_right fun h => hx (by simpa using h.1)⟩
  by_cases h : ‖x‖ ≤ 1 ∧ ‖x (Fin.last m) - r‖ ≤ ‖t‖
  · exact ⟨_, c.isOpen, h, fun y hy => (ite_eq_left hy).trans (ite_eq_left h).symm⟩
  · exact ⟨_, c.compl.isOpen, h, fun y hy => (ite_eq_right hy).trans (ite_eq_right h).symm⟩

variable [AdeleTopologyProperties k] {F : CuspEigenformOfRank k m} (L : Loc F v)

theorem Y_lin (O : L.Ops) {ι : Type} (s : Finset ι) (b : ι → ℂ) (Ψ : ι → _) (h : ∀ i, Ψ i ∈ TsF (kv v) (m + 1)) :
    ∑ i ∈ s, b i • Ψ i ∈ TsF (kv v) (m + 1) ∧ ∀ X φ, F.V φ → L.Y (∑ i ∈ s, b i • Ψ i) X φ = ∑ i ∈ s, b i • L.Y (Ψ i) X φ := by
  induction s using Finset.induction_on with
  | empty =>
    have z : (0 : Mx (m + 1) (kv v) → ℂ) ∈ TsF (kv v) (m + 1) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
    exact ⟨z, fun X φ hφ => by simpa using (O.linY 0 z 0 z φ φ X 1 hφ hφ).2.1⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨⟨((h i).1.comp (b i * ·)).add ih.1.1, ((h i).2.comp_left (g := (b i * ·)) (mul_zero _)).add ih.1.2⟩,
      fun X φ hφ => by rw [(O.linY _ (h i) _ ih.1 φ φ X _ hφ hφ).2.1, ih.2 X φ hφ]⟩

theorem Y_poly (B : L.Base) (O : L.Ops) {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) (h1 : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ 1) {φ φ'} (hφ : F.V φ) (hφ' : F.V φ') :
    ∃ p : ℂ[X], ∀ X, TranslatedInnerProduct (L.Y Ψ X φ) φ' 1 = p.eval X := by
  obtain ⟨S, hS⟩ := exS L O hΨ hφ
  refine ⟨∑ e ∈ S, (Polynomial.C ((√(q v) : ℂ) ^ (m + 2)) * Polynomial.X) ^ e.toNat * Polynomial.C (TranslatedInnerProduct (TA v L.μ L.β Ψ e φ) φ' 1), fun X => ?_⟩
  rw [Y_pi L B O hΨ hφ hφ' S fun e => (hS e).1, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun e he => ?_
  have : 0 ≤ e := not_lt.1 fun h => (hS e).2 (Finset.sum_eq_zero fun i _ => by
    rw [show LocalMatrixIntegral L.μ (finitePlaceEmbedding v) (restrictToDetValuation (e - i) Ψ) φ = 0 from O.neg Ψ _ φ h1 (by omega), smul_zero]) he
  lift e to ℕ using this
  simp

theorem order_det_baseElement (B : L.Base) (l : ℕ) : od (L.g₀ l).val.det = -((m + 1) * L.d) - l := by
  have h := ((s_LocalSphericalIntegrals_localHaarMeasureProperties k v).2.2.2.1 (GeneralLinearGroup.det (L.g₀ l))).2.1
  have q0 := one_pos.trans B.q1
  have e : (L.g₀ l).val.det = L.δ.val ^ (m + 1) / L.ϖ.val ^ l := by
    simp [Loc.g₀, dg, Fin.prod_univ_castSucc, (Fin.castSucc_lt_last _).ne, pow_succ, mul_div_assoc]
  rw [GeneralLinearGroup.val_det_apply] at h
  nth_rewrite 1 [e] at h
  rw [norm_div, B.pow, norm_pow, L.dif.1, div_inv_eq_mul, ← pow_mul, ← pow_add, ← zpow_natCast, zpow_right_inj₀ q0 B.q1.ne'] at h
  push_cast at h; linear_combination h

theorem exists_PL_eq_sum_Psi (B : L.Base) (l : ℕ) : ∃ (T : Finset (Fin (m + 1) → kv v)) (b : (Fin (m + 1) → kv v) → ℂ), (∀ r ∈ T, ‖r‖ ≤ 1) ∧
    TruncatedCornerCharacter v (L.ϖ.val ^ l) ‖L.δ.val‖ = fun x => (∑ r ∈ T, b r • Psi v (L.ϖ.val ^ l) r) (of.symm (of x * (L.g₀ l)⁻¹.val)) := by
  have := LocalLevelDrop.ul (v := v) (adelic_analysis_basis_statement k)
  have p1 : ‖L.ϖ.val‖ ≤ 1 := by have := B.pow 1; rw [pow_one, pow_one] at this; rw [this]; exact inv_le_one_of_one_le₀ B.q1.le
  obtain ⟨T1, h1⟩ := HermiteNormalFormExistence.res1 (adelic_analysis_basis_statement k) v L.ϖ L.unif
  obtain ⟨T, -, hT, hu⟩ := HermiteNormalFormExistence.res_all L.ϖ.ne_zero p1 h1 l
  rw [← norm_pow] at hu
  generalize ht : L.ϖ.val ^ l = t at hu ⊢
  have t0 : 0 < ‖t‖ := norm_pos_iff.2 (ht ▸ pow_ne_zero _ L.ϖ.ne_zero)
  have d0 : 0 < ‖L.δ.val‖ := norm_pos_iff.2 L.δ.ne_zero
  refine ⟨Fintype.piFinset fun _ => T, fun r => psi (ev v (r (Fin.last m) * (L.δ.val / t))),
    fun r hr => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => hT _ (Fintype.mem_piFinset.1 hr i), funext fun y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : Mx (m + 1) (kv v), y = of.symm (of x * (L.g₀ l).val) := ⟨of.symm (of y * (L.g₀ l)⁻¹.val), by simp [mul_assoc]⟩
  have e : ∀ a b, of.symm (of x * (L.g₀ l).val) a b = x a b * if b = Fin.last m then L.δ.val / t else L.δ.val := fun a b => by
    simp only [Loc.g₀, dg, of_symm_apply, mul_diagonal, of_apply, ← ht]; split_ifs <;> simp
  have h2 : (∀ a b, ‖of.symm (of x * (L.g₀ l).val) a b‖ ≤ if b = Fin.last m then ‖L.δ.val‖ / ‖t‖ else ‖L.δ.val‖) ↔ ‖x‖ ≤ 1 := by
    simp only [pi_norm_le_iff_of_nonneg zero_le_one, e]
    refine forall₂_congr fun a b => ?_
    split_ifs
    · rw [norm_mul, norm_div, mul_le_iff_le_one_left (div_pos d0 t0)]
    · rw [norm_mul, mul_le_iff_le_one_left d0]
  simp only [TruncatedCornerCharacter, h2, Equiv.apply_symm_apply, Units.mul_inv_cancel_right, Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, Psi]
  split_ifs with hx
  · choose r hr hr' using fun i => hu (x (Fin.last m) i) (((norm_le_pi_norm _ i).trans (norm_le_pi_norm x _)).trans hx)
    rw [Finset.sum_eq_single r (fun r' h' hn => by
      rw [ite_eq_right fun h => hn (funext fun i => hr' i _ ⟨Fintype.mem_piFinset.1 h' i, (norm_le_pi_norm _ i).trans h.2⟩), smul_zero])
      fun h => absurd (Fintype.mem_piFinset.2 fun i => (hr i).1) h, ite_eq_left ⟨hx, (pi_norm_le_iff_of_nonneg t0.le).2 fun i => (hr i).2⟩, e, ite_eq_left rfl,
      ← add_sub_cancel (r (Fin.last m)) (x _ _), add_mul]
    refine (L.dif.2.add _ _).trans (congrArg _ (L.dif.2.one _ ?_))
    rw [norm_mul, norm_div, ← mul_div_assoc, div_le_iff₀' t0]
    exact mul_le_mul_of_nonneg_right (hr _).2 d0.le
  · simp [hx]

end NewformZetaDegree
end GeneralLinearForms.Newforms
