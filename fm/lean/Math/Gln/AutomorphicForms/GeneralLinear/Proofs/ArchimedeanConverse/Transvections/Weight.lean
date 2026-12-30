import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Transvections.OnePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransvectionSumFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance
open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates (near_of exists_modulus_congruence_conj)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem congruent_rational_firstTransvection (hb : St_base) (hm : 2 ≤ m) (T : Finset (Pl k)) (M₁ : (Ad k)ˣ) (hI : IsIntegralAdele₂ M₁.val) (s : k) (hs : ∀ v ∈ T, ‖cv v s‖ ≤ ‖pv v M₁.val‖) :
    Cong T M₁ (rat (x01 m s) : G k m) := by
  intro v hv
  rw [gv_rat_x01_eq_x01_cv]
  refine ⟨elementaryUnipotent_mem_maximalCompact (hb.bas k) (hb.cmp k m) (i0 := ⟨0, by omega⟩) (i1 := ⟨1, by omega⟩) rfl rfl v _ ((hs v hv).trans (hI v)), fun a b => ?_⟩
  rw [elementaryUnipotent_val, add_sub_cancel_left, Nn_apply]
  split_ifs
  · exact hs v hv
  · rw [norm_zero]; exact norm_nonneg _

theorem pt (hb : St_base) (hm : 2 ≤ m) {T : Finset (Pl k)} {a : G k m → ℂ} (ha : IsWhittakerWeight T a) {Ma M₁ : (Ad k)ˣ} (hMa : Lev (↑T) Ma a) {u₀ : Pl k} (hu : u₀ ∈ T)
    {δ ϖ₀ : (u₀.adicCompletion k)ˣ} (hd : ‖δ.val‖ * ‖ϖ₀.val‖ = 1) (hE : HasTypeOnDetOne u₀ δ ϖ₀ a) {x₀ : G k m} (hx : gv u₀ x₀ = blockScalarDiagonal 1 ϖ₀) (hI : IsIntegralAdele₂ M₁.val)
    (hM₁ : ∀ y, Cong (T.erase u₀) M₁ y → Cong (T.erase u₀) Ma (x₀⁻¹ * y * x₀)) (s : k) (hs : ∀ v ∈ T.erase u₀, ‖cv v s‖ ≤ ‖pv v M₁.val‖) (hs0 : ‖cv u₀ s‖ ≤ 1) (h : G k m) :
    a (h * rat (x01 m s) * x₀) = psi (ev u₀ (cv u₀ s / ϖ₀)) * a (h * x₀) := by
  have hc := hb.cmp k m
  set z : G k m := x₀⁻¹ * rat (x01 m s) * x₀ with hz
  obtain ⟨z', z1, z2⟩ := exists_adelicGL_truncation hc (T.erase u₀) z
  have zu : gv u₀ z = x01 m (cv u₀ s / ϖ₀) := by
    rw [hz, map_mul, map_mul, map_inv, hx, gv_rat_x01_eq_x01_cv, partialScalar_inv_mul_firstTransvection_mul hm]
  have e1 : a (h * rat (x01 m s) * x₀) = a (h * x₀ * z' * finitePlaceEmbedding u₀ (gv u₀ z)) := by
    refine ha.dep _ _ fun v hv => ?_
    simp only [map_mul]
    rw [z2]
    by_cases hvu : v = u₀
    · subst hvu
      rw [if_neg (by simp), (hc.jF _ _).2.1, hz]
      simp only [map_mul, map_inv]
      group
    · rw [if_pos (Finset.mem_erase.2 ⟨hvu, hv⟩), (hc.jF _ _).2.2 v hvu, hz]
      simp only [map_mul, map_inv]
      group
  have w0 : 0 < ‖ϖ₀.val‖ := norm_pos_iff.2 ϖ₀.ne_zero
  have nb : ‖cv u₀ s / ϖ₀‖ ≤ ‖δ.val‖ := by
    rw [norm_div, div_le_iff₀ w0, hd]; exact hs0
  have cg := hM₁ _ (congruent_rational_firstTransvection hb hm (T.erase u₀) M₁ hI s hs)
  have nr : Near (↑T) 0 Ma z' := by
    refine near_of T Ma z' z1 (fun v hv => ?_) fun v hv => ?_
    · rw [z2, if_neg fun h' => hv (by simpa using (Finset.mem_erase.1 h').2)]
    · rw [z2]
      split_ifs with h'
      · exact cg v h'
      · exact ⟨one_mem _, fun a b => by simp⟩
  rw [e1, zu, hE 1 _ _ (firstTransvection_mem_localSubgroup_of_norm_le u₀ δ _ nb) (det_firstTransvection _), localCharacter_firstTransvection hm, hMa z' _ nr]

theorem ideleCondition_mul {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by rw [Units.val_mul, map_mul, h.1, h'.1, one_mul], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, one_mul]

theorem norm_localComponent_unit_pos (D : (Ad k)ˣ) (u : Pl k) : 0 < ‖pv u D.val‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have : pv u D.val * pv u (D⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem adelicCharacter_zero (hb : St_base) : psi (0 : Ad k) = 1 := by
  have := (hb.psi k).2.2.2.1 0
  rwa [map_zero] at this

theorem mirabolicTwistedWeight_zero (hb : St_base) (a : G k m → ℂ) (h₁ : G k m) : mirabolicTwistedWeight a h₁ 0 = fun h => a (h * h₁) := by
  funext h
  unfold mirabolicTwistedWeight
  rw [Matrix.mulVec_zero]
  have : lastEntry (0 : Fin m → Ad k) = 0 := by unfold lastEntry; simp
  rw [this, adelicCharacter_zero hb, one_mul]

theorem uw_const_mul (c : ℂ) (a : G k m → ℂ) (W : G k (m + 1) → ℂ) (y : G k (m + 1)) : uw (fun h => c * a h) W y = c * uw a W y := by
  unfold uw sumOverUnipotentCosets rs
  rw [← tsum_mul_left]
  exact tsum_congr fun γ => by ring

end GeneralLinearForms.Proofs₂.TransvectionSumFactor
