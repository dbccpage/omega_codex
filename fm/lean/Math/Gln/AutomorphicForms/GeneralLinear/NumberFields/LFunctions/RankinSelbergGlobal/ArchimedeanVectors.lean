import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.GlobalEquationSide

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Pairs.Global
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN LocalTorusSeries FactorsOverPlaces cu IsTrivialAtInfinityAndOn₂ iteratedLocalOperators)
open GeneralLinearForms.Proofs₂.ZetaIntegralOneSide (mv LocalFactorRemainder ph)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {n m : ℕ} {S : Finset (Pl K)} {V : Submodule ℂ (AdelicBoundedContinuous K n)}
theorem blockEmbedding_archEmbedding (le : m ≤ n) (y : GL (Fin m) (EE K)) : up le (jE y : G K m) = jE (up le y) :=
  (adelicAnalysis_aux_three_holds K n).ext _ _ ((map_up _ le _).trans (by rw [((adelicAnalysis_aux_three_holds K n).jE _).1]; exact congrArg _ ((adelicAnalysis_aux_three_holds K m).jE _).1)) fun u =>
    (map_up _ le _).trans (by rw [((adelicAnalysis_aux_three_holds K n).jE _).2, ← map_one (up le)]; exact congrArg _ (((adelicAnalysis_aux_three_holds K m).jE _).2 u))
structure Vec (V : Submodule ℂ (AdelicBoundedContinuous K n)) (F : (Fin m → EE K) → AdelicBoundedContinuous K n) : Prop where
  cont : Continuous F
  mem y : F y ∈ V
  lt : m < n → (∀ y, F y = F 0) ∧ IsSmoothVector₃ (F 0)
  eq : m = n → ∀ N : ℕ, ∃ C, ∀ y, (1 + ‖y‖) ^ N * ‖F y‖ ≤ C

theorem bump (le : m ≤ n) (m0 : 0 < m) (hV : Growth.Spc V) {φ : AdelicBoundedContinuous K n} (hφ : φ ∈ V) (sφ : IsSmoothVector₃ φ) (φ1 : co 1 0 φ 1 = 1) {φ' : AdelicBoundedContinuous K m} (iq : IsInvariantRationalUnipotentFromRow m φ') (φ1' : co (-1) 0 φ' 1 = 1) :
    ∃ F : (Fin m → EE K) → AdelicBoundedContinuous K n, Vec V F ∧ (m = n → ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F) ∧
      ∫ g in {g | ∀ u, NK u g}, arch le (fun y g => co 1 0 (F y) (jE g)) (fun g => co (-1) 0 φ' (jE g)) (n + 1) (glInfiniteComponent g) ∂qm K m 0 ≠ 0 := by
  have C := adelicAnalysis_aux_three_holds K m
  obtain ⟨X, x1, x2, -⟩ := trivial_extension_datum_exists K
  have xj : ∀ g, X.j le (jE g) * 1 = jE (up le g) := fun g => by
    rw [mul_one, ← blockEmbedding_archEmbedding, Ext.j, x1]; exact congrArg (up le) (by ext; simp)
  obtain ⟨ε, M, ε0, -, hε⟩ := C.nhd' {h | 0 < (co (-1) 0 φ' h).re} ((isOpen_lt continuous_const (continuous_re.comp (co_cont _ 0 φ'))).mem_nhds (by simp [φ1']))
  obtain ⟨v, hv⟩ := smooth_vectors_aux_three K K m n X le V φ (min ε (1 / 2)) m0 (by positivity) hV.1 hV.2 hφ sφ
  set P := arch le (fun y g => co 1 0 (v y) (jE g)) (fun g => co (-1) 0 φ' (jE g)) (n + 1) with hP
  have ne : ∫ g in {g | ∀ u, NK u g}, P (glInfiniteComponent g) ∂qm K m 0 ≠ 0 := by
    have r := unfolded_reg le m0 1 (Φ := fun x => v (pinf ∘ x)) (hv.diff.continuous.comp (continuous_pi fun i => (adelic_analysis_basis_statement K).cont.1.comp (continuous_apply i))) (fun x => (hV.2 _ (hv.mem _).1).1) iq (n + 1)
    have e : P = fun y => unfolded le 1 (fun x => v (pinf ∘ x)) φ' (n + 1) (jE y) := funext fun y => by
      rw [hP, arch, unfolded, blockEmbedding_archEmbedding, ← lastRow_map, show GeneralLinearGroup.map pinf (jE y) = y from (C.jE y).1]
    have z : ∀ y g, Uni y → P (y * g) = P g := fun y g hy => by simp only [e, map_mul, r.2 _ _ (unipotent_iff_zs_zero.1 (unipotent_archEmbedding hy))]
    have c : Continuous fun h : G K m => P (glInfiniteComponent h) := e ▸ r.1.comp (C.cont.2.1.comp C.cont.1)
    have s : ∀ g, P g ≠ 0 → ∃ u σ, Uni u ∧ ‖σ.val - 1‖ ≤ 1 / 2 ∧ g = u * σ ∧ 0 ≤ (P g).re := fun g hg => by
      obtain h | ⟨u, σ, r, hu, hσ, rfl, r0, h⟩ := hv.supp g
      · have := h 1 (map_one _)
        rw [xj, x2] at this
        exact (hg (by rw [hP, arch, this, zero_mul, zero_mul])).elim
      refine ⟨u, σ, hu, hσ.trans (min_le_right _ _), rfl, ?_⟩
      have := h 1 (map_one _)
      rw [xj, x2, φ1, mul_one] at this
      have p := hε (jE σ) ⟨by rw [(C.jE σ).1]; exact hσ.trans (min_le_left _ _), fun _ h => (h trivial).elim, fun w => by simp [(C.jE σ).2]⟩
      rw [z _ _ hu, hP, arch, this, show ((n : ℂ) + 1 - (n - m) / 2) * lnd (jE σ : G K m) = (((n + 1 - (n - m) / 2) * lnd (jE σ : G K m) : ℝ) : ℂ) by push_cast; rfl, ← ofReal_exp,
        re_mul_ofReal, re_ofReal_mul]
      exact mul_nonneg (mul_nonneg r0 p.le) (Real.exp_pos _).le
    have p1 : P 1 = 1 := by
      have := hv.one 1 (map_one _)
      rw [x2, φ1] at this
      have l := (reduction_theory_aux_two K m).lnd.2.2 1
      rw [map_one] at l
      simp only [hP, arch, map_one, this, φ1', l]; simp
    obtain ⟨ε', M', ε0', hM, h⟩ := C.nhd' {h | 1 / 2 < (P (glInfiniteComponent h)).re} ((isOpen_lt continuous_const (continuous_re.comp c)).mem_nhds (by simp only [Set.mem_ofPred_eq, Function.comp, map_one, p1]; norm_num))
    have := (s_GammaMultiplicativity_St_prZ K m ∅ _ 1 (min ε' (1 / 2)) M' c (fun y g hy => by rw [map_mul, z _ _ (unipotent_archComponent (unipotent_iff_zs_zero.2 hy))]) one_ne_zero (by positivity) (min_le_right _ _) hM
      (fun h hh h0 => ?_) (fun h _ => ?_) fun y hy => ?_).2
    · simpa using this
    · obtain ⟨u, σ, hu, hσ, e, -⟩ := s _ h0
      obtain ⟨y, y1, y2, -, hy⟩ := exists_unipotent_mul_isIntegralOffPlaces hh
      refine ⟨jE u⁻¹ * y, uni_mul (unipotent_archEmbedding (uni_inv hu)) y1, s_GammaMultiplicativity_ballOfRadiusHalfInclusion K m _ ?_ fun w => ?_⟩
      · rwa [map_mul, map_mul, (C.jE _).1, y2, e, mul_one, inv_mul_cancel_left]
      · rw [mul_assoc, map_mul, (C.jE _).2, one_mul]; exact hy w (by simp)
    · rw [div_one]
      by_cases h0 : P (glInfiniteComponent h) = 0
      · simp [h0]
      · obtain ⟨_, _, -, -, -, p⟩ := s _ h0; exact p
    · rw [div_one]; exact (h y ⟨hy.1.trans (min_le_left _ _), hy.2⟩).le
  obtain lt | e := le.lt_or_eq
  · obtain ⟨w, wV, sw, hw⟩ := hv.top lt
    refine ⟨fun _ => w, ⟨continuous_const, fun _ => wV, fun _ => ⟨fun _ => rfl, sw⟩, fun e => (lt.ne e).elim⟩, fun e => (lt.ne e).elim, ?_⟩
    convert ne using 3 with g
    have := hw 0 m0 (glInfiniteComponent g) 1 (map_one _)
    rw [xj, x2] at this
    rw [hP, arch, arch, this]
  · refine ⟨v, ⟨hv.diff.continuous, fun y => (hv.mem y).1, fun lt => (lt.ne e).elim, fun _ N => ?_⟩, fun _ => ⟨hv.diff, hv.cpt⟩, ne⟩
    have := hv.diff.continuous
    obtain ⟨B, hB⟩ := (show Continuous fun y => (1 + ‖y‖) ^ N * ‖v y‖ by fun_prop).bounded_above_of_compact_support hv.cpt.norm.mul_left
    exact ⟨B, fun y => (le_abs_self _).trans (hB y)⟩

theorem tsum_nz {f : (Fin n → K) → ℂ} (h : f 0 = 0) : ∑' ξ : NonzeroVector K n, f ξ.1 = ∑' ξ, f ξ :=
  tsum_subtype_eq_of_support_subset (s := {ξ | ξ ≠ 0}) fun _ hx e => hx (e ▸ h)
theorem fin_zero {Φ : ∀ u : Pl K, (Fin m → kv u) → ℂ} {u} (hu : u ∈ S) (h : Φ u 0 = 0) {x} (hx : x = 0) : finitePart S Φ x = 0 := by
  rw [hx, finitePart, Finset.prod_eq_zero hu (h ▸ congrArg _ (funext fun _ => map_zero _)), ite_self]

theorem dual (h15 : St_poisson K) (h18 : St_exchange K) (L : ∀ u : Pl K, Place u) (hL : ∀ u, IsStandard (L u).μ (L u).ψ) (le : m ≤ n) (m0 : 0 < m) (U : IsUnramifiedCharacterOff (1 : K) S) {M} (hM : IsModulus₂ S M)
    (hV : Growth.Spc V) (lv : ∀ ψ ∈ V, Lev Set.univ M ψ) {F : (Fin m → EE K) → AdelicBoundedContinuous K n} (hF : Vec V F) (sF : m = n → ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F) :
    ∃ F' : (Fin m → EE K) → AdelicBoundedContinuous K n, Vec V F' ∧ ∀ ν, ∃ ν₁,
      (∀ u ∈ S, ∀ W h, Left (L u).ψ W → IsCongruenceRightInvariant u (pv u M.val) W → sharp m (act (ν₁ u) W) (up le h) = rowIntegral (L u).μ (sharp m (act (ν u) W)) h) ∧
      ∀ (T T₁ : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n) (d : ∀ u : Pl K, Datum u n m) φ' g, (∀ φ, ⇑(T φ) = iteratedLocalOperators S ν φ) → (∀ φ, ⇑(T₁ φ) = iteratedLocalOperators S ν₁ φ) →
        (∀ u ∈ S, IsLocallyConstant (d u).Φ ∧ HasCompactSupport (d u).Φ) → (∃ u ∈ S, (L u).Vanishes (d u)) →
        folded le 1 (fam S (fun u => (d u).Φ) fun y => T (F y)) φ' g = exp ((n - m - 1 : ℂ) * lnd g) *
          folded le (-1) (fam S (fun u => hat (L u).μ (L u).ψ (d u).Φ) fun y => sharpL le (T₁ (F' y))) (sharpL le_rfl φ') (transposeInverse₃ g) := by
  obtain lt | rfl := le.lt_or_eq
  · obtain ⟨φ, φV, sφ, H⟩ := h18 L hL n m lt (weylUnit K le) S M V (F 0) m0 rfl U hM hV lv (hF.mem 0) (hF.lt lt).2
    refine ⟨fun _ => φ, ⟨continuous_const, fun _ => φV, fun _ => ⟨fun _ => rfl, sφ⟩, fun e => (lt.ne e).elim⟩, fun ν => (H ν).imp fun ν₁ h => ⟨h.1, fun T T₁ d φ' g hT hT₁ _ _ => ?_⟩⟩
    have := h.2 g
    rw [dualMean, show rat (weylUnit K le) = weylUnit (Ad K) le from map_weyl _ le, transposeInv_blockEmbedding, weylUnit_up, mul_assoc, weylUnit_mul_self, mul_one] at this
    simp only [folded, fam, lt.ne, ite_false, one_smul, coe_sharpL, hT, hT₁, (hF.lt lt).1 (pinf ∘ _), this, transposeInv_transposeInv₃, weylUnit_self, mul_one, mul_assoc]
  · obtain ⟨F', c, mem, dec, H⟩ := h15 L hL m S V F U hV.1 hF.mem (sF rfl).1 (sF rfl).2
    refine ⟨F', ⟨c, mem, fun lt => (lt.ne rfl).elim, fun _ => dec⟩, fun ν => ⟨ν, fun u _ W h _ _ => (rowIntegral_of_le _ le m.le_succ _ h).symm, fun T T₁ d φ' g hT hT₁ hd ⟨u, hu, h0⟩ => ?_⟩⟩
    have := H (fun u => (d u).Φ) (BoundedContinuousFunction.evalCLM ℂ g ∘L T) g hd
    have r : (ra 0 : Fin m → Ad K) = 0 := funext fun _ => map_zero _
    rw [← tsum_nz (by rw [fin_zero hu h0.1 (by simp [r]), zero_mul]), ← tsum_nz (f := fun ξ => finitePart S _ (g.inv *ᵥ ra ξ) * _) (by rw [fin_zero hu h0.2 (by simp [r]), zero_mul])] at this
    have t : ∀ x, x ᵥ* (transposeInverse₃ g).val = g.inv *ᵥ x := fun x => vecMul_transpose _ _
    simp only [ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply, hT] at this
    simp only [folded, fam, ite_true, BoundedContinuousFunction.smul_apply, smul_eq_mul, coe_sharpL, hT, hT₁, up_self, this, transposeInv_transposeInv₃, weylUnit_self, mul_one, mul_assoc, t]
    simp

end GeneralLinearForms.Pairs.Global
