import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.RootExchangeColumns

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant iteratedLocalOperators)
open GeneralLinearForms.Growth.RootExchange₄ (el cl HeisenbergExchange)
namespace Exchange
open GeneralLinearForms.Growth.RootExchange₄ GeneralLinearForms.Proofs₂
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {n m j : ℕ} {u : Pl K}

def io (le : m ≤ n) (x : Fin (n - m - 1) → Fin m → kv u) : GLv u n := weylUnit _ le * transposeInverse₃ (rows le x) * weylUnit _ le
theorem rootEmbedding_add (le : m ≤ n) (x y : Fin (n - m - 1) → Fin m → kv u) : io le (x + y) = io le x * io le y := by
  simp only [io, rows_add, transposeInv_mul, mul_assoc]
  rw [← mul_assoc (weylUnit _ le) (weylUnit _ le), weylUnit_mul_self, one_mul]
theorem io_mem_Kl (le : m ≤ n) {t : kv u} (ht : ‖t‖ < 1) {x : Fin (n - m - 1) → Fin m → kv u} (hx : ‖x‖ ≤ ‖t‖) : io le x ∈ PrincipalCongruenceSubgroup₉ u n t := by
  have := Kl_conj (weylUnit_mem_KO le) (transposeInv_mem_congruenceSubgroup (rows_Kl le ht hx))
  rwa [inv_eq_of_mul_eq_one_right (weylUnit_mul_self le)] at this
theorem sharp_mul_rows (le : m ≤ n) (W : GLv u n → ℂ) (g x) : sharp m W (g * rows le x) = W (weylUnit _ n.zero_le * transposeInverse₃ g * weylUnit _ le * io le x) := by
  simp only [sharp_eq le, io, transposeInv_mul, mul_assoc]
  rw [← mul_assoc (weylUnit _ le) (weylUnit _ le), weylUnit_mul_self, one_mul]
theorem io_single_neg_eq_el_cl (le : m ≤ n) (r : Fin (n - m - 1)) (hr : r.val + j + 1 = n) (b : Fin m → kv u) : io le (Pi.single r (-b)) = el (cl j b) := by
  have := r.2
  have e1 : of (block n 1 (-Pi.single r (-b))) = 1 + rw (m + r) b := by
    ext a c
    simp only [of_apply, block, Matrix.add_apply, rw_ap, Units.val_one, one_apply, ← Pi.single_neg, neg_neg, Pi.single_apply, Fin.ext_iff, ite_apply, Pi.zero_apply]
    split_ifs <;> first | omega | simp
  have e2 : partialLongWeylElement (kv u) n m *ᵥ (inc _ n m *ᵥ b) = inc _ n m *ᵥ b := by
    funext a
    rw [mulVec, dotProduct, Finset.sum_eq_single a]
    · simp only [partialLongWeylElement, of_apply, inc_ap]; split_ifs <;> first | omega | simp_all
    · intro c _ hc
      simp only [partialLongWeylElement, of_apply, inc_ap, hc.symm, and_false, false_or]; split_ifs <;> first | omega | simp
    · simp
  have e3 : bv (m + r) ᵥ* partialLongWeylElement (kv u) n m = bv j := by
    funext a
    rw [vecMul, dotProduct, Finset.sum_eq_single ⟨m + r, by omega⟩]
    · simp only [partialLongWeylElement, of_apply, bv]; split_ifs <;> first | omega | simp
    · intro c _ hc; simp [bv, show ¬c.val = m + r from fun e => hc (Fin.ext e)]
    · simp
  ext1
  rw [onePlus_val (cl_sq (by omega) b)]
  show partialLongWeylElement _ n m * (of (block n 1 (-Pi.single r (-b))))ᵀ * partialLongWeylElement _ n m = _
  rw [e1, transpose_add, transpose_one, mul_add, add_mul, mul_one, weyl_mul_self le, rw, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul, e2, e3, cl]

def Loc (L : Place u) (le : m ≤ n) (t : kv u) (ν ν' : GLv u n →₀ ℂ) (β : Fin (n - m - 1) → ℝ) : Prop := ∀ W, IsCongruenceRightInvariant u t W → ∀ g,
  IntegrableOn (fun x => act ν W (g * io le x)) {x | ∀ r, ‖x r‖ ≤ β r} (muM L.μ _ m) ∧ act ν' W g = ∫ x in {x | ∀ r, ‖x r‖ ≤ β r}, act ν W (g * io le x) ∂muM L.μ _ m
theorem box_meas {J : ℕ} (β : Fin J → ℝ) : MeasurableSet {x : Fin J → Fin m → kv u | ∀ r, ‖x r‖ ≤ β r} := by
  have := proper u
  rw [Set.ofPred_forall]
  exact (isClosed_iInter fun r => isClosed_le (continuous_apply r).norm continuous_const).measurableSet
variable {L : Place u} {le : m ≤ n} {t : kv u} {ν ν' ρ : GLv u n →₀ ℂ} {β : Fin (n - m - 1) → ℝ}
theorem loc_zero {a : (kv u)ˣ} (ha : ‖a.val‖ < 1) (h : ∀ W, IsCongruenceRightInvariant u t W → IsCongruenceRightInvariant u a.val (act ν W)) :
    Loc L le t ν ((((‖a.val‖ / √‖L.δ.val‖) ^ ((n - m - 1) * m) : ℝ) : ℂ) • ν) fun _ => ‖a.val‖ := fun W hW g => by
  have e : Set.EqOn (fun _ => act ν W g) (fun x => act ν W (g * io le x)) {x | ∀ r, ‖x r‖ ≤ ‖a.val‖} := fun x hx =>
    (smoothOfLevel_iff.1 (h W hW) _ (io_mem_Kl le ha ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hx)) g).symm
  have v := volume_ball (m := m) L (n - m - 1) a
  simp only [pi_norm_le_iff_of_nonneg (ι := Fin (n - m - 1)) (norm_nonneg a.val)] at v
  have f : muM L.μ (n - m - 1) m {x | ∀ r, ‖x r‖ ≤ ‖a.val‖} ≠ ⊤ := fun e' => by
    rw [Measure.real, e', ENNReal.toReal_top] at v
    exact v.not_lt (pow_pos (div_pos (norm_pos_iff.2 a.ne_zero) (Real.sqrt_pos.2 (norm_pos_iff.2 L.δ.ne_zero))) _)
  refine ⟨(integrableOn_const f).congr_fun e (box_meas _), ?_⟩
  rw [← setIntegral_congr_fun (box_meas _) e, setIntegral_const, v, act_smul, real_smul]; rfl
theorem Loc.fix (H : Loc L le t ν ν' β) {a : kv u} (ha : ‖a‖ < 1) (h : ∀ W, IsCongruenceRightInvariant u t W → IsCongruenceRightInvariant u a (act ν W)) (W) (hW : IsCongruenceRightInvariant u t W) {y} (hy : ‖y‖ ≤ ‖a‖) (g) :
    act ν' W (g * io le y) = act ν' W g := by
  rw [(H W hW _).2, (H W hW _).2]
  congr 1; funext x
  rw [mul_assoc, ← rootEmbedding_add, add_comm, rootEmbedding_add, ← mul_assoc, smoothOfLevel_iff.1 (h W hW) _ (io_mem_Kl le ha hy)]
theorem Loc.step (H : Loc L le t ν ν' β) (r : Fin (n - m - 1)) (hr : r.val + j + 1 = n) {B : ℝ} {R : ∀ u : Pl K, Finset (Fin m → kv u)}
    (hR : ∀ y, (∑ b ∈ R u, if ‖y - b‖ ≤ β r then (1 : ℂ) else 0) = if ‖y‖ ≤ B then 1 else 0) (hρ : ∀ W, act ρ W = act (cols n j R u) (act ν' W)) :
    Loc L le t ν ρ (Function.update β r B) := fun W hW g => by
  have := proper u
  have := L.self.haar
  have : (muM L.μ (n - m - 1) m).IsAddLeftInvariant := by
    have : SigmaFinite L.μ := inferInstance
    have : (Measure.pi fun _ : Fin m => L.μ).IsAddLeftInvariant := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin m => L.μ) := inferInstance
    have : MeasurableAdd (Fin m → kv u) := inferInstance
    exact Measure.pi.isAddLeftInvariant _
  have := peel (muM L.μ (n - m - 1) m) (fun i x => ‖x i‖) β r B (fun x => -x r) (fun b => Pi.single r (-b)) (R u) hR (by simp) (by simp [add_comm])
    (fun i hi b x => by simp [hi]) (box_meas _) (box_meas _) (fun x => act ν W (g * io le x)) fun b => by simpa only [rootEmbedding_add, mul_assoc] using (H W hW (g * io le (Pi.single r (-b)))).1
  refine ⟨this.1, Eq.trans ?_ this.2.symm⟩
  rw [hρ, act_cols]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [(H W hW _).2, rootEmbedding_add, mul_assoc, io_single_neg_eq_el_cl le r hr]
open scoped Matrix.Norms.Operator in
theorem smooth_smul₃ (a : ℂ) {φ : AdelicBoundedContinuous K n} (h : IsSmoothVector₃ φ) : IsSmoothVector₃ (a • φ) := (ContDiffOn.const_smul a h).congr fun x (hx : IsUnit x) => by simp [orb, hx]

end Exchange
open Exchange GeneralLinearForms.Growth.RootExchange₄

theorem s_exchange (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h1 : St_series K) (h2 : St_patterns K) (h3 : St_vector K) : St_exchange K := by
  intro L hL n m lt w S M V φ m0 hw hS hM hV lev hφ sm
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have mn : m ≤ n := by omega
  obtain ⟨A, B, hH, hA⟩ := h2 n m w m0 mn hw
  have ind : ∀ i, m ≤ i → i ≤ n → ∃ φ₁ ∈ V, IsSmoothVector₃ φ₁ ∧ ∀ ν M' (B₀ : Pl K → ℝ), IsModulus₂ S M' → (∀ u ∈ S, ‖pv u M'.val‖ < 1 ∧ ∀ W, IsCongruenceRightInvariant u (pv u M.val) W → IsCongruenceRightInvariant u (pv u M'.val) (act (ν u) W)) →
      ∃ ν', ∃ β : Pl K → Fin (n + 1 - m - 1) → ℝ, (∀ u ∈ S, Loc (L u) lt.le (pv u M.val) (ν u) (ν' u) (β u) ∧ ∀ r, (r.val + i < n → β u r = ‖pv u M'.val‖) ∧ (n ≤ r.val + i → B₀ u ≤ β u r)) ∧ ∀ g,
        (∏ u ∈ S, (((‖pv u M'.val‖ / √‖(L u).δ.val‖) ^ ((n + 1 - m - 1) * m) : ℝ) : ℂ)) * co 1 m (TranslationOperatorProduct S ν φ) (up lt.le g) =
          (exp (lnd g) * (((base K m).choose * ∏ u ∈ S, ‖pv u M'.val‖) ^ m : ℝ)) ^ (i - m) * A i (TranslationOperatorProduct S ν' φ₁) (up lt.le g) := fun i hi => by
    induction i, hi using Nat.le_induction with
    | base =>
      refine fun _ => ⟨φ, hφ, sm, fun ν M' B₀ hM' h => ⟨_, _, fun u hu => ⟨loc_zero (a := Units.mk0 _ (localComponent_unit_ne_zero₂ M' u)) (h u hu).1 (h u hu).2, fun r => ⟨fun _ => rfl, fun _ => by omega⟩⟩, fun g => ?_⟩⟩
      rw [Tp_smul_eq_prod_smul, ← (hA _ _ (invariant_prodOperator (hV.2 φ hφ).1)).1]; simp
    | succ j hj ih =>
      intro jn
      obtain ⟨φ₀, v0, s0, ih⟩ := ih (by omega)
      obtain ⟨φ₁, v1, s1, st⟩ := step h3 hL (hH j ⟨hj, jn⟩) hj jn lt.le hS hM hV lev v0 s0
      refine ⟨φ₁, v1, s1, fun ν M' B₀ hM' h => ?_⟩
      obtain ⟨ν', β, lc, gl⟩ := ih ν M' B₀ hM' h
      set r : Fin (n + 1 - m - 1) := ⟨n - 1 - j, by omega⟩ with hr
      have r1 : r.val + (j + 1) + 1 = n + 1 := by simp only [hr]; omega
      obtain ⟨β₀, st⟩ := st ν' M' hM' fun u hu W hW b hb g => by
        rw [← io_single_neg_eq_el_cl lt.le r r1, (lc u hu).1.fix (h u hu).1 (h u hu).2 W hW (by rwa [Pi.norm_single, norm_neg])]
      have hR := fun u => @reps (Fin m → kv u) _ (haveI := proper u; inferInstance) (haveI := ultra u; inferInstance) _ _ (norm_pos_iff.2 (localComponent_unit_ne_zero₂ M' u)) (le_max_left _ (max (β₀ u) (B₀ u)))
      choose R hR using hR
      choose ρ hρ using fun u => act_act' (cols (n + 1) (j + 1) R u) (ν' u)
      refine ⟨ρ, _, fun u hu => ⟨(lc u hu).1.step r r1 (by rw [((lc u hu).2 r).1 (by omega)]; exact hR u) (hρ u), fun r' => ?_⟩, fun g => ?_⟩
      · by_cases e : r' = r
        · subst e; exact ⟨fun _ => by omega, fun _ => by simp⟩
        · have : r'.val ≠ r.val := fun e' => e (Fin.ext e')
          rw [Function.update_of_ne e]
          exact ⟨fun _ => ((lc u hu).2 r').1 (by omega), fun _ => ((lc u hu).2 r').2 (by omega)⟩
      · rw [gl, ((hA _ _ (invariant_prodOperator (hV.2 _ v0).1)).2.2 j ⟨hj, jn⟩).1, ((hA _ _ (invariant_prodOperator (hV.2 _ v1).1)).2.2 j ⟨hj, jn⟩).2, st _ R (fun u => by simp) fun u _ => hR u,
          prodOperator_mul fun u _ => hρ u, mul_ap, show j + 1 - m = j - m + 1 by omega]
        ring
  obtain ⟨φ₁, v1, s1, H⟩ := ind n mn le_rfl
  set a : ℂ := (((base K m).choose * ∏ u ∈ S, √‖(L u).δ.val‖ : ℝ) : ℂ) ^ ((n - m) * m) with ha
  refine ⟨a • φ₁, V.smul_mem a v1, smooth_smul₃ a s1, fun ν => ?_⟩
  choose t t0 ht using fun u => exists_smoothOfLevel_act (ν u) (localComponent_unit_ne_zero₂ M u)
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > (0 : ℝ), ∀ u ∈ S, ε ≤ ‖t u‖ := by
    obtain ⟨ε, h, h'⟩ := (eventually_mem_nhdsWithin.and (((eventually_all_finset S).2 fun u _ => ge_mem_nhds (norm_pos_iff.2 (t0 u))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
    exact ⟨ε, h, h'⟩
  obtain ⟨M', hM', hm⟩ := Proofs₂.WhittakerSeriesGluing.exM (adelic_analysis_basis_statement K) S ε ε0
  choose B₀ hB using fun u => (h1 u (L u).inv (n + 1) m lt.le m0).1 (t u) (t0 u)
  obtain ⟨ν', β, lc, gl⟩ := H ν M' B₀ hM' fun u hu => ⟨(hm u hu).1, fun W hW => smoothOfLevel_mono (ht u W hW) ((hm u hu).2.trans (hε u hu))⟩
  refine ⟨ν', fun u hu W h hl hW => ?_, fun g => ?_⟩
  · rw [sharp_eq lt.le, ((lc u hu).1 W hW _).2, rowIntegral_eq _ lt.le]
    simp only [← sharp_mul_rows]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by_contra fun h0 => hx fun r => ?_
    exact (norm_le_pi_norm x r).trans ((hB u _ h x ((hl.act _).sharp lt.le) (smoothOfLevel_sharp lt.le (ht u W hW)) (by rwa [extendByZero_block lt.le])).trans (((lc u hu).2 r).2 (by omega)))
  · rw [← coe_Tp_eq_actL, ← coe_Tp_eq_actL, ← (hA _ _ (invariant_prodOperator (hV.2 _ (V.smul_mem a v1)).1)).2.1, map_smul, map_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul]
    have g1 := gl g
    have p1 : ((∏ u ∈ S, ‖pv u M'.val‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Finset.prod_pos fun u _ => norm_pos_iff.2 (localComponent_unit_ne_zero₂ M' u)).ne'
    have p2 : ((∏ u ∈ S, √‖(L u).δ.val‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Finset.prod_pos fun u _ => Real.sqrt_pos.2 (norm_pos_iff.2 (L u).δ.ne_zero)).ne'
    rw [← ofReal_prod, Finset.prod_pow, Finset.prod_div_distrib, show n + 1 - m - 1 = n - m by omega, ofReal_pow, ofReal_pow, ofReal_div, ofReal_mul, mul_pow, ← exp_nat_mul, ← pow_mul', Nat.cast_sub mn,
      div_pow, mul_pow] at g1
    rw [ha, ofReal_mul, mul_pow, show ((n + 1 : ℕ) - m - 1 : ℂ) = n - m by push_cast; ring]
    field_simp at g1
    rw [g1]; ring

end GeneralLinearForms.Pairs
