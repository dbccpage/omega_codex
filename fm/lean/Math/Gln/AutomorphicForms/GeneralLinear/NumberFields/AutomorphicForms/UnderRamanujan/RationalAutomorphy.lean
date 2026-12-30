import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.Coefficients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Descent
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.WeakTransfers

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Link
open GeneralLinearForms.Descent hiding auxiliary_assembly_step_holds degs was indM waP spl unr fl frame4
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
variable {K : Type} [Field K] [NumberField K]

structure WeakAutomorphyResIndRules (K : Type) [Field K] [NumberField K] : Prop where
  pow : ∀ (v : Pl ℚ) (j : ℕ), ∃ m ≤ Module.finrank ℚ K, (j = 0 → 0 < m) ∧ ∀ γ, ps j (IR K γ v) = (m : ℕ) * ps j (γ v)
  up : ∀ γ : Sys ℚ, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (res K γ)
  down : ∀ α : Sys K, IsWeaklyAutomorphic α → IsWeaklyAutomorphic (inductionToRat α)

theorem powerSum_ind_res_eq_mul (v : Pl ℚ) (j : ℕ) : ∃ m ≤ Module.finrank ℚ K, (j = 0 → 0 < m) ∧ ∀ γ, ps j (IR K γ v) = (m : ℕ) * ps j (γ v) := by
  have D := Descent.degs K
  have nt := numberFieldPlaces_aux_holds ℚ K
  choose T _ hT using D.fib
  refine ⟨∑ w ∈ T v, if w.asIdeal.inertiaDeg (𝓞 ℚ) ∣ j then w.asIdeal.inertiaDeg (𝓞 ℚ) else 0, ?_, ?_, fun γ => ?_⟩
  · rw [← RootPowerSums.sum_ramificationIdx_mul_inertiaDeg₂ (hT v)]
    refine Finset.sum_le_sum fun w _ => ?_
    have := w.isPrime
    split_ifs
    · exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
    · exact Nat.zero_le _
  · rintro rfl
    obtain ⟨w, hw⟩ := nt.2.1 v
    exact Finset.sum_pos (fun u _ => by simpa using (nt.2.2 u).1) ⟨w, (hT v w).2 hw⟩
  · rw [IR, inductionToRat_eq_sum_nthRoots hT, RootPowerSums.ps_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [res, (hT v w).1 hw, Multiset.bind_map, FunctorialLifts₂.ps_bind]
    simp only [RootPowerSums.ps_roots (nt.2.2 w).1]
    rw [Multiset.sum_map_mul_left, FunctorialLifts₂.ps]

variable [RamH]

open GeneralLinearForms.LanglandsGroupStatements.Uniq in
theorem rise_at (cone : Cone) (ir : WeakAutomorphyResIndRules K) {R} (P : Pre_s R) (hQ : ∀ γ, R ℚ γ → IsWeaklyAutomorphic γ) [IsGalois ℚ K] (α) (hα : R K α) : IsWeaklyAutomorphic α := by
  have W := was K
  have X := allFieldsUnramifiedCharacterRules_holds K
  obtain ⟨⟨χ, hχ⟩, hres, -⟩ := chi K
  obtain ⟨Λ⟩ := P.level K
  have iα : In α := ⟨(spl K _ Λ α hα).1, fun e he => hQ _ (P.induce K _ (P.twist K α e hα he))⟩
  have bα := (auxiliary_parameter_step_holds K).tm α iα.1
  have g1 : ∀ v : Pl K, Hk.gal (1 : Gal(K/ℚ)) v = v := fun v => HeightOneSpectrum.ext (one_smul _ _)
  have c1 : Chr χ := by simpa only [g1] using (hχ 1).1
  have n0 : ∀ v, χ v ≠ 0 := fun v h => by simpa [h] using X.norm χ c1 v
  obtain ⟨c, wc, hc⟩ := cone K _ (Finset.univ.erase (1 : Gal(K/ℚ))) (tr α) (fun σ v => tr α (Hk.gal σ v))
    (fun σ j => (fun v => χ (Hk.gal σ v) / χ v) ^ j) (fun j => sX α (χ ^ j)) bα
    (fun σ hσ => ⟨bα.imp fun _ h _ => h _, Rise.orth (X.mul _ _ (hχ σ).1 (X.inv χ c1)) ((hχ σ).2 (Finset.ne_of_mem_erase hσ))⟩)
    fun j => ⟨(W.tw ∅ _ _ (X.inv _ (X.pow _ j c1))).1 (ir.up _ (iα.2 _ (X.pow _ j c1))), by
      filter_upwards [hres] with v hv
      have h1 : tr (res K (inductionToRat (tw α (χ ^ j)))) v = ∑ σ : Gal(K/ℚ), tr (tw α (χ ^ j)) (Hk.gal σ v) := by
        unfold tr
        rw [hv]
        exact map_sum Multiset.sumAddMonoidHom _ _
      simp only [sX, Pi.add_apply, Finset.sum_apply, tr_tw, h1, Finset.sum_mul, Pi.inv_apply, Pi.pow_apply, Pi.mul_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), g1, mul_inv_cancel_right₀ (pow_ne_zero j (n0 v))]
      refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
      rw [mul_assoc, ← div_eq_mul_inv, ← div_pow, mul_comm]⟩
  exact W.congr _ _ wc (uqA K α c iα ⟨W.tm c wc, fun e he => ir.down _ ((W.tw ∅ c e he).1 wc)⟩ hc).symm

open GeneralLinearForms.LanglandsGroupStatements.Pair Part in
theorem part_at (I : WeakAutomorphyResIndRules K) {R} (P : Pre_s R) (ds : ∀ γ, R ℚ γ → IsWeaklyAutomorphic γ) (hK : ∀ S c, IsUnimodularCuspidalOff S c → R K c) (S c) (hc : IsUnimodularCuspidalOff S c) : R ℚ c := by
  have M := auxiliary_parameter_step_holds ℚ
  have wr := I.up c hc.wa
  have wα : IsWeaklyAutomorphic (IR K c) := I.down _ wr
  have rα : R ℚ (IR K c) := by
    obtain ⟨T, r, b, hb, e⟩ := wr.fam
    exact P.induce K _ (P.congr K _ _ (P.sum K r b fun i => hK T _ (hb i)) ((ev_notMem T).mono fun v hv => by rw [e v hv, Finset.sum_apply]))
  have nz : ¬ HasMeanInnerProduct (tr c) (tr (IR K c)) 0 := fun h => by
    have z : HasMeanInnerProduct (tr (IR K c)) (tr (IR K c)) 0 := by
      refine M.zero _ fun ε hε => ⟨_, _, bd_smul (Module.finrank ℚ K : ℂ) (bounded_mul_conj (bt hc.wa) (bt wα)), .of_forall fun v => ?_, M.mul _ _ _ h, by simpa using hε.le⟩
      obtain ⟨m, hm, -, e⟩ := I.pow v 1
      have e1 : tr (IR K c) v = m * tr c v := by simpa [FunctorialLifts₂.ps, tr] using e c
      have e2 : ((Module.finrank ℚ K : ℂ) • fun v => tr c v * conj (tr (IR K c) v)) v = ((Module.finrank ℚ K * (m * ‖tr c v‖ ^ 2) : ℝ) : ℂ) := by
        simp only [Pi.smul_apply, smul_eq_mul, e1, map_mul, map_natCast]
        push_cast
        rw [← mul_conj']
        ring
      rw [e2, ofReal_re, norm_mul, RCLike.norm_conj, e1, norm_mul, Complex.norm_natCast]
      have : (m : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hm
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ m * ‖tr c v‖ ^ 2)
      linarith
    refine ne hc ((zero wα z).mono fun v hv => ?_)
    obtain ⟨m, -, m0, e⟩ := I.pow v 0
    simpa [FunctorialLifts₂.ps, hv, (m0 rfl).ne'] using e c
  obtain ⟨δ, w, e⟩ := mem ℚ S c _ hc wα nz
  exact ((s_part_s R P).1 ℚ ds S c hc).2 _ δ rα w e


theorem unitary {Y : RealIsobaricSum K} {v a} (h : Y.HasIsobaricSatakeParameters v a) (n1 : ∀ z ∈ a, ‖z‖ = 1) : Y.Unitary := fun i => by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 ((hb i).1.symm ▸ (Y.f i).pos : 0 < (b i).card)
  have hq : (1 : ℝ) < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  have := n1 _ (e ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hz⟩)
  rw [norm_mul, unr K _ v _ (hb i) z hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_zero (q v),
    Real.rpow_right_inj (by linarith) hq.ne'] at this
  exact neg_eq_zero.1 this

theorem ir0 (wi : WeakInduction ℚ K) (wb : WeakBaseChange ℚ K) : WeakAutomorphyResIndRules K :=
  ⟨powerSum_ind_res_eq_mul, fun _ h => isWeaklyAutomorphic_baseChange (degs K) (was K) (fl K) wb h, fun α h => weaklyAutomorphic_ind_rat wi α h⟩

theorem inverseRootRules_of_weakInduction₂ (wi : WeakInduction ℚ K) (c6 : AdelicTransferComparison.UnramifiedBaseChangeTransfer ℚ K) : InductionRestrictionRules K := by
  have D := degs K
  have A := s_lr K (unr K)
  have ind := LocalRootsTwistInduction.induce A (s_lr ℚ (unr ℚ)) wi
  have up := fun (γ : Sys ℚ) (h : IsWeaklyAutomorphic γ) => isWeaklyAutomorphic_baseChange D (was K) (fl K) (fun f _ => (c6 f).imp fun _ => Eventually.of_forall) h
  choose T _ hT using D.fib
  refine ⟨powerSum_ind_res_eq_mul, fun v hv γ => ?_, up, fun α h => (ind α h).1, fun S r c γ hc e v hv => ?_⟩
  · rw [IR, inductionToRat_eq_sum_nthRoots hT, ← RootPowerSums.sum_ramificationIdx_mul_inertiaDeg₂ (hT v), Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨a, b⟩ := hv w ((hT v w).1 hw)
    have : Polynomial.nthRoots 1 = fun z : ℂ => ({z} : Multiset ℂ) := funext fun z => by simp [Polynomial.nthRoots]
    simpa [res, a, b, (hT v w).1 hw, this] using Multiset.bind_singleton (s := γ v) id
  · have off := D.up _ (ev_notMem S)
    have rs : ∀ w : Pl K, w.under (𝓞 ℚ) ∉ S → res K γ w = (∑ i, res K (c i)) w := fun w hw => by
      simp only [Finset.sum_apply, res, e _ hw]
      exact map_sum (Multiset.mapAddMonoidHom _) _ _
    have wγ : IsWeaklyAutomorphic γ := (IsWeaklyAutomorphic.sum Finset.univ c fun i _ => (hc i).wa).congr ((ev_notMem S).mono fun u hu => by simp [e u hu])
    rw [IR, (ind _ (up γ wγ)).2, inductionToRat_eq_sum_nthRoots hT, inductionToRat_eq_sum_nthRoots hT]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw : w.under (𝓞 ℚ) ∉ S := (hT v w).1 hw ▸ hv
    rw [A.congr _ _ (off.mono rs), RootPowerSums.lr_sum A _ _ fun i => up _ (hc i).wa, rs w hw, Finset.sum_apply, Finset.sum_apply]
    refine congrArg (Multiset.bind · _) (Finset.sum_congr rfl fun i _ => ?_)
    obtain ⟨f, hf⟩ := (hc i).1
    obtain ⟨Y, s⟩ := c6 f
    have u : Y.Unitary := unitary (s w _ (hf _ hw)) fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_pow, (hc i).2 _ hw y hy, one_pow]
    exact (A.sat Y (res K (c i)) ⟨u, off.mono fun x hx => s x _ (hf _ hx)⟩).2 w _ (s w _ (hf _ hw))

theorem automorphic_rat_of_potential (wi : ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K) (bc : ∀ (K : Type) [Field K] [NumberField K], AdelicTransferComparison.UnramifiedBaseChangeTransfer ℚ K)
    (pot : Potential) : NoTransfers.AutomorphyOverRat := fun L _ _ Θ hE γ h =>
  have P := s_pre_s L Θ hE
  have ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  have ⟨Λ⟩ := labels hE hA ℚ
  have aQ := s_lr ℚ (unr ℚ)
  have ir : Irs := fun K _ _ => inverseRootRules_of_weakInduction₂ (wi K) (bc K)
  s_patch s_tr (s_cmp s_refl aQ) aQ ir (s_near aQ (s_cone s_lim s_null) ir) _
    ⟨P.level, ⟨level hA Λ, s_sub (slicesOverRationalsImplication_holds s_one) L Z Θ N hE hA ℚ Λ⟩, P.one, P.congr, P.sum, P.twist, P.induce, P.restrict⟩ γ h (pot L Θ hE γ h)

theorem rationalParameterCorrespondence_of_automorphic (aut : NoTransfers.AutomorphyOverRat) (wi : WeakInduction ℚ GaussianRationalField) (wb : WeakBaseChange ℚ GaussianRationalField) (ti : HalfIntegralAtInfinity GaussianRationalField) (hG : A.Geo) : RationalParameterCorrespondence := by
  have cy := FormsAsCovers.Close.cyclotomic
  have I2 : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  have : IsTotallyComplex GaussianRationalField := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) GaussianRationalField (by norm_num)
  have geo : Geo := fun n hn f => hG GaussianRationalField n f hn (allowedExponents_of_halfIntegral GaussianRationalField I2.degree ti n (by omega) f)
  intro L _ _ Θ hE
  have I := ir0 wi wb
  have P := s_pre_s L Θ hE
  have wQ := aut L Θ hE
  have : IsGalois ℚ GaussianRationalField := @IsCyclotomicExtension.isGalois {4} ℚ GaussianRationalField _ _ _ FormsAsCovers.Close.cyclotomic
  have wK : ∀ α : Sys GaussianRationalField, LanglandsGroupTheory.Represents Θ α → IsWeaklyAutomorphic α := rise_at (s_cone s_lim s_null) I P wQ
  have g : ∀ n (f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField), LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f) := fun n f => by
    refine s_geo_s s_rankin L Θ hE GaussianRationalField (fun α h => ?_) n f fun hn => geo n hn f
    obtain ⟨S, r, c, hc, e⟩ := (wK α h).fam
    refine ⟨S, r, c, fun i => ⟨hc i, ((s_part_s _ P).1 GaussianRationalField wK S _ (hc i)).2 α (∑ j ∈ Finset.univ.erase i, c j) h
      ((was GaussianRationalField).sum _ _ _ fun j _ => (hc j).wa) (S.eventually_cofinite_notMem.mono fun v hv => ?_)⟩, e⟩
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), e v hv, Finset.sum_apply]
  refine ⟨wQ, fun S c hc => part_at I P wQ (fun T d ⟨⟨f, hf⟩, _⟩ => ?_) S c hc⟩
  obtain ⟨E, h⟩ := (s_eig GaussianRationalField).1 f T d hf
  exact (g _ (toReleaseK E)).congr (T.eventually_cofinite_notMem.mono h)

end GeneralLinearForms.UnderRamanujan
