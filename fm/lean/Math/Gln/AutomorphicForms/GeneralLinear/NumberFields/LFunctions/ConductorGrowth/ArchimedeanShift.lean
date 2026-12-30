import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.CayleyIdentity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.FunctionalEquationExponent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.EulerProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.InducedFrobeniusLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.Completions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.SphericalWhittaker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.CuspidalClass

noncomputable section
namespace GeneralLinearForms.Growth
open NumberField GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology Grand.Cusp Grand.Jacquet Complex
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open GeneralLinearForms.Arcs GeneralLinearForms.Arcs.BoundAtInfinity GeneralLinearForms.Arcs.LocalTensorProducts GeneralLinearForms.Main.Top GeneralLinearForms.Local Shift
open SteinbergForms.Analysis.Standard (euler euler_inv hasProd_euler)
open scoped Classical ComplexConjugate Matrix.Norms.Operator
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

theorem divide {H P : ℂ → ℂ} (d : Differentiable ℂ P) {z : ℂ} (n : P z ≠ 0) (h : ∀ s, ∃ u, AnalyticAt ℂ u s ∧ ∀ᶠ t in 𝓝 s, u t * P t = H t) :
    ∃ L, Differentiable ℂ L ∧ ∀ s, L s * P s = H s := by
  choose u a e using h
  refine ⟨fun s => u s s, fun s => (a s).differentiableAt.congr_of_eventuallyEq ?_, fun s => (e s).self_of_nhds⟩
  filter_upwards [(a s).eventually_analyticAt, (e s).eventually_nhds] with t b f
  have p := (d.analyticAt t).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => n (congrFun
    (AnalyticOnNhd.eq_of_eventuallyEq (g := 0) (fun z _ => d.analyticAt z) (fun _ _ => analyticAt_const) h) z)
  exact tendsto_nhds_unique_of_eventuallyEq ((a t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (b.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((p.and (((e t).and f).filter_mono nhdsWithin_le_nhds)).mono fun x h => mul_right_cancel₀ h.1 (h.2.1.trans h.2.2.symm))

theorem both (hr : 2 ≤ r) {α : Place E → Fin r → ℂ} {β} {g : Place E → ℂ → ℂ} {T : Finset (Place E)} {f : GA r E → ℂ} (hl : ∀ v, IsLocal v α (β v) (g v)) (hf : InClass α f) (hT : IsForm T α f)
    (sd : ∀ v ∉ T, SelfDual (localAdditiveCharacter₂ 1 v)) (n1 : ∀ v ∉ T, ∀ i, ‖α v i‖ = 1) (x : GA r E) : ∃ Z Y : (RealMat r r E → ℂ) → ℂ → ℂ, ∀ B, Bump B → Differentiable ℂ (Z B) ∧
      (FarRight fun s => Z B s = eulerTw 1 β s * ((∏ v ∈ T, g v (placeNormNegPow v s)) * zInf B s f x)) ∧ ∀ s : ℂ, (s.re < -r → Z B s = conj (euler T α (conj (1 - s))) * Y B s) ∧
        Y (del B) s = ((2 * Real.pi * I) ^ r) ^ (2 * Fintype.card (E →+* ℂ)) * Y B (s - 2) := by
  have : NeZero r := ⟨by omega⟩
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨c, -, hten⟩ := s_tensor (E := E) r
  obtain ⟨σ, hσ⟩ := s_euler (E := E) r (by omega)
  obtain ⟨m, hm, hlev⟩ := hf.2
  choose Ψ' s1 _ s3 s4 _ using fun v : Place E => exists_test v (eventually_local (n := r) hm v)
  set Ψ : ∀ v : Place E, Mv r v → ℂ := fun v => if v ∈ T then Ψ' v else truncatedLocalMatrixCharacter v 0
  have hon : ∀ v ∈ T, Ψ v = Ψ' v := fun v hv => ite_eq_left hv
  have hoff : ∀ v ∉ T, Ψ v = truncatedLocalMatrixCharacter v 0 := fun v hv => ite_eq_right hv
  have hΨ : ∀ v, IsStep (Ψ v) := fun v => by
    by_cases hv : v ∈ T
    · rw [hon v hv]; exact s1 v
    · rw [hoff v hv]; exact FinitePlaceFourierBounds.isStep_localMatrixCharacter 0
  let Φ : (RealMat r r E → ℂ) → Mat r r E → ℂ := fun B X => B (realMat X) * ∏ᶠ v, Ψ v fun i j => ev v (X i j)
  have ten := fun B hb => hten B Ψ (Φ B) hb hΨ (T.eventually_cofinite_notMem.mono hoff) fun _ => rfl
  have hhat : ∀ B, Bump B → ∀ Y, tilde (Φ B) Y = c * (∫ x, archMatrixCharacterTwist B (-Yᵀ) x) * ((∏ v ∈ T, ft (Ψ' v) (part v Yᵀ)) * if Off T Yᵀ then 1 else 0) := fun B hb Y => by
    rw [tilde, (ten B hb).2, finprod_eq (S := T) Yᵀ fun v hv => by rw [hoff v hv, ft_localMatrixCharacter_zero_eq_ite (sd v hv)]; rfl]
    rw [Finset.prod_congr rfl fun v hv => by rw [hon v hv]]; rfl
  refine ⟨fun B s => op (Φ B) (s + (r - 1) / 2) f x, fun B s => bad T (tilde (Φ B)) (fun y => f (dual (dual x * y))) (r - (s + (r - 1) / 2)), fun B hb => ?_⟩
  have hB := (ten B hb).1
  refine ⟨(differentiable_op hB hT.1 x).comp (f := fun s : ℂ => s + (r - 1) / 2) (by fun_prop), ⟨max σ r, fun s hs => ?_⟩, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · simp only [max_lt_iff] at hs
    have e := congrFun (hσ α β g T f B Ψ 1 s (fun v => ⟨hl v, hΨ v, by simp⟩) hf hT hb hoff (.inl rfl) hs.1) x
    simp only [Pi.one_apply, one_mul, chi, one_pow, finprod_one, mul_one] at e
    rw [foldr_eq (c := fun v => g v (placeNormNegPow v s)) _ fun v hv b => by
      rw [hon v (by simpa using hv)]
      refine yl_eq_smul_of_principal_invariant (hl v) (s1 v) (s3 v) (s4 v) ?_ (fun κ hκ g => by simp only [Pi.smul_apply, hlev κ hκ]) s
      simpa using ((s_class (E := E)).lin r α b f 0).1 hf ((s_class (E := E)).zero r α ∅).1, Finset.prod_map_toList, Pi.smul_apply, zInf_smul] at e
    beta_reduce
    rw [op_eq hr hB hT.1 (by simp; linarith [hs.2]), ← smul_eq_mul, ← e]
    simp only [Arcs.act, Φ, mul_comm (power _ _)]
  · have z : (r : ℝ) < (r - (s + (r - 1) / 2) : ℂ).re := by simp; linarith
    beta_reduce
    rw [op_dual hr hB hT.1, op_eq hr (bruhat_tilde hB) hT.1.dual z, integral_euler hT.dual (bruhat_tilde hB).rapid ⟨fun {X} h v hv i j => ?_,
      tilde_congr fun X h v hv => ?_⟩ z fun v hv i => by simp [n1 v hv i], ← euler_inv n1, conj_conj]
    · congr 2; ring
    · simp only [hhat B hb, ne_eq, mul_eq_zero, not_or, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
      exact (LocalTensorProducts.norm_le_iff zero_le_one).1 (h.2.2 v hv) j i
    · have := right_ne_zero_of_mul h
      rw [finprod_eq (S := T) X fun v hv => by rw [hoff v hv]; simp [truncatedLocalMatrixCharacter]; rfl] at this
      exact (LocalTensorProducts.norm_le_iff zero_le_one).1 ((by simpa using right_ne_zero_of_mul this : Off T X) v hv)
  · simp only [bad, ← integral_const_mul]
    refine setIntegral_congr_fun isOpen_unitsOff.measurableSet fun y hy => ?_
    simp only [hhat B hb, hhat _ (bump_del hb)]
    by_cases z : ∏ v ∈ T, ft (Ψ' v) (part v y.1ᵀ) = 0
    · simp [z]
    rw [integral_del_matrixCharacter_dual hb (mem_unitsOff.2 fun v _ => ?_), Shift.power_eq, Shift.power_eq, Shift.power_eq (r - _), show (r - (s - 2 + (r - 1) / 2) : ℂ) = r - (s + (r - 1) / 2) + 2 by ring,
      add_mul, Complex.exp_add]
    · ring
    by_cases hv : v ∈ T
    · obtain ⟨κ, ⟨hκ, -⟩, e⟩ := s3 v _ (Finset.prod_ne_zero_iff.1 z v hv)
      obtain ⟨a, b⟩ := LocalHaarMeasure.mem_K.1 hκ
      rw [e] at a b
      exact LocalHaarMeasure.mem_K.2 ⟨fun i j => a j i, by rw [← det_transpose]; exact b⟩
    · exact mem_unitsOff.1 hy v hv

theorem s_shift (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : St_shift k := by
  refine fun M hM => ⟨((2 * Real.pi * I) ^ M) ^ (2 * Fintype.card (k →+* ℂ)), by simp, ?_⟩
  rintro S - un f α β a l rfl p rt co
  have : NeZero f.n := ⟨by omega⟩
  have A := s_lr k (Descent.unr k)
  have rk : NoTransfers.IsCuspidalSystemOfRank S f.n α := ⟨f, rfl, p⟩
  obtain ⟨φ, N, cl, -, -, lev, sat⟩ := s_LocalZetaFunction_classNonemptyWithParameters k f S α p
  have cf := cl.choose
  have (v : Place k) : ∃ b : Fin f.n → ℂ, v ∉ S → Finset.univ.val.map b = α v := by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h => (h hv).elim⟩
    have h := (rk.card v hv).1
    generalize α v = b, f.n = n at h
    induction b using Quotient.inductionOn with | h l => ?_
    obtain rfl : l.length = n := h
    exact ⟨l.get, fun _ => by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  choose γ hγ using this
  obtain ⟨φ0, cu⟩ := isCuspForm_iff.1 (Main.SatakeParameterComparison.isCuspForm s_Ra_adelesLocallyCompact adelic_analysis_box_statement adelic_analysis_strong_approximation adelicAnalysis_average_holds adelicAnalysis_cusp_holds cf)
  have hT : IsForm S γ φ := ⟨cu, fun v hv => Main.SatakeParameterComparison.hasSatake (hγ v hv ▸ sat v hv)⟩
  obtain ⟨m, m0, hm⟩ := (JacquetLanglandsSteinberg.s_cls k).near f.n _ ((adelicAnalysis_aux_three_holds k f.n).opn 1 N one_pos)
  have hf : InClass γ φ := ⟨⟨S, hT⟩, m, m0, fun κ h g => lev κ g ⟨by simp [(hm κ h).2], (hm κ h).1.2⟩⟩
  obtain ⟨cf', β', eig, rt', g⟩ := t_local f.n f.pos γ φ hf φ0
  choose g hl using g
  have off := LanglandsGroupStatements.ev_notMem S
  obtain rfl : lr α = β := (A.congr _ _ (off.mono fun v hv => (LanglandsGroupStatements.FunctorialLifts₂.sat_eq (p v hv)).symm)).trans (B.hasRoots A f β (off.mono fun v hv => ⟨_, p v hv⟩) rt).2
  obtain rfl : lr α = β' := (A.congr _ _ (off.mono fun v hv => (LanglandsGroupStatements.FunctorialLifts₂.sat_eq (g := ⟨_, _, φ, cf'⟩) (sat v hv)).symm)).trans (B.hasRoots A ⟨_, _, φ, cf'⟩ β' eig rt').2
  refine ⟨fun v => ⟨(hl v).roots.1, (hl v).roots.2, fun hv => ⟨rk.lr v hv, (rk.card v hv).2⟩⟩, ?_⟩
  have n1 : ∀ v ∉ S, ∀ i, ‖γ v i‖ = 1 := fun v hv i => (rk.card v hv).2 _ (hγ v hv ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  obtain ⟨x, hx⟩ := Function.ne_iff.1 φ0
  obtain ⟨Z, Y, hZ⟩ := both hM hl hf hT (fun v hv y => by
    simp only [← FinitePlaceFourierBounds.psi_eq, ← LocalZetaIntegralTheory.psi_eq]
    exact Steinberg.HeckeEigenfunctionLastRow.ps_dual (v := v) ⟨un.1, fun D hD u hu => un.2 D hD u (by rw [not_not.1 hu]; exact hv)⟩ y) n1 x
  obtain ⟨H, u, j, dH, -, eH, rfl | ⟨-, h, -⟩, -⟩ := Link.G.std p
  swap; · omega
  simp only [Multiset.replicate_zero, Link.G.pol, Multiset.map_zero, Multiset.prod_zero, div_one] at eH
  choose c δ c0 sh using fun v => (hl v).shape
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun s => ∏ v ∈ S, pol (lr α v) (placeNormNegPow v s) := ⟨_, rfl⟩
  have dP : Differentiable ℂ P := hP ▸ .fun_finsetProd fun v _ => (diff_pol _).comp differentiable_placeNormNegPow
  have q0 : ∀ v : Place k, (pnorm v : ℂ) ≠ 0 := pnorm_ne_zero
  have P0 : ∀ s : ℂ, 1 / 2 ≤ s.re → P s ≠ 0 := fun s hs => hP ▸ Finset.prod_ne_zero_iff.2 fun v _ => Multiset.prod_ne_zero fun h => by
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
    have e1 : ‖z‖ * (pnorm v : ℝ) ^ (-s.re) = 1 := by rw [← ZetaIntegralContinuation.norm_placeNormNegPow, ← norm_mul, ← sub_eq_zero.1 e, norm_one]
    have q := LocalZetaIntegralTheory.q_two v
    rw [Real.rpow_neg (by linarith), mul_inv_eq_one₀ (by positivity)] at e1
    have := (hl v).roots.2 z hz
    rw [e1, ← Real.rpow_mul_natCast (by linarith)] at this
    exact this.not_ge (by simpa using Real.rpow_le_rpow_of_exponent_le (y := 1) (show (1 : ℝ) ≤ pnorm v by linarith) (by push_cast; linarith))
  have gP : ∀ s, ∏ v ∈ S, g v (placeNormNegPow v s) = (∏ v ∈ S, c v * placeNormNegPow v s ^ δ v) * conj (P (conj (1 - s))) := fun s => by
    simp only [hP, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [sh v _ (placeNormNegPow_apply_ne_zero s), ← LocalZetaIntegralTheory.pol_conj]
    congr 3
    rw [placeNormNegPow, placeNormNegPow, ← map_neg, cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_pos.ne), conj_natCast, cpow_neg _ (1 - s), sub_eq_add_neg, cpow_add _ _ (q0 v), cpow_one]
  have k0 : ∀ s, ∏ v ∈ S, c v * placeNormNegPow v s ^ δ v ≠ 0 := fun s => Finset.prod_ne_zero_iff.2 fun v _ => mul_ne_zero (c0 v) (zpow_ne_zero _ (placeNormNegPow_apply_ne_zero s))
  have eu : ∀ s : ℂ, 2 < s.re → eulerTw 1 (lr α) s * P s = H s ∧ euler S γ s = H s := fun s hs => by
    refine ⟨?_, (hasProd_euler n1 (by linarith)).unique ?_⟩
    · have := ((S.hasProd fun v => (pol (lr α v) (placeNormNegPow v s))⁻¹).mul_compl ((NoTransfers.euler_congr rk.lr H).2 eH s hs)).tprod_eq
      simp only [eulerTw, Pi.one_apply, one_mul, this, Finset.prod_inv_distrib, ← congrFun hP s]
      field_simp [P0 s (by linarith)]
    · convert eH s hs using 2 with v
      beta_reduce
      rw [← hγ v v.2, Finset.prod_inv_distrib, SatakeSystemBackground.eulerFactorPolynomial, Multiset.map_map]; rfl
  have bc : Bc φ := LocalZetaIntegralTheory.isBoundedContinuous_of_inClass hf
  have dG := fun B hb => (Differentiable.fun_finsetProd (u := S) fun v _ => diff_g (hl v)).mul (differentiable_zInf (φ := B) hb bc x)
  obtain ⟨L, dL, hL⟩ := divide (H := H) dP (P0 1 (by norm_num)) fun s => by
    rcases le_total (1 / 2) s.re with h | h
    · exact ⟨H / P, (dH.analyticAt s).div (dP.analyticAt s) (P0 s h), (dP.continuous.continuousAt.eventually_ne (P0 s h)).mono fun t ht => div_mul_cancel₀ _ ht⟩
    obtain ⟨B, hb, ne⟩ := zInf_ne bc hx s
    obtain ⟨dZ, ⟨σ, e⟩, -⟩ := hZ B hb
    have key := eq_of_large (dZ.mul dP) (dH.mul (dG B hb)) (σ := max σ 2) fun t ht => by
      simp only [max_lt_iff] at ht
      simp only [Pi.mul_apply, e t ht.1, ← (eu t ht.2).1]; ring
    have ne : (∏ v ∈ S, g v (placeNormNegPow v s)) * zInf B s φ x ≠ 0 := mul_ne_zero (gP s ▸ mul_ne_zero (k0 s) (by simpa using P0 (conj (1 - s)) (by simp; linarith))) ne
    refine ⟨_, (dZ.analyticAt s).div ((dG B hb).analyticAt s) ne, ((dG B hb).continuous.continuousAt.eventually_ne ne).mono fun t ht => ?_⟩
    rw [Pi.div_apply, div_mul_eq_mul_div, div_eq_iff ht]
    exact congrFun key t
  have st : ∀ s : ℂ, 2 < s.re → L s = eulerTw 1 (lr α) s := fun s hs => mul_right_cancel₀ (P0 s (by linarith)) ((hL s).trans (eu s hs).1.symm)
  have eqn : ∀ B, Bump B → ∀ s : ℂ, s.re < -f.n → L s * (∏ v ∈ S, c v * placeNormNegPow v s ^ δ v) * zInf B s φ x = conj (L (conj (1 - s))) * Y B s := fun B hb s hs => by
    obtain ⟨dZ, ⟨σ, e⟩, lf⟩ := hZ B hb
    have key := congrFun (eq_of_large dZ (dL.mul (dG B hb)) (σ := max σ 2) fun t ht => by
      simp only [max_lt_iff] at ht
      simp only [Pi.mul_apply, e t ht.1, st t ht.2]) s
    have : (2 : ℝ) ≤ f.n := by exact_mod_cast hM
    simp only [(lf s).1 hs, (eu (conj (1 - s)) (by simp; linarith)).2, ← hL, Pi.mul_apply, gP, _root_.map_mul] at key
    exact mul_right_cancel₀ (b := conj (P (conj (1 - s)))) (by simpa using P0 (conj (1 - s)) (by simp; linarith)) (by linear_combination -key)
  have dc : Differentiable ℂ fun s => conj (L (conj s)) := fun s => differentiableAt_conj_conj_iff.2 (dL (conj s))
  refine ⟨L, ⟨dL, 2, st⟩, fun s => ?_⟩
  rw [← neg_neg s]
  refine congrFun (eq_of_large (u := fun s => _ * L (-s - 2) * conj (L (conj (1 - -s)))) (v := fun s => _ * ((∑ σ, l σ).map fun z => (-s - 1 + z) * (-s - 2 + z)).prod *
    L (-s) * conj (L (conj (3 - -s)))) (.mul (by fun_prop) (dc.comp (f := fun s => 1 - -s) (by fun_prop)))
    (.mul (.mul (.const_mul (Link.G.dprod _ _ fun _ => by fun_prop) _) (by fun_prop)) (dc.comp (f := fun s => 3 - -s) (by fun_prop))) (σ := f.n) fun t ht => ?_) (-s)
  obtain ⟨s, rfl⟩ := neg_surjective t
  simp only [neg_neg, neg_re] at ht ⊢
  obtain ⟨B, hb, ne⟩ := zInf_ne bc hx (s - 2)
  have e1 := eqn _ (bump_del hb) s (by linarith)
  have e2 := eqn B hb (s - 2) (by simp; linarith)
  rw [zInf_del hb bc.1 (wi cl bc.1 co.inf), ((hZ B hb).2.2 s).2] at e1
  have e3 : ∏ v ∈ S, c v * placeNormNegPow v s ^ δ v = (∏ v ∈ S, (RamanujanSelberg.q v : ℂ) ^ ((a v : ℤ) - (lr α v).card)) ^ 2 * ∏ v ∈ S, c v * placeNormNegPow v (s - 2) ^ δ v := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    obtain ⟨μ, _, t, gs, o⟩ := co.fin v hv
    have := zpow_ne_zero (δ v) (q0 v)
    rw [← neg_sub, ← delta cl hf hx (hl v) (rt v).1 (c0 v) (sh v) gs o, show (RamanujanSelberg.q v : ℂ) = pnorm v from rfl, placeNormNegPow, placeNormNegPow, neg_sub, sub_eq_add_neg, cpow_add _ _ (q0 v),
      cpow_ofNat, mul_zpow, sq (pnorm v : ℂ), mul_zpow, _root_.zpow_neg]
    field_simp
  rw [e3] at e1
  rw [show 1 - (s - 2) = 3 - s by ring] at e2
  refine mul_right_cancel₀ (mul_ne_zero (k0 (s - 2)) ne) ?_
  linear_combination ((2 * Real.pi * I) ^ f.n) ^ (2 * Fintype.card (k →+* ℂ)) * conj (L (conj (1 - s))) * e2 - conj (L (conj (3 - s))) * e1

end GeneralLinearForms.Growth
