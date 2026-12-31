import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass.PrimitivesWithSupports
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ}
namespace Top

theorem norm_inv_nat (n : ℕ) : ‖(n : ℂ_[p])⁻¹‖ ≤ n := by
  rcases n.eq_zero_or_pos with rfl | h; · simp
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'),
    Padic.valuation_natCast, zpow_neg, inv_inv]
  exact_mod_cast Nat.le_of_dvd h pow_padicValNat_dvd

variable (p) in
theorem exists_log : ∃ g : ℂ_[p] → ℂ_[p], (∀ z, AnalyticAt ℂ_[p] g z) ∧
    ∀ z, ‖z‖ < 1 → HasSum (fun n : ℕ => (n : ℂ_[p])⁻¹ * z ^ n) (g z) ∧ HasDerivAt g (1 - z)⁻¹ z := by
  let q := FormalMultilinearSeries.ofScalars ℂ_[p] fun n : ℕ => (n : ℂ_[p])⁻¹
  have le : 1 ≤ q.radius := ENNReal.le_of_forall_nnreal_lt fun r l => q.le_radius_of_tendsto (squeeze_zero (fun _ => by positivity)
    (fun n => by rw [FormalMultilinearSeries.ofScalars_norm]; gcongr; exact norm_inv_nat n) (tendsto_self_mul_const_pow_of_lt_one r.coe_nonneg (mod_cast l)))
  have e : Metric.eball (0 : ℂ_[p]) 1 = Metric.ball 0 1 := Metric.eball_coe (ε := 1)
  have h := ((q.hasFPowerSeriesOnBall (one_pos.trans_le le)).mono one_pos le).congr eqOn_indicator.symm
  refine ⟨_, fun z => (em _).elim h.analyticAt_of_mem fun n => (analyticAt_const (v := 0)).congr ?_, fun z l => ?_⟩
  · rw [e] at n ⊢
    exact eventually_of_mem ((IsUltrametricDist.isClosed_ball _ _).compl_mem_nhds n) fun _ m => (indicator_of_notMem m _).symm
  have m := e.ge (mem_ball_zero_iff.2 l)
  refine ⟨by simpa [q, mul_comm] using h.hasSum m, (h.analyticAt_of_mem m).differentiableAt.hasDerivAt.congr_deriv (HasSum.unique ?_ (hasSum_geometric_of_norm_lt_one l))⟩
  simpa [q, Nat.cast_add_one_ne_zero] using (h.fderiv.hasSum m).mapL (.apply ℂ_[p] ℂ_[p] (1 : ℂ_[p]))

theorem dlog_near {r r' : ℝ} (a b : R) (c : ℂ_[p]) (m n : ℕ) (h : 0 < r) (h' : 0 < r') : ∃ F : CylinderFunction ℂ_[p] R, ∀ x : Pt p R, r < x a → r' < x b →
    x (a ^ m - c • b ^ n) < x (a ^ m) → x.IsAnalyticNear F ∧ (m : ℂ_[p]) • AlexanderSpanierDeRhamCochain.dlog r a - (n : ℂ_[p]) • AlexanderSpanierDeRhamCochain.dlog r' b - AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.fn F) ∈ deRhamComplex.null x := by
  classical
  obtain ⟨g, an, hg⟩ := exists_log p
  let U (u : R → ℂ_[p]) := (u a ^ m - c * u b ^ n) / u a ^ m
  obtain ⟨F, hF⟩ : ∃ F : CylinderFunction ℂ_[p] R, ∀ u, r < ‖u a‖ → F u = g (U u) := by
    obtain ⟨s, G, hG, e⟩ := ((.X a ^ m - c • .X b ^ n) * .inv r a ^ m : CylinderFunction ℂ_[p] R).isCyl
    exact ⟨.mk _ ⟨s, g ∘ G, fun _ => (an _).comp (hG _), fun _ => rfl⟩, fun u l => congrArg g (by simp [← e, CylinderFunction.inv_apply, h, l, U, div_eq_mul_inv])⟩
  refine ⟨F, fun x la lb lt => ?_⟩
  replace la := (x.tendsto_coord a).eventually_const_lt la; replace lb := (x.tendsto_coord b).eventually_const_lt lb
  have pos := (x.nonneg _).trans_lt lt
  obtain ⟨q, q0, q1⟩ := exists_between ((div_lt_one pos).2 lt)
  have sm : ∀ᶠ u in x.near, ‖U u‖ ≤ q := Tendsto.eventually_le_const q0 (by
    simpa [U, Pi.div_def] using (x.tendsto_eval (.X a ^ m - c • .X b ^ n)).div ((x.tendsto_coord a).pow m) (map_pow x a m ▸ pos.ne'))
  constructor
  · have co := x.thick.coord
    obtain ⟨N, hN, u⟩ := (AnalyticGerms₂.mem_germs (F := U)).1 (AnalyticGerms₂.germs_congr (mul_mem (sub_mem (pow_mem (co a) m) (Subalgebra.smul_mem _ (pow_mem (co b) n) c))
      (pow_mem (AnalyticGerms₂.germs_inv (co a) h (la.mono fun _ => le_of_lt)) m)) (.of_forall (by simp [U, div_eq_mul_inv])))
    exact (Pt.isAnalytic_iff_mem_germs.2 (AnalyticGerms₂.mem_germs.2 ⟨_, inter_mem hN sm, AnalyticGerms₂.series (F := g ∘ U) (fun n => Subalgebra.smul_mem _ (pow_mem (AnalyticGerms₂.mono u inter_subset_left) n) (n : ℂ_[p])⁻¹)
      (tendsto_self_mul_const_pow_of_lt_one ((div_nonneg (x.nonneg _) pos.le).trans q0.le) q1)
      (fun n u m => norm_mul_le_of_le (norm_inv_nat n) ((norm_pow (U u) n).trans_le (pow_le_pow_left₀ (norm_nonneg _) m.2 n)))
      fun u m => (hg _ (q1.trans_le' m.2)).1⟩)).congr (la.mono fun u l => (hF u l).symm)
  have big (G : CylinderFunction ℂ_[p] R) : ∀ᶠ s : Finset R in atTop, AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.fn G) = ∑ i ∈ s, AlexanderSpanierDeRhamCochain.fn (CylinderFunction.pd i G) * AlexanderSpanierDeRhamCochain.form (.dX i) :=
    eventually_atTop.2 (G.isCyl.imp fun s h t le => by
      simp only [AlexanderSpanierDeRhamCochain.fn, AlgHom.comp_apply, AlexanderSpanierDeRhamCochain.D_form, Form.d_fn, Form.dFn_eq (F := G) (h.rename id le), map_sum, map_mul])
  obtain ⟨s, e₁, e₂, e₃⟩ := ((big F).and ((big (.X a)).and (big (.X b)))).exists
  simp only [AlexanderSpanierDeRhamCochain.dlog, AlexanderSpanierDeRhamCochain.var, AlexanderSpanierDeRhamCochain.inv, e₁, e₂, e₃, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  suffices AlexanderSpanierDeRhamCochain.fn ((m : ℂ_[p]) • (.inv r a * .pd i (.X a)) - (n : ℂ_[p]) • (.inv r' b * .pd i (.X b)) - CylinderFunction.pd i F) ∈ deRhamComplex.null x by
    simpa only [map_sub, map_smul, map_mul, sub_mul, smul_mul_assoc, mul_assoc] using AlexanderSpanierDeRhamCochain.null_mul this _
  apply AlexanderSpanierDeRhamCochain.null_fn
  filter_upwards [la, lb, sm] with u la lb sm
  have a0 := norm_pos_iff.1 (h.trans la); have b0 := norm_pos_iff.1 (h'.trans lb)
  have pw (a) (ne : u a ≠ 0) (m : ℕ) : HasDerivAt (fun t => Function.update u i t a ^ m) (m * u a ^ m / u a * CylinderFunction.pd i (.X a) u) (u i) :=
    ((CylinderFunction.hasDerivAt_partialDeriv i (.X a) u).fun_pow m).congr_deriv (by cases m <;> simp [pow_succ, mul_div_assoc, ne])
  have := (hg _ (sm.trans_lt q1)).2.comp_of_eq (u i) (((pw a a0 m).fun_sub ((pw b b0 n).const_mul c)).fun_div (pw a a0 m) (by simp [a0])) (by simp [U])
  have := (CylinderFunction.hasDerivAt_partialDeriv i F u).unique (this.congr_of_eventuallyEq
    (((CylinderFunction.hasDerivAt_partialDeriv i (.X a) u).continuousAt.norm.eventually_const_lt (u := r) (by simpa)).mono fun t => hF (Function.update u i t)))
  have c0 : c ≠ 0 := fun e => q1.not_ge (by simpa [U, e, a0] using sm)
  simp [this, CylinderFunction.inv_apply, h, h', la, lb, U, one_sub_div (pow_ne_zero m a0)]; field_simp; ring

theorem dlog_exact {r r' : ℝ} {a b : R} {c : ℂ_[p]} {m n : ℕ} (h : 0 < r) (h' : 0 < r') (H : ∀ x ∈ Z, r < x a ∧ r' < x b ∧ x (a ^ m - c • b ^ n) < x (a ^ m)) :
    ExactIn Z univ 1 ((m : ℂ_[p]) • AlexanderSpanierDeRhamCochain.dlog r a - (n : ℂ_[p]) • AlexanderSpanierDeRhamCochain.dlog r' b) := by
  obtain ⟨F, hF⟩ := dlog_near a b c m n h h'
  have this (x m) := hF x (H x m).1 (H x m).2.1 (H x m).2.2
  exact ⟨sub_mem (AlexanderSpanierDeRhamCochain.deg_smul dlog_deg _) (AlexanderSpanierDeRhamCochain.deg_smul dlog_deg _), AlexanderSpanierDeRhamCochain.fn F, ⟨AlexanderSpanierDeRhamCochain.deg_fn F, fun x m => AlexanderSpanierDeRhamCochain.reg_fn (this x m).1, by simp⟩, fun x m => (this x m).2⟩

theorem top_near {r r' : ℝ} {a b : R} {c : ℂ_[p]} {m n : ℕ} (h : 0 < r) (h' : 0 < r') (same : ∀ x ∈ Z, cmp (x a) r = cmp (x b) r')
    (H : ∀ x ∈ Z, x b = r' → x (a ^ m - c • b ^ n) < x (a ^ m)) :
    ExactIn Z {x | x b = r'} 2 ((m : ℂ_[p]) • AlexanderSpanierDeRhamCochain.top r a - (n : ℂ_[p]) • AlexanderSpanierDeRhamCochain.top r' b) := by
  obtain ⟨F, hF⟩ := dlog_near a b c m n (half_pos h) (half_pos h')
  have la (x z e) := (half_lt_self h).trans_le ((eq_iff_eq_of_cmp_eq_cmp (same x z)).2 e).ge
  have hF (x z e) := hF x (la x z e) ((half_lt_self h').trans_le e.ge) (H x z e)
  have u : ChainIn Z (Z ∩ {x | x b = r'}) 0 (AlexanderSpanierDeRhamCochain.ind {x | x a ≤ r} - AlexanderSpanierDeRhamCochain.ind {x | x b ≤ r'}) := by
    refine ⟨sub_mem (AlexanderSpanierDeRhamCochain.deg_ind _) (AlexanderSpanierDeRhamCochain.deg_ind _), fun _ _ => sub_mem (AlexanderSpanierDeRhamCochain.reg_step _) (AlexanderSpanierDeRhamCochain.reg_step _), fun x z n => st_eq.1 ?_⟩
    rcases lt_or_gt_of_ne (not_and.1 n z) with l | l
    · rw [st_in l, st_in ((lt_iff_lt_of_cmp_eq_cmp (same x z)).2 l)]
    · rw [st_out l, st_out (not_le.1 (mt (le_iff_le_of_cmp_eq_cmp (same x z)).1 l.not_ge))]
  have u := (u.mul_dlog fun x m => la x m.1 m.2).smul m
  have rim := AlexanderSpanierDeRhamCochain.cocycle_rim (Z := Z) r' b
  have dg := AlexanderSpanierDeRhamCochain.deg_mul rim.1 (AlexanderSpanierDeRhamCochain.deg_fn F)
  rw [show (1 + 0 : ℤ) = 2 - 1 from rfl] at dg; rw [show (0 + 1 : ℤ) = 2 - 1 from rfl] at u
  have nu (x : Pt p R) (n : x b ≠ r') := AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne n) (AlexanderSpanierDeRhamCochain.fn F)
  refine ⟨sub_mem (AlexanderSpanierDeRhamCochain.deg_smul (AlexanderSpanierDeRhamCochain.top_cocycle (Z := Z) h a).1 _) (AlexanderSpanierDeRhamCochain.deg_smul (AlexanderSpanierDeRhamCochain.top_cocycle (Z := Z) h' b).1 _), _,
    ⟨sub_mem u.1 dg, fun x z => sub_mem (u.2 x z) ((em _).elim (fun e => AlexanderSpanierDeRhamCochain.reg_mul (rim.2 x z) (AlexanderSpanierDeRhamCochain.reg_fn (hF x z e).1))
      fun n => AlexanderSpanierDeRhamCochain.reg_of_null (nu x n)), fun x z n => sub_mem (u.3 x z fun m => n m.2) (nu x n)⟩, fun x z => ?_⟩
  convert (em _).elim (fun e => AlexanderSpanierDeRhamCochain.mul_null (AlexanderSpanierDeRhamCochain.radialCocycle r' b) (hF x z e).2) fun n => AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne n) _ using 1
  rw [map_sub, AlexanderSpanierDeRhamCochain.D_mul rim.1]
  simp only [map_smul, sub_mul, map_sub, AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_ind _), AlexanderSpanierDeRhamCochain.D_dlog, AlexanderSpanierDeRhamCochain.top, AlexanderSpanierDeRhamCochain.radialCocycle, AlexanderSpanierDeRhamCochain.D_D, mul_sub, mul_smul_comm, mul_zero, zero_mul, zpow_one]
  module
end Top
end ArtinSoluble.L.BerkovichSpaces
