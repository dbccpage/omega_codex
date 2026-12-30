import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HondaModule.NewtonPolygon
noncomputable section
namespace ArtinSoluble.L.Loc.Std
open Filter Topology Function C.Rec C.Rec.Tower₄
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed exists_lim_pow q_ne IntegralType lg)
variable {p : ℕ} [hp : Fact p.Prime] {x y η : Pt p} {k : Q2 p} {s : Bool}

def frob (l : ℤ) (x : Pt p) : Pt p := ⟨_, norm_frobenius_lt_one x.lt l⟩

theorem quasiLog_frob (s) (m : ℤ) (x : Pt p) : ql s (frob (2 * m) x) = p ^ m * ql s x := by
  rw [quasiLog_eq_Lg, quasiLog_eq_Lg, ← Lg_frobenius_even]; simp only [frob, frobenius_frobenius, add_comm]

theorem norm_p_zpow (n : ℤ) : ‖(p : Q2 p) ^ n‖ = (p : ℝ) ^ (-n) := by rw [norm_zpow, LF.norm_p p, inv_zpow']

theorem exists_split (k : Q2 p) : ∃ a : Z2 p × ℤ, zq a.1 * (p : Q2 p) ^ a.2 = k := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖k‖ (p1 (p := p))
  obtain ⟨a, ha⟩ := exists_zq_eq_of_norm_le_one (k := k / (p : Q2 p) ^ (-n : ℤ)) (by
    rw [norm_div, norm_p_zpow, neg_neg, zpow_natCast]; exact div_le_one_of_le₀ hn.le (by positivity))
  exact ⟨(a, -n), by rw [ha]; exact div_mul_cancel₀ _ (zpow_ne_zero _ (LF.p_ne p _))⟩

@[irreducible] def qsmul (k : Q2 p) (x : Pt p) : Pt p := (exists_split k).choose.1 • frob (2 * (exists_split k).choose.2) x

instance : SMul (Q2 p) (Pt p) := ⟨qsmul⟩

theorem quasiLog_smul (s) (k : Q2 p) (x : Pt p) : ql s (k • x) = e2 s k * ql s x := by
  change ql s (qsmul k x) = _
  conv_rhs => rw [← (exists_split k).choose_spec]
  rw [qsmul, quasiLog_integral_smul, quasiLog_frob, map_mul, map_zpow₀, map_natCast, mul_assoc]

instance : Module (Q2 p) (Pt p) := by
  apply Module.ofMinimalAxioms <;> intros <;> refine eq_of_quasiLog_eq fun s => ?_ <;>
    simp only [quasiLog_smul, map_add, map_mul, map_one, mul_add, add_mul, mul_assoc, one_mul]

theorem cast_smul_compat (a : Z2 p) (x : Pt p) : zq a • x = a • x := eq_of_quasiLog_eq fun s => by rw [quasiLog_smul, quasiLog_integral_smul]

theorem zpow_smul (m : ℤ) (x : Pt p) : (p : Q2 p) ^ m • x = frob (2 * m) x :=
  eq_of_quasiLog_eq fun s => by rw [quasiLog_smul, quasiLog_frob, map_zpow₀, map_natCast]

theorem norm_c (x : Pt p) : ‖x.c‖ = ‖x‖ := rfl

theorem norm_smul_mono {l : Q2 p} (h : ‖k‖ ≤ ‖l‖) (x : Pt p) : ‖k • x‖ ≤ ‖l • x‖ := by
  obtain ⟨a, ha⟩ := exists_zq_eq_of_norm_le_one (k := k / l) (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
  have := (l • x).smul_le a
  rwa [← cast_smul_compat, ha, smul_smul, div_mul_cancel_of_imp fun e => norm_le_zero_iff.1 (by rwa [e, norm_zero] at h)] at this

theorem norm_qsmul (h : k ≠ 0) (x : Pt p) : ‖k • x‖ = ‖x‖ ^ (‖k‖⁻¹ ^ 2) := by
  obtain ⟨n, hn⟩ := Q2.exists_norm h
  have e : ‖k‖ = ‖(p : Q2 p) ^ (-n)‖ := by rw [norm_p_zpow, neg_neg, hn]
  rw [(norm_smul_mono e.le x).antisymm (norm_smul_mono e.ge x), zpow_smul, ← norm_c, frob, norm_frobeniusIterate, hn, zpow_mul', zpow_neg]; rfl

theorem continuous_qsmul (x : Pt p) : Continuous fun k : Q2 p => k • x := by
  refine continuous_of_continuousAt_zero (LinearMap.toSpanSingleton (Q2 p) _ x) (continuousAt_iff_punctured_nhds.2 ?_)
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact ((tendsto_rpow_atTop_of_base_lt_one ‖x‖ (by linarith [norm_nonneg x]) x.lt).comp ((tendsto_pow_atTop two_ne_zero).comp
    (tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := Q2 p))))).congr' (eventually_nhdsWithin_of_forall fun k hk => (norm_qsmul hk x).symm)

theorem isCompact_qsmul (h : η ≠ 0) {ρ : ℝ} (hρ : ρ < 1) : IsCompact {k : Q2 p | ‖k • η‖ ≤ ρ} := by
  have := LF.proper p (Q2 p)
  have t : Tendsto (fun r : ℝ => ‖η‖ ^ (r⁻¹ ^ 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.rpow (tendsto_inv_atTop_zero.pow 2) (.inl (norm_ne_zero_iff.2 h))
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((t.eventually_const_lt hρ).and (eventually_gt_atTop 0))
  refine (isCompact_closedBall (0 : Q2 p) B).of_isClosed_subset (isClosed_le (continuous_qsmul η).norm continuous_const)
    fun k hk => mem_closedBall_zero_iff.2 (le_of_not_ge fun e => ?_)
  exact (hB _ e).1.not_ge (norm_qsmul (norm_pos_iff.1 (hB _ e).2) η ▸ hk)

theorem exists_approx (h : η ≠ 0) (z : ql s η = 0) (x : Pt p) :
    ∃ k : Q2 p, ‖k • η‖ ≤ ‖x‖ ∧ ‖x - k • η‖ ^ p ^ rot s ≤ ‖ql s x‖ := by
  have h0 : (0 : Q2 p) ∈ {k : Q2 p | ‖k • η‖ ≤ ‖x‖} := by simp
  obtain ⟨k, hk, m⟩ := (isCompact_qsmul h (ρ := ‖x‖) x.lt).exists_isMinOn (f := fun k : Q2 p => ‖x - k • η‖) ⟨0, h0⟩
    (continuous_const.sub (continuous_qsmul η)).norm.continuousOn
  refine ⟨k, hk, le_of_not_gt fun e => ?_⟩
  obtain ⟨n, t, ht, lt⟩ := exists_closer s (x - k • η).lt η.lt
    (by rwa [← quasiLog_eq_Lg, map_sub, quasiLog_smul, z, mul_zero, sub_zero, frobeniusIterate_natCast, norm_pow])
    (by rw [← quasiLog_eq_Lg, z, norm_zero, frobeniusIterate_natCast, norm_pow]; exact pow_pos (norm_pos_iff.2 h) _)
  have : ‖x - (k + zq t * (p : Q2 p) ^ n) • η‖ < ‖x - k • η‖ := by
    rwa [add_smul, ← sub_sub, mul_smul, cast_smul_compat, zpow_smul, ← norm_c, ← IntegralType.Pt.norm_sub, IntegralType.Pt.c_teich _ _ ht]
  have b : ‖x - k • η‖ ≤ ‖x‖ := by simpa using m h0
  exact this.not_ge (m (show ‖_‖ ≤ _ by simpa only [sub_sub_cancel] using norm_sub_le_of_le_ultrametric₂ (le_refl ‖x‖) (this.le.trans b)))

variable (p) in
theorem exists_disc : ∃ D : Disc p Unit (Pt p), ∀ x i, co D x i = x.c := by
  choose f hf using fun x : Pt p => co_surj (std p Unit) fun _ => x.lt
  refine ⟨⟨fun x => (f x).1, fun x y h => IntegralType.Pt.ext (congrFun ((hf x).symm.trans (Subtype.ext h ▸ hf y)) ()), fun x => (f x).2,
    fun t h => ⟨⟨_, co_lt (std p Unit) ⟨t, h⟩ ()⟩, ?_⟩⟩, fun x i => congrFun (hf x) i⟩
  exact congrArg Subtype.val (co_inj (D := std p Unit) (a₂ := ⟨t, h⟩) (hf _))

variable (p) in
def disc : Disc p Unit (Pt p) := (exists_disc p).choose

@[simp] theorem co_disc (x : Pt p) (i) : co (disc p) x i = x.c := (exists_disc p).choose_spec x i

theorem rad_unit {X : Type} (D : Disc p Unit X) (x : X) : D.rad x = ‖co D x ()‖ := (rad_eq x).trans (pi_norm_const (co D x ()))

theorem rad_disc (x : Pt p) : (disc p).rad x = ‖x‖ := by rw [rad_unit, co_disc]; rfl

theorem hasSum_T {X : Type} (D : Disc p Unit X) (s) (x : X) :
    HasSum (fun i : ℤ => (p : ℂ_[p]) ^ (-i) * D.T x () (ppow p (rot s + 2 * i))) (HondaQuasiLog (frobeniusZPow p (rot s) (co D x ()))) :=
  (hasSum_hondaQuasiLog (norm_frobenius_lt_one (co_lt D x ()) _)).congr_fun fun i => by rw [T_eq, frobenius_frobenius, add_comm]

theorem hol_c : Hol2 (disc p) fun x => x.c := by simpa using Hol2.coord (D := disc p) ()
theorem hol_fst : Hol2 ((disc p).prod (disc p)) fun x => x.1.c := fun l => Disc.isMor_fst.comp_mem (hol_c l)
theorem hol_snd : Hol2 ((disc p).prod (disc p)) fun x => x.2.c := fun l => Disc.isMor_snd.comp_mem (hol_c l)

theorem add_mor : ((disc p).prod (disc p)).IsMor (disc p) (W2 p) fun x => x.1 + x.2 :=
  isMor_iff_forall_holomorphic_coordinate.2 fun _ => by simpa using (hol_fst (p := p)).law hol_snd 1

theorem smul_mor (k : Q2 p) : (disc p).IsMor (disc p) (W2 p) (k • ·) := isMor_iff_forall_holomorphic_coordinate.2 fun _ => by
  obtain ⟨a, rfl⟩ := exists_split k
  simpa only [co_disc, mul_smul, cast_smul_compat, zpow_smul, add_zero] using
    Hol2.law (u := frob (2 * a.2)) (v := fun _ => 0) (hol_c.frob _) (by simpa using Hol2.const (D := disc p) 0) a.1

theorem continuous_of_hol {f : Pt p → ℂ_[p]} (hf : f ∈ (disc p).hol) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => tendsto_of_co hf (tendsto_pi_nhds.2 fun _ => by
    simp only [co_disc]
    exact (Isometry.of_dist_eq fun x y : Pt p => by rw [dist_eq_norm, dist_eq_norm]; exact x.norm_sub y).continuous.tendsto x)

theorem isZeros (h : η ≠ 0) (z : ql s η = 0) : (disc p).IsZeros (fun _ => ql s) fun k : Q2 p => k • η where
  mem _ := Disc.mem_hol (lam_mem (U2 p) (LF.p_ne p _) (LF.norm_p_lt p _) _ (hol_c.frob _).hol fun x => norm_frobenius_lt_one x.lt _)
  zero _ k := by rw [quasiLog_smul, z, mul_zero]
  inj := smul_left_injective _ h
  cont i b := (continuous_of_hol (Disc.T_mem i b)).comp (continuous_qsmul η)
  proper ρ hρ := by simpa only [rad_disc] using isCompact_qsmul h hρ
  near ρ hρ U b t := by
    choose k h1 h2 using exists_approx h z
    obtain ⟨a, -, ha⟩ := (isCompact_qsmul h hρ).ultrafilter_le_nhds' (U.map k) (b.mono fun x hx => (h1 x).trans (rad_disc x ▸ hx))
    have : Tendsto (fun x => x - k x • η) U (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε =>
      (Metric.tendsto_nhds.1 (t ()) _ (pow_pos hε (p ^ rot s))).mono fun x hx => by
        rw [dist_zero_right] at hx ⊢; exact lt_of_pow_lt_pow_left₀ _ hε.le ((h2 x).trans_lt hx)
    have : Tendsto (fun x : Pt p => x) U (𝓝 (a • η)) := by simpa using this.add (((continuous_qsmul η).tendsto a).comp ha)
    exact ⟨a, fun i b => ((continuous_of_hol (Disc.T_mem i b)).tendsto _).comp this⟩

end ArtinSoluble.L.Loc.Std
