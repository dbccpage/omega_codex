import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.TranslateFamily

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Filter Topology
open Grand (Chain BlurredBall BallForms Test 𝔸f)
open Grand.𝔸 Patch
open Grand.Limit hiding Tame
open Matrix hiding vec

variable {n k M : ℕ} (K : Complexify n k) {φ : Vec k → ℝ}

theorem signOf_add (χ : Atom k →+ ℤ) (s t) : signOf χ (s + t) = signOf χ s * signOf χ t := by simp [signOf, add_mul, Real.cos_add]

theorem signOf_mod (χ : Atom k →+ ℤ) (m : Fin n → ℤ) : signOf χ (K.f fun i => ((m i : ZMod 2).val : ℤ)) = signOf χ (K.f m) := by
  conv_rhs => rw [show m = (fun i => ((m i : ZMod 2).val : ℤ)) + 2 • fun i => m i / 2 from funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, ZMod.val_intCast, two_smul]; omega]
  rw [map_add, signOf_add, map_nsmul, show signOf χ (2 • _) = 1 from .trans (by rw [signOf, map_nsmul]; congr 1; simp; ring)
    (Real.cos_int_mul_two_pi (χ (K.f fun i => m i / 2))), mul_one]

def signedTest (M : ℕ) (χ : Atom k →+ ℤ) (t : Fin n → ℤ) (κ : Matrix (Fin n) (Fin n) Zhat) (h : Bump φ) : Test (Fin n) ℝ :=
  ∑ r : Fin n → ZMod 2, signOf χ (K.f fun i => (r i).val) •
    Test.cell (K.schwartz h) (κ.map Zhat.subtype *ᵥ ratToFinite fun i => ((t i + M * (r i).val : ℤ) : ℚ)) (2 * M : ℕ)

theorem int_mem (κ : Matrix (Fin n) (Fin n) Zhat) (t : Fin n → ℤ) : κ.map Zhat.subtype *ᵥ ratToFinite (fun i => (t i : ℚ)) ∈ lattice (Fin n) 1 :=
  Chain.integral_mulVec_mem _ (mem_lattice_one.2 fun i => algebraMap_mem_Zhat.2 ⟨_, rfl⟩)

variable {K} in
theorem HasLabel.green {c : Chain n} {κ κ' x} (lab : HasLabel K c κ' x) (z : M ≠ 0) (cong : Cong (2 * M) κ' κ) {χ : Atom k →+ ℤ} {e} (odd : Odd (χ e))
    {t} (small : ‖atomVec (K.f t)‖ < M) (h : Bump φ) :
    Integrable (signedBall M χ (K.f t) φ x) ∧ c.G (signedTest K M χ t κ h) = c.z * ∫ τ, signedBall M χ (K.f t) φ x τ := by
  classical
  obtain ⟨b, hb, rfl, r⟩ := lab
  have M0 : ((2 * M : ℕ) : ℚ) ≠ 0 := by simpa
  have mem (s) (v : Fin n → ℤ) : b.fin s - κ.map Zhat.subtype *ᵥ ratToFinite (fun i => (v i : ℚ)) ∈ lattice (Fin n) (2 * M : ℕ) ↔
      ∃ m : Fin n → ℤ, ∀ i, s i = (v i + M * (2 * m i) : ℤ) := by
    obtain ⟨X, e⟩ := cong
    have : b.fin (fun i => v i) - κ.map Zhat.subtype *ᵥ ratToFinite (fun i => (v i : ℚ)) ∈ lattice (Fin n) (2 * M : ℕ) := by
      show Zhat.subtype.mapMatrix b.gf *ᵥ ratToFinite _ - Zhat.subtype.mapMatrix κ *ᵥ _ ∈ _
      rw [e, map_add, add_mulVec, add_sub_cancel_left, map_nsmul, smul_mulVec]
      exact mem_lattice.2 fun i => mem_multiples.2 ⟨_, mem_lattice_one.1 (int_mem X v) i, Nat.cast_smul_eq_nsmul ..⟩
    rw [← sub_add_sub_cancel _ (b.fin fun i => v i), add_mem_cancel_right this, ← map_sub, b.fin_mem_lattice]
    exact exists_congr fun m => funext_iff.trans (forall_congr' fun i => by simp only [Pi.sub_apply]; push_cast; constructor <;> intro <;> linarith)
  let ι (m : Fin n → ℤ) (i) : ℚ := ((t + M • m) i : ℤ)
  have inj : ι.Injective := fun m m' e => by simpa [funext_iff, z, ι] using e
  have val (s u) := show signedTest K M χ t κ h (vec u (b.fin s)) = ∑ r : Fin n → ZMod 2, signOf χ (K.f fun i => (r i).val) *
      if ∃ m : Fin n → ℤ, ∀ i, s i = (t i + M * (r i).val + M * (2 * m i) : ℤ) then K.schwartz h u else 0 by
    rw [signedTest, Test.sum_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [Test.smul_apply, Test.cell_apply _ _ M0, smul_eq_mul]; congr 1; exact if_congr (mem s _) rfl rfl
  have on (m u) : signedTest K M χ t κ h (vec u (b.fin (ι m))) = signOf χ (K.f m) * K.schwartz h u := by
    have (r : Fin n → ZMod 2) : (∃ a : Fin n → ℤ, ∀ i, ι m i = (t i + M * (r i).val + M * (2 * a i) : ℤ)) ↔ r = fun i => (m i : ZMod 2) := by
      refine Classical.skolem (p := fun i a => ι m i = (t i + M * (r i).val + M * (2 * a) : ℤ)).symm.trans (.trans (forall_congr' fun i => ?_) funext_iff.symm)
      rw [eq_comm (a := r i), ZMod.intCast_eq_iff]
      simp only [ι, Int.cast_inj, Pi.add_apply, Pi.smul_apply, add_assoc, add_right_inj, ← mul_add]; simp [z]
    simp only [val, this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, signOf_mod]
  have off {s} (no : s ∉ Set.range ι) (u) : signedTest K M χ t κ h (vec u (b.fin s)) = 0 := (val s u).trans <| Finset.sum_eq_zero fun r _ =>
    mul_eq_zero_of_right _ (ite_eq_right fun ⟨m, e⟩ => no ⟨fun i => (r i).val + 2 * m i, funext fun i => by simp [e, ι]; ring⟩)
  have mass (τ) : c.mass 1 τ (signedTest K M χ t κ h) = ∑' s, signOf χ s * atomTerm φ x (K.f t + M • s) (τ / c.z) := by
    rw [c.mass_apply, hb.measure_eq, ← ((b.flow _).hasSum_integral _).tsum_eq, ← inj.tsum_eq, ← K.f.toEquiv.tsum_eq]
    · refine tsum_congr fun m => ?_
      rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_nsmul, ← map_add, show (b.flow (τ / c.z)).fin = b.fin from rfl]
      simp only [on]; simp only [ι]
      generalize t + M • m = s
      simp only [BallForms.m, Rat.cast_intCast, Chain.SmoothedBallAction.quad_flow, r.quad, K.comm, atomTerm, alphaAt, integral_const_mul, mul_left_comm _ (signOf _ _)]
      congr 2
      refine .trans ?_ (((r.flow (τ / c.z)).integral_blur (F := fun v => φ (address x (K.f s) + v))
        (h.smooth.continuous.comp (by fun_prop))).trans (by simp only [Infinity.blur, rescale, Complex.coe_smul]))
      congr with v
      rw [K.schwartz_apply, address, ← K.comm, ← r.pos, ← map_add]; rfl
    exact fun s ne => by_contra fun no => ne (mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => off no _)))
  have at0 : signedTest K M χ t κ h 0 = if K.f t = 0 then φ 0 else 0 := by
    rw [show (0 : Fin n → Grand.𝔸) = vec 0 (b.fin 0) by rw [map_zero]; rfl]
    split_ifs with e
    · rw [show (0 : Fin n → ℚ) = ι 0 by simp [ι, K.f.map_eq_zero_iff.1 e]; rfl, on]; simp [K.schwartz_apply]
    refine off (fun ⟨m, eq⟩ => ?_) _
    have : K.f t = M • -K.f m := by rw [← map_neg, ← map_nsmul, smul_neg]; exact congrArg _ (eq_neg_of_add_eq_zero_left (funext fun i => Int.cast_eq_zero.1 (congrFun eq i)))
    rw [this, ← Unit.atomHom_apply, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at small
    exact small.not_ge (le_mul_of_one_le_right M.cast_nonneg (Unit.one_le_atom fun z => e (by rw [this, z, smul_zero])))
  have sum : ∑ r : Fin n → ZMod 2, signOf χ (K.f fun i => (r i).val) = 0 := by
    obtain ⟨e, rfl⟩ := K.f.surjective e
    refine self_eq_neg.1 ((Equiv.sum_comp (Equiv.addRight fun i => (e i : ZMod 2)) _).symm.trans ((Finset.sum_congr rfl fun r _ => ?_).trans (Finset.sum_neg_distrib ..)))
    refine .trans (by simp) ((signOf_mod K χ ((fun i => ((r i).val : ℤ)) + e)).trans ?_)
    rw [map_add, signOf_add, show signOf χ (K.f e) = -1 by rw [signOf, Real.cos_int_mul_pi, odd.neg_one_zpow], mul_neg_one]
  obtain ⟨i, e⟩ := Grand.Entry.hasTotal_mass c 1 (φ := signedTest K M χ t κ h) (by
    simp only [signedTest, Test.sum_apply]
    rw [integral_finsetSum _ fun _ _ => Test.integrable _]
    simp only [Test.smul_apply, integral_smul, Test.integral_cell _ _ M0, ← Finset.sum_smul, sum, zero_smul])
  have z := hb.z_pos
  have (τ : ℝ) : c.mass 1 τ (signedTest K M χ t κ h) - signedTest K M χ t κ h 0 * (Set.Iic 0).indicator 1 τ = signedBall M χ (K.f t) φ x (τ / c.z) := by
    rw [mass, at0, signedBall]
    by_cases l : τ ≤ 0 <;> simp [l, div_le_iff₀ z]
  simp only [this, hb.tailPart_eq_zero, LinearMap.zero_apply, sub_zero] at i e
  exact ⟨(integrable_comp_div_iff _ z.ne').1 i, by rw [← e, Measure.integral_comp_div, abs_of_pos z]; rfl⟩

theorem size_small {j R c} (s : Small j R c φ) (R0 : 0 ≤ R) : Grand.Schwartz.size j (K.schwartz s.bump) ≤
    (1 + ‖K.euc.symm.toContinuousLinearMap‖ * R) ^ j * (c * (1 + ‖K.euc.toContinuousLinearMap‖) ^ j) := Grand.Schwartz.size_le_iff.2 fun i l u => by
  let A := K.euc.toContinuousLinearMap
  have c0 := s.nonneg
  have le : ‖iteratedFDeriv ℝ i (K.schwartz s.bump) u‖ ≤ ‖iteratedFDeriv ℝ i φ (A u)‖ * ‖A‖ ^ i := by
    rw [show ⇑(K.schwartz s.bump) = φ ∘ A from rfl, A.iteratedFDeriv_comp_right s.bump.smooth _ (by simp)]
    simpa using (iteratedFDeriv ℝ i φ (A u)).norm_compContinuousLinearMap_le fun _ => A
  grw [le]
  obtain far | near := lt_or_ge R ‖A u‖
  · rw [s.deriv_eq_zero far]; simp; positivity
  gcongr (1 + ?_) ^ _ * (?_ * ?_)
  exacts [le_of_eq_of_le (by simp [A]) (K.euc.symm.toContinuousLinearMap.le_opNorm_of_le near), s.le i l _,
    (pow_le_pow_left₀ (norm_nonneg A) (le_add_of_nonneg_left zero_le_one) i).trans (pow_le_pow_right₀ (by simp) l)]

def Cell.key (M : ℕ) (κ : Cell K) : ℕ := (exists_key n M).choose κ.1

variable {K} in
theorem Cell.key_eq (z : M ≠ 0) {κ κ' : Cell K} : κ.key K M = κ'.key K M ↔ Cong M κ.1.1 κ'.1 := ((exists_key n M).choose_spec z _).2 _

variable {P : Type} [Divisors P] [NeZero k] {c : P → Chain n}

def labels (hc : HasUnits c) (cx : ∀ p (g : GL (Fin n) Grand.𝔸), Commute g.1 (K.rot.map Int.cast) → IsComplex K (g • c p)) : Labels k P where
  z p := (c p).z
  unit := hc.exists_z
  Cell := Cell K
  key := Cell.key K
  key_lt := ⟨n * n, fun M z _ => ((exists_key n M).choose_spec z _).1⟩
  key_dvd := fun ⟨d, e⟩ z h => (Cell.key_eq (left_ne_zero_of_mul (e ▸ z))).2 (((Cell.key_eq z).1 h).elim fun X h => ⟨d • X, by rw [h, e, mul_smul]⟩)
  At κ p := HasLabel K (c p) κ.1
  tame := fun ⟨_, hb, _, r⟩ => ⟨hb.z_pos, r.tame hb⟩
  unique {_ κ κ' _ _ _} a b z e := a.unique b z ((Cell.key_eq z).1 e.symm) κ.2 κ'.2
  rebase {M κ p x γ} lab z u := by
    have := lab.smul 1 (u.map (intOver K ℚ)).unit (h := 1) (κ.1.isUnit.mul (u.map (intOver K Zhat))) (by simp) ((map_over K _ _).trans (over_real K _))
      (by rw [map_mul, map_over, IsUnit.unit_spec, map_over, map_one, Units.val_one, one_mul])
    generalize hy : move 1 (complex (1 + M • γ)) x = y at this
    exact ⟨⟨κ.1 * (u.map (intOver K Zhat)).unit, κ.2.mul_left (((Commute.one_right _).smul_right _).map _)⟩, by simpa [rescale, -map_add] using this,
      (Cell.key_eq z).2 ⟨κ.1.1 * intOver K Zhat γ, by simp only [Units.val_mul, IsUnit.unit_spec, map_add, map_one, map_nsmul, mul_add, mul_one, mul_smul_comm]⟩⟩
  mirror := ⟨(Real.log 2)⁻¹ • -fun p => (c p).mirror.anomaly 2, Submodule.smul_mem _ _ (neg_mem (by simpa only [Chain.anomaly, Chain.mirror_G] using hc.unit _)),
    fun κ p x ⟨b, hb, _, r⟩ ne => by
      have pos : 0 < (c p).mirror.z := by have := hb.z_pos; rw [r.mirror_z hb ne]; positivity
      rw [← div_eq_mul_inv, ← r.mirror_z hb ne, Chain.z, max_eq_left (not_lt.1 fun l => by simp [Chain.z, max_eq_right l.le] at pos), div_eq_inv_mul]; rfl⟩
  green := by
    classical
    obtain ⟨j, A, bound⟩ := hc.bound
    obtain ⟨C, hC⟩ := pol fun R => Fintype.card (Fin n → ZMod 2) * |A| * (2 * R) ^ j * (1 + ‖K.euc.symm.toContinuousLinearMap‖ * R) ^ j *
      (1 + ‖K.euc.toContinuousLinearMap‖) ^ j
    refine ⟨C + j, fun M z i t χ ⟨e, odd⟩ small => ?_⟩
    obtain ⟨t, rfl⟩ := K.f.surjective t
    refine ⟨fun φ p => if h : Bump φ then (c p).G (signedTest K M χ t (Function.invFun (Cell.key K (2 * M)) i).1 h) else 0, fun φ ψ a b => funext fun p => ?_,
      fun φ b R R2 MR s p => ?_, fun φ h => ?_⟩
    · simp only [Pi.sub_apply, dif_pos a, dif_pos b, dif_pos (show Bump (φ - ψ) from a.sub b), ← map_sub, signedTest, ← Finset.sum_sub_distrib, ← smul_sub]
      congr! 3; ext x
      simp only [Test.sub_apply, Test.cell_apply _ _ (show ((2 * M : ℕ) : ℚ) ≠ 0 by simpa)]; split_ifs; exacts [rfl, by simp]
    · have b0 := s.nonneg; have := Divisors.majorant_pos p
      simp only [dif_pos s.bump, signedTest, map_sum, map_smul]
      refine (norm_sum_le_of_le (n := fun _ => 1 * (|A| * ((2 * R) ^ j * ((1 + ‖K.euc.symm.toContinuousLinearMap‖ * R) ^ j *
        (b * (1 + ‖K.euc.toContinuousLinearMap‖) ^ j))) * majorant p)) _ fun r _ => norm_mul_le_of_le (abs_signOf ..) ((bound ..).trans ?_)).trans ?_
      · refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self A) (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ j) ((Test.seminorm_cell_le ..).trans
          (size_small K (s.mono (by simp) le_rfl le_rfl) (by linarith))) (Test.seminorm_nonneg ..) (by positivity)) (Test.gauge_nonneg ..) (abs_nonneg A)) this.le
        have z : 2 * M ≠ 0 := by simpa
        exact (Nat.cast_le.2 (Nat.le_of_dvd z.bot_lt (Test.level_cell_dvd _ (mem_lattice.2 fun i => (mem_multiples_inv z).2
          (mul_mem (natCast_mem ..) (mem_lattice_one.1 (int_mem _ _) i))) dvd_rfl))).trans (by simpa)
      grw [← pow_le_pow_right₀ (by linarith : 1 ≤ R) (C.le_add_right j), ← hC R R2, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; linarith
    simp only [dif_pos h]
    exact ⟨hc.unit _, fun κ p x lab e => lab.green z ((Cell.key_eq (by simpa)).1 (e.trans (Function.invFun_eq ⟨κ, e⟩).symm)) odd small h⟩
  tent ε ε0 := by
    obtain ⟨_, C₁, units, down, -⟩ := exists_views K hc
    obtain ⟨η, η0, det⟩ := exists_det k
    obtain ⟨δ, δ0, C₂, tent⟩ := exists_divisor_cutoff_on_base K units (fun q => cx _ _ (Frame.commute ..)) (lt_min ε0 η0)
    obtain ⟨C₃, net⟩ := exists_net ℝ
    obtain ⟨C, hC⟩ := pol fun R => (2 + (R * R * R) ^ (n * n)) ^ C₃ * ((R * R) ^ C₂ * R ^ C₁)
    refine ⟨δ, δ0, C, fun R R2 F M j le z MR => ?_⟩
    have z₁ := mul_ne_zero z F.ne; have z₂ := mul_ne_zero z₁ F.ne; have dR := le.d
    obtain ⟨D, ⟨sD, H, sH, dom⟩, D0, low, far⟩ := tent (R * R) (by nlinarith) _ z₁ (by push_cast; gcongr)
    have two : 2 ≤ 2 + (R * R * R) ^ (n * n) := le_add_of_nonneg_right (by positivity)
    obtain ⟨s, card, near⟩ := net _ two (fun κ : {κ : Cell K // κ.key K M = j} => (κ.1.key K (M * F.d * F.d) : ℝ)) fun κ => by
      rw [Real.norm_natCast]
      exact le_add_of_nonneg_of_le two_pos.le ((Nat.cast_le.2 ((exists_key n _).choose_spec z₂ _).1.le).trans (by push_cast; gcongr))
    let v (κ : {κ : Cell K // κ.key K M = j}) : View K := ⟨F, κ, R, R2, le⟩
    have size {u} (h : SizeLE u ((R * R) ^ C₂)) := (SizeLE.sum (s := s) fun κ _ => (down u (v κ)).2 _ h).mono (M' := R ^ C)
      (by simp only [v, Finset.sum_const, nsmul_eq_mul]; grw [card]; exact hC R R2)
    refine ⟨_, ⟨size sD, _, size sH, .sum fun κ _ => ⟨(down _ (v κ)).1 dom.1, (down _ (v κ)).1 dom.2⟩⟩, fun p => Finset.sum_nonneg fun _ _ => D0 _,
      fun κ p x lab e cl => ?_, fun p pos => ?_⟩
    · obtain ⟨ν, m, l⟩ := near ⟨κ, e⟩
      obtain ⟨μ, cong, lab⟩ := F.forward ν.1 lab ((Cell.key_eq z₂).1 (nat_eq_of_near two l))
      refine le_of_eq_of_le (by simp) ((low (v ν, p) _ _ lab cong ?_).trans (Finset.single_le_sum (f := fun κ => D (v κ, p)) (fun _ _ => D0 _) m))
      rwa [Close, phase_invariant_invar _ _ (by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp)]
    obtain ⟨ν, -, pos⟩ := Finset.exists_lt_of_sum_lt (Finset.sum_const_zero.trans_lt pos)
    obtain ⟨μ, y, lab, cong, cl⟩ := far _ pos
    obtain ⟨μ, x, cong, lab, e⟩ := F.backward ν.1 lab cong
    rw [Close, ← e, le_min_iff] at cl
    exact ⟨⟨lab.isUnit.unit, lab.commute (by simpa using cx p 1 (.one_left _)) fun z => absurd (det _ cl.2) (by
      simp only [detAt, Frame.map, move, Equiv.apply_symm_apply, det_mul] at z ⊢; norm_num [z])⟩, x, lab, ((Cell.key_eq z).2 cong).trans ν.2, cl.1⟩
  convex {M S f w} z conv weight := by
    have : NeZero M := ⟨z⟩
    obtain ⟨_, C₁, units, down, A, shift⟩ := exists_views K hc
    obtain ⟨H, cH, eH⟩ := units.leafConvex single_mem K conv
    obtain ⟨B, sH⟩ := cH.exists_size
    obtain ⟨C, hC⟩ := pol fun R => B * R ^ C₁ + ‖w‖ * (A * R ^ C₁)
    refine ⟨C, fun R R2 F j le => ?_⟩
    let v : View K := ⟨F, Function.invFun (Cell.key K (M * F.d)) j, R, R2, le⟩
    refine ⟨_, ((down H v).1 cH).sub_unit (Submodule.smul_mem _ w (hc.unit ((v.F.adelic K v.κ)⁻¹ • Chain.origin n))),
      (((down H v).2 _ sH).sub ((shift v).mul_left w)).mono (hC R R2), fun κ p x lab e inside => ?_⟩
    obtain ⟨ν, cong, b, hb, rfl, r⟩ := F.forward v.κ lab ((Cell.key_eq (mul_ne_zero z F.ne)).1 (e.trans (Function.invFun_eq ⟨κ, e⟩).symm))
    have one (a : ℝ) : ‖(Real.exp a * Real.exp (-a) : ℂ)‖ = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    have z0 := lab.choose_spec.1.z_pos
    have := eH (v, p) _ (inside _ _ (one _) (r.tame hb)) ⟨b, hb, r, hasCells_iff.2 cong⟩
    rw [weight _ _ (one _) _ fun z => (r.tame hb).p_ne (by simp [rescale, z]), Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp] at this
    simp only [this, Chain.smul_z, Pi.smul_apply, smul_eq_mul]; field_simp; simp only [v]; ring

end FormsAsCovers.Infinity.Polar
