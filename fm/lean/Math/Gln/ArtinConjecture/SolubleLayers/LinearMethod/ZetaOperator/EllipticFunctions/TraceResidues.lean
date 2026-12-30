import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.TraceLagrangeFormula
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.TraceSymbols
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.GroupLaw
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ClassicalVectors
noncomputable section
open Filter Topology PowerSeries
namespace ArtinSoluble.L.Op.EllipticFunctions.Tr
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] {B : ℝ} {L : M p Unit →L[ℂ_[p]] ℂ_[p]}

namespace Level
variable {Y : Type} {D : Disc p Unit Y} {u : Y → ℂ_[p]} {a : Pole p Unit} (h : Level D u a) {c : ℂ_[p]}

def up : cv p →ₐ[ℂ_[p]] Y → ℂ_[p] := Pi.algHom _ _ fun x => at' (h.lt x)
theorem up_apply (F : cv p) (x : Y) : h.up F x = ev F.1 (u x) := rfl
theorem up_lin (c : ℂ_[p]) : h.up (lin c) = u - fun _ => c := funext fun x => at_lin (h.lt x) c

theorem up_mem (F : cv p) : h.up F ∈ D.hol := by
  obtain ⟨G, hG, e⟩ := Div.exists_sum (fun n => Div.smul_hol (coeff n F.1) (pow_mem (Disc.mem_hol h.mem) n)) fun ρ hρ => by
    obtain ⟨r, h1, k⟩ := Disc.exists_bound_lt h.mem (h.lt D.nonempty.some) hρ
    refine ⟨_, Nat.cofinite_eq_atTop ▸ F.2 _ (le_max_right r 0) (max_lt h1 one_pos), fun n x hx => norm_mul_le_of_le le_rfl ?_⟩
    simpa using pow_le_pow_left₀ (norm_nonneg _) ((k x hx).trans (le_max_left r 0)) n
  rwa [show h.up F = G from funext fun x => (e x).tsum_eq]

def form (L : M p Unit →L[ℂ_[p]] ℂ_[p]) {α : M p Unit} (d : Div.Dec D α) : cv p →ₗ[ℂ_[p]] ℂ_[p] where
  toFun F := L (D.mul (h.up F) α)
  map_add' F G := by rw [map_add, d.add_mul (h.up_mem F) (h.up_mem G), map_add]
  map_smul' c F := by rw [map_smul, d.smul_mul c (h.up_mem F), map_smul]; rfl

theorem form_apply {α : M p Unit} (d : Div.Dec D α) (F) : h.form L d F = L (D.mul (h.up F) α) := rfl
theorem form_mul {α : M p Unit} (d : Div.Dec D α) (F G) : h.form L d (F * G) = L (D.mul (h.up F) (D.mul (h.up G) α)) := by
  rw [form_apply, map_mul, d.mul_mul (h.up_mem F) (h.up_mem G)]

theorem cauchy {ω : cv p} (e : ∀ k, L (sy D (u ^ (k + 1))) = coeff k ω.1) (hc : ‖c‖ < 1) (r : ℕ) (F : cv p) :
    J (dd p) (at' hc) r (F * ω) = r.factorial * L (D.mul (h.up F) (sy D (h.up (lin c) ^ (r + 1)))) := by
  have hP := h.sub hc
  have eP := h.up_lin c
  rw [← eP] at hP
  generalize eq : h.up (lin c) = P at *
  have m (r k : ℕ) := mul_mem (pow_mem hP r) (pow_mem h.sys k)
  let w (r : ℕ) : cv p := ⟨.mk fun k => L (sy D (P ^ r * u ^ (k + 1))), SeriesBoundedBy.conv (C := ‖L‖) fun k => by
    rw [coeff_mk]; exact L.unit_le_opNorm _ (norm_symbol_le_one (m _ _))⟩
  rw [show ω = w 0 from Subtype.ext (ext fun k => by simp [w, e])]
  refine J_res (at_self hc) (derivation_linear_eq_one c) (div hc) (R := fun r => h.form L (dec_symbol (pow_mem hP r))) (by simp [form_apply, symbol_one₂])
    (fun r F => ?_) (fun r => Subtype.ext ?_) r F
  · rw [mul_comm, form_mul, eq, pow_succ', mul_symbol_mul (pow_mem hP r) hP, form_apply]
  refine (eq_of_rec (a := fun k => L (sy D (P ^ (r + 1) * u ^ k))) (c := c) fun k => ?_).trans (by simp [form_apply, w, lin])
  have := (dec_symbol (m (r + 1) (k + 1))).add_mul (sys_hol hP) (Disc.ReciprocityFractions.cmem c)
  rw [add_eq_of_eq_sub eP, Disc.mul_const] at this
  rw [coeff_mk, ← mul_symbol_mul (m r _) hP, ← mul_symbol_mul (m (r + 1) k) h.sys, mul_left_comm u, ← mul_assoc P, ← pow_succ', ← pow_succ', this]
  simp

theorem residue {V : Type} [TopologicalSpace V] {v : V → Y} {Ψ : V → ℂ_[p]} {κ : ℂ_[p]} {Z W H : cv p} (κ0 : κ ≠ 0) (eW : W * dd p Z = 1)
    (e : ∀ k, L (sy D (u ^ (k + 1))) = coeff k (H * dd p Z).1) (hc : ‖c‖ < 1) (Z0 : at' hc Z = 0)
    (eΨ : Ψ = Set.indicator {a | u (v a) = c} 1) (r : ℕ) {f} (ef : f = fun _ => (κ • h.up Z) ^ (r + 1)) (o : D.IsRationalFractionData f v Ψ 1) (g : cv p) :
    κ ^ (r + 1) * r.factorial * L (D.mul (h.up g) (D.rationalFractionSymbol f v Ψ 1)) = J (sd (dd p) W) (at' hc) r (g * H) := by
  obtain ⟨U, rfl⟩ : ∃ U, Z = lin c * U := by
    obtain ⟨a, U, rfl⟩ := div hc Z
    obtain rfl : a = 0 := by simpa [at_self] using Z0
    exact ⟨U, by rw [zero_smul, zero_add]⟩
  have U0 : ev U.1 c ≠ 0 := fun k : at' hc U = 0 => by simpa [at_self, k] using congrArg (at' hc) eW
  rw [map_mul, mul_comm, ← smul_mul_assoc, mul_pow, smul_pow] at ef
  have d := Div.dec (Disc.RF.fin o)
  obtain ⟨f1, f0⟩ := factor (ef ▸ o) (pow_mem (h.up_lin c ▸ h.sub hc) _) (Div.smul_hol _ (pow_mem (h.up_mem U) _))
    (by simpa [up_lin, sub_eq_zero] using eΨ) (by simp +contextual [up_lin, sub_eq_zero, κ0, h.up_apply U, U0])
  rw [← ef] at f1 f0
  refine change (at_self hc) (derivation_linear_eq_one c) eW (S := (κ ^ (r + 1) * r.factorial) • h.form L d) (fun F => ?_) (fun F => ?_) g
  · rw [LinearMap.smul_apply, form_mul, map_pow, f0]; simp
  · rw [LinearMap.smul_apply, mul_comm, mul_smul, ← map_smul, ← mul_smul_comm, form_mul, map_smul, map_pow, f1, h.cauchy e]; rfl

end Level

variable (𝔈 : Curve p) (s : Bool)

theorem norm_p (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

theorem lev_mem : lev 𝔈 s ∈ 𝔈.D.holIn (W2 p) := (Cv.isHonda 𝔈 s).mem

def un (n : ℕ) (x : Unit → 𝔈.X) : ℂ_[p] := lev 𝔈 s (((p : Q2 p) ^ n)⁻¹ • x ())

variable (p) in
def dg (n : ℕ) : Pole p Unit := scalePole (2 * -n) (scalePole (rot s) Symb.onePole)

theorem level (n : ℕ) : Level (𝔈.disc Unit) (un 𝔈 s n) (dg p s n) where
  mem := Disc.holIn_mono IsRingOfIntegersOfClosed.le (((𝔈.smul_mor ((p : Q2 p) ^ n)⁻¹).comp (ClassicalVectors.isMor_eval 𝔈 ())).comp_mem (lev_mem 𝔈 s) :)
  near x := by
    have := (lev_spec 𝔈 s ((p : Q2 p) ^ (-n : ℤ) • x ())).1
    rw [LocalModelAction.T_zpow] at this
    simpa [norm_p, un, dg, scalePole, Symb.onePole, Curve.disc, Disc.power] using this

def IsRes (L : M p Unit →L[ℂ_[p]] ℂ_[p]) (n : ℕ) (h : ℂ_[p]⟦X⟧) : Prop :=
  ∀ k, L (sy (𝔈.disc Unit) (un 𝔈 s n ^ (k + 1))) = 𝔈.per s s * coeff k (h * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0))

theorem exists_res (hL : HasNormAtMost L B) (n : ℕ) : ∃ h, SeriesBoundedBy h (B / ‖𝔈.per s s‖) ∧ IsRes 𝔈 s L n h := by
  have : SeriesBoundedBy (.mk fun k => L (sy (𝔈.disc Unit) (un 𝔈 s n ^ (k + 1)))) B := fun k => by
    rw [coeff_mk]; exact (hL.2 _).trans (mul_le_of_le_one_right hL.1 (norm_symbol_le_one (pow_mem (level 𝔈 s n).sys _)))
  replace := (this.mul inv_le).smul (𝔈.per s s)⁻¹
  rw [mul_one, norm_inv, inv_mul_eq_div] at this
  exact ⟨_, this, fun k => by rw [smul_mul_assoc, mul_assoc, inv_dLg]; simp [𝔈.per_ne_zero]⟩

theorem exists_of_le {h : ℂ_[p]⟦X⟧} (hh : SeriesBoundedBy h B) (n : ℕ) : ∃ L, HasNormAtMost L (‖𝔈.per s s‖ * (B * 1)) ∧ IsRes 𝔈 s L n h :=
  (level 𝔈 s n).exists_form fun k => norm_mul_le_of_le le_rfl (hh.mul dLg_le k)

theorem isCc_ball (n : ℕ) (a : Q2 p) : IsCc (ball (A := ℂ_[p]) n a) := by
  have := FiniteDimensional.proper ℚ_[p] (Q2 p)
  have : IsUltrametricDist (Q2 p) := .of_normedAlgebra ℚ_[p]
  have k := IsUltrametricDist.isClopen_closedBall a (r := (p : ℝ)⁻¹ ^ n) (by simp [hp.out.ne_zero])
  rw [show ball (A := ℂ_[p]) n a = Set.indicator (Metric.closedBall a ((p : ℝ)⁻¹ ^ n)) 1 from funext fun x => by
    classical simp only [ball, Set.indicator_apply, mem_closedBall_iff_norm, Pi.one_apply]]
  exact ⟨(LocallyConstant.charFn ℂ_[p] k).2, .intro (isCompact_closedBall _ _) fun x hx => Set.indicator_of_notMem hx _⟩

variable {Ψ : Q2 p → ℂ_[p]} {g : (Unit → 𝔈.X) → ℂ_[p]}

theorem ok (h : IsCc Ψ) (hg : g ∈ (𝔈.disc Unit).hol) : 𝔈.Ok s (fun a => Ψ (a ())) g :=
  Curve.ok_of_mem_hol ⟨h.1.comp_continuous (continuous_apply ()), h.2.comp_homeomorph (.funUnique Unit _)⟩ hg

def cl (Ψ : Q2 p → ℂ_[p]) (r : ℕ) (g : (Unit → 𝔈.X) → ℂ_[p]) : M p Unit :=
  (𝔈.disc Unit).dfrac (fun i x => 𝔈.coord s s (x i)) (𝔈.pt s) (fun a => Ψ (a ())) g (.X () ^ r)

def idx (a : Pole p Unit) (n : ℕ) : ℕ := ⌊(a.e () : ℚ) * p ^ (2 * n) / p ^ rot s⌋₊

theorem idx_spec (a : Pole p Unit) (N : ℕ) : ∀ᶠ n in atTop, p ^ N ∣ idx s a n ∧ a.e () = idx s a n • (dg p s n).e () := by
  obtain ⟨l, m, e⟩ := (a.e ()).2
  have p0 : (p : ℚ) ≠ 0 := by simp [hp.out.ne_zero]
  filter_upwards [eventually_ge_atTop (l + N + rot s)] with n hn
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show l + N + rot s ≤ 2 * n by omega)
  have : (a.e () : ℚ) * p ^ (2 * n) / p ^ rot s = (p ^ N * (m * p ^ d) : ℕ) := by push_cast; rw [hd, ← e]; field_simp; ring
  rw [idx, this, Nat.floor_natCast, nsmul_eq_mul]
  refine ⟨dvd_mul_right _ _, Subtype.ext ?_⟩
  show (a.e () : ℚ) = ((p ^ N * (m * p ^ d) : ℕ) : ℚ) * ((p : ℚ) ^ (2 * -n : ℤ) * ((p : ℚ) ^ (rot s : ℤ) * 1))
  rw [← this, show (2 * -n : ℤ) = -(2 * n : ℕ) by simp, zpow_neg, zpow_natCast, zpow_natCast]
  field_simp

theorem tendsto_idx (a : Pole p Unit) : Tendsto (idx s a) atTop atTop := tendsto_atTop.2 fun N => (idx_spec s a N).mono fun n h =>
  (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero fun e => (a.pos ()).ne' (by rw [h.2, e, zero_smul])) h.1)

theorem tendsto_symbol_single (a : Pole p Unit) : Tendsto (fun n => sy (𝔈.disc Unit) (un 𝔈 s n ^ idx s a n)) atTop (𝓝 (.single a)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (Div.p_lt (p := p))
  filter_upwards [idx_spec s a N] with n h
  rw [dist_eq_norm]
  exact (((level 𝔈 s n).pow h.1 h.2).trans (pow_le_pow_of_le_one (norm_nonneg _) Div.p_lt.le N.le_succ)).trans_lt hN

theorem tor_lt (a : Q2 p) : ‖tor 𝔈 s a‖ < 1 := (range_lev 𝔈 s).le ⟨_, rfl⟩

variable {𝔈 s} {n : ℕ} {h : ℂ_[p]⟦X⟧}

theorem IsRes.apply_symbol_pow_eq_coeff (R : IsRes 𝔈 s L n h) (k : ℕ) :
    L (sy (𝔈.disc Unit) (un 𝔈 s n ^ k)) = 𝔈.per s s * coeff k (X * h * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0)) := by
  cases k with
  | zero => simp [symbol_one₂]
  | succ k => rw [R, mul_assoc, coeff_succ_X_mul]

theorem IsRes.jet_mul (R : IsRes 𝔈 s L n h) (hh : Conv h) (g : cv p) (r : ℕ) (a : Q2 p) :
    jet 𝔈 s (g.1 * h) r a = (p : ℂ_[p]) ^ (n * (r + 1)) * L (cl 𝔈 s (ball n (p ^ n * a)) r ((level 𝔈 s n).up g)) := by
  have o := Disc.RF.isRationalFractionData_pow (ok 𝔈 s (isCc_ball n ((p : Q2 p) ^ n * a)) (one_mem _)) (.single () r)
  have z (x) : ev (auxRingElement 𝔈 s).1 (lev 𝔈 s x) = 𝔈.coord s s x := by rw [auxRingElement, ev_smul, (lev_spec 𝔈 s x).2]; rfl
  have p0 : (p : Q2 p) ^ n ≠ 0 := by simp [hp.out.ne_zero]
  have := (level 𝔈 s n).residue (L := L) (H := ⟨h, hh⟩) (pow_ne_zero n Div.p_ne) (ww_mul_dd_zz_eq_one (𝔈.per_ne_zero s s))
    (fun k => by simpa [auxRingElement] using R k) (tor_lt 𝔈 s a) ((z _).trans (by simp [𝔈.coord_smul_ξ])) ?_ r ?_ o g
  · rw [J_der, Disc.RF.mul' o (Level.up_mem _ _), mul_one] at this
    refine this.symm.trans ?_
    rw [cl, MvPolynomial.X_pow_eq_monomial, Disc.dfrac_monomial, map_smul, smul_eq_mul, ← mul_assoc, pow_mul]
    congr 2; simp
  · ext k
    classical
    rw [Set.indicator_apply]
    refine if_congr ?_ rfl rfl
    simp only [Set.mem_setOf_eq, un, tor, lev_eq_iff, Curve.pt, smul_smul, ← add_smul]
    simp only [(𝔈.zeros s).inj.eq_iff, ← sub_eq_iff_eq_add', exists_eq_right']
    rw [← mul_le_iff_le_one_right (norm_pos_iff.2 p0), ← norm_mul, mul_sub, mul_inv_cancel_left₀ p0, norm_pow, norm_p]
  · ext ⟨⟩ x
    simp [Level.up_apply, un, z, Curve.coord, 𝔈.q_smul, mul_left_comm _ (𝔈.per s s), hp.out.ne_zero]

theorem IsRes.jet (R : IsRes 𝔈 s L n h) (hh : Conv h) (r : ℕ) (a : Q2 p) :
    jet 𝔈 s h r a = (p : ℂ_[p]) ^ (n * (r + 1)) * L (univariateClassicalVector 𝔈 s (ball n (p ^ n * a)) r 0) := by
  simpa [cl, univariateClassicalVector, Curve.cls, Pi.one_def] using R.jet_mul hh 1 r a

theorem total (a : Q2 p) (n₀ r₀ : ℕ) (H : ∀ n ≥ n₀, ∀ r ≥ r₀, L (univariateClassicalVector 𝔈 s (ball n a) r 0) = 0) : ∀ α, L α = 0 := by
  refine Symb.clm_ext L 0 fun b => tendsto_nhds_unique ((L.continuous.tendsto _).comp (tendsto_symbol_single 𝔈 s b)) ?_
  have l : Tendsto (fun k => coeff k (X * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (by simpa only [coeff_succ_X_mul] using dLg_null)
  replace l := (((l.comp (tendsto_idx s b)).norm).const_mul (‖L‖ / ‖𝔈.per s s‖)).const_mul ‖𝔈.per s s‖
  rw [norm_zero, mul_zero, mul_zero] at l
  refine squeeze_zero_norm' ((eventually_ge_atTop n₀).mono fun n hn => ?_) l
  obtain ⟨h, hh, R⟩ := exists_res 𝔈 s ⟨norm_nonneg L, L.le_opNorm⟩ n
  obtain ⟨c, rfl⟩ := const_of_jets (𝔈.per_ne_zero s s) (tor_lt 𝔈 s (((p : Q2 p) ^ n)⁻¹ * a)) r₀ hh fun r hr =>
    (R.jet hh.conv r _).trans (by simp [hp.out.ne_zero, H n hn r hr])
  rw [Function.comp_apply, R.apply_symbol_pow_eq_coeff, mul_comm X, mul_assoc, coeff_C_mul]
  exact norm_mul_le_of_le le_rfl (norm_mul_le_of_le (by simpa using hh 0) le_rfl)

end ArtinSoluble.L.Op.EllipticFunctions.Tr
