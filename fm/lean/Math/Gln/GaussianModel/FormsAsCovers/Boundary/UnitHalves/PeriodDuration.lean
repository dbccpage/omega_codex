import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Basic
import Gln.GaussianModel.AllRanks.Chain.Structure

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Grand.Entry Grand.Limit Grand.𝔸 Set Filter Topology
open Grand.Chain (shrink shrink_apply)
open Matrix hiding vec
variable {n D M k : ℕ} {P : Type} {c : Chain n} {w t τ δ : ℝ} {φ : Test (Fin n) ℝ}

theorem real_qsmul (q : ℚ) (x : Fin n → 𝔸) : real (q • x) = (q : ℝ) • real x := by rw [map_rat_smul, Rat.cast_smul_eq_qsmul]

theorem finite_qsmul (q : ℚ) (x : Fin n → 𝔸) : finite (q • x) = q • finite x := map_rat_smul ..

theorem fits_shrink [NeZero D] [NeZero M] [NeZero k] (h : (Window.of D M).Fits φ) (d : M ∣ k) : (Window.of (D * k) 1).Fits (shrink k φ) := by
  have z := NeZero.ne (k : ℚ)
  refine ⟨fun {x} m => ?_, fun {x y} r m => ?_⟩
  · have := h.support (shrink_apply z φ x ▸ m)
    rw [finite_qsmul, smul_mem_lattice_iff z] at this
    simpa
  · rw [shrink_apply z, shrink_apply z]
    refine h.periodic (by simp only [real_qsmul, r]) (lattice_le_of_dvd d ?_)
    simpa only [finite_qsmul, smul_sub, Nat.cast_one, mul_one] using smul_mem_lattice k m

theorem sum_eq {N : Window} {A : Atoms c N} (h : ∀ a ≠ 0, φ (N.point (A.addr a)) ≠ 0 → t ≤ A.time a) : sum A t φ = φ 0 * t := by
  rw [sum, add_eq_left]
  refine (tsum_congr fun a => ?_).trans tsum_zero
  unfold Atoms.age; grind

theorem near_of_bump {f} {u x : Fin n → 𝔸} (b : IsBump δ f) (h : bump f 1 u x ≠ 0) : finite (x - u) ∈ lattice (Fin n) 1 ∧ ‖real (x - u)‖ ≤ δ :=
  ⟨by simpa using (b.lives 1 u).mem h, by simpa using (b.lives 1 u).near h⟩

theorem sum_bump [NeZero D] {f} (b : IsBump δ f) (l : δ ≤ w) (h : t ≤ stopTime c w) : sum (atomsOf c D) t (bump f 1 0) = t := by
  rw [sum_eq fun a z m => ?_, bump_self, b.zero, one_mul]
  obtain ⟨f, r⟩ := near_of_bump b m
  rw [sub_zero] at f r
  exact ((le_stopTime (b.pos.trans_le l) D).1 h).2.2 a z
    ⟨(Window.inCell_lift _).unique (Window.inCell_zero.2 (by simpa [Window.point] using f)), by simpa [Window.point] using r.trans l⟩

theorem before_of_sharp [NeZero D] (hw : 0 < w) (g : IsLargeOrder c) (s : c.z = 0) (l : t < stopTime c w) (f : (Window.of D 1).Fits φ) :
    c.before 1 t φ = sum (atomsOf c D) t φ := by
  obtain ⟨C, -, H⟩ := exists_before_sub hw f
  simpa [s, sub_eq_zero] using H g (l.trans_eq (stop_atomsOf c D).symm)

theorem period (D : ℕ) [NeZero D] (hw : 0 < w) (g : IsLargeOrder c) (s : c.z = 0) (l : t < stopTime c w) :
    (∀ x, (D : ℚ) • x ∈ c.group 1 (t - c.zp D) → x ∈ c.group 1 t) ∧ ∀ a, ((atomsOf c D).addr a).1 = 0 → (atomsOf c D).age t a ≤ c.zp D := by
  have z := NeZero.ne (D : ℚ)
  have m := mem_times hw l
  have a := c.atomic_radius m
  have le := (c.beginsSharp s).scale_le a (NeZero.ne D)
  have b := a.mono le
  replace le := ((c.timed 1).mono.monotoneOn b a le).trans_eq (c.time_radius m)
  have B := isBump_round (E := Euc (Fin n)) hw
  have e := c.upto_shrink z (c.radius 1 t) (bump (round _ w) 1 0)
  have f := fits_shrink (fits_bump (.of 1 1) (round (Euc (Fin n)) w)) (one_dvd D)
  simp only [one_mul] at f
  rw [← c.before_eq_upto 1 m, ← b.radius_time 1, ← c.before_eq_upto 1 (b.time_mem 1), before_of_sharp hw g s l f,
    before_of_sharp (D := 1) hw g s (le.trans_lt l) (fits_bump ..), sum_bump B le_rfl (le.trans l.le), sum, shrink_apply z, smul_zero, bump_self,
    B.zero, c.anomaly_nat (NeZero.ne D), s] at e
  have pos (a : atomsOf c D) : 0 ≤ shrink D (bump (round _ w) 1 0) (Window.point _ ((atomsOf c D).addr a)) * (atomsOf c D).age t a := by
    rw [shrink_apply z]; exact mul_nonneg (B.bump_nonneg ..) (Atoms.age_nonneg ..)
  refine ⟨fun x h => ?_, fun x h => ?_⟩
  · rw [c.group_of_mem m, ← (c.carries_scale z).mem_stab_iff, Chain.scalarGL_mulVec, ← b.group_time 1]
    exact c.group_mono 1 (by linarith [tsum_nonneg (L := .unconditional _) pos]) h
  · have := (summable_age hw g (l.le.trans (stop_atomsOf c D).ge) _).le_tsum x fun a _ => pos a
    rw [shrink_apply z, bump_of_mem (by
      simpa [finite_qsmul, Window.point, z] using smul_mem_lattice D (Window.inCell_lift ((atomsOf c D).addr x).2).mem), real_qsmul] at this
    conv_lhs at this => simp [Window.point, h, B.zero]
    linarith

theorem stopTime_le_time [NeZero D] (hw : 0 < w) (g : IsLargeOrder c) {a : atomsOf c D} (z : a ≠ 0) (h : ‖((atomsOf c D).addr a).1‖ ≤ w / D) :
    stopTime c w ≤ (atomsOf c D).time a + D * fibre c D := by
  have o : (1 : ℝ) ≤ D := mod_cast NeZero.one_le
  have := c.z_nonneg
  by_cases e : D • a = 0
  · obtain ⟨s, r⟩ := ((atomsOf c D).isOfFinAddOrder_iff.1 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨D, NeZero.pos _, e⟩)).resolve_left z
    refine le_of_forall_lt_imp_le_of_dense fun t l => ?_
    have := (period D hw g s l).2 a r
    simp only [Atoms.age, z, ite_false, max_le_iff] at this
    nlinarith [chain_zp_le_fibre c D, fibre_nonneg c D]
  grw [((le_stopTime hw D).1 le_rfl).2.2 _ e ⟨by simpa using size_smul ((atomsOf c D).addr a).2, ?_⟩, Atoms.time_smul_le _ e,
    Real.log_le_self (by positivity), ← z_le_fibre, mul_comm]
  rwa [map_nsmul, Prod.smul_fst, Prod.fst_zero, sub_zero, RCLike.norm_nsmul ℝ, nsmul_eq_mul, ← le_div_iff₀' (by positivity)]

def site [NeZero D] (a : atomsOf c D) : Fin n → 𝔸 := Window.point _ ((atomsOf c D).addr a)

@[simp] theorem real_site [NeZero D] (a : atomsOf c D) : real (site a) = ((atomsOf c D).addr a).1 := rfl

theorem site_mem [NeZero D] (a : atomsOf c D) : finite (site a) ∈ lattice (Fin n) (D : ℚ)⁻¹ := (Window.inCell_lift ((atomsOf c D).addr a).2).mem

variable (c D) in
def Vacant [NeZero D] (τ δ : ℝ) (q : ℚ) (u : Fin n → 𝔸) : Prop :=
  ∀ a : atomsOf c D, finite (site a - u) ∈ lattice (Fin n) q → ‖real (site a - u)‖ ≤ δ → a ≠ 0 ∧ τ ≤ (atomsOf c D).time a

theorem Vacant.zsmul [NeZero D] {L : ℕ} {m : ℤ} {u} (h : Vacant D c (τ + c.zp D) δ (L : ℚ)⁻¹ u) (hw : 0 < w) (g : IsLargeOrder c)
    (l : τ + c.zp D ≤ stopTime c w) (d : m ∣ L) (d' : L ∣ D) (hu : finite u ∈ lattice (Fin n) (D : ℚ)⁻¹) : Vacant D c τ δ 1 (m • u) := by
  have hL : L ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne D) d'
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero (mod_cast hL) d
  have z : (m : ℚ) ≠ 0 := mod_cast hm
  have o : |(((m : ℚ)⁻¹ : ℚ) : ℝ)| ≤ 1 := by push_cast; rw [abs_inv]; exact inv_le_one_of_one_le₀ (mod_cast Int.one_le_abs hm)
  intro a f r
  have key (x : Fin n → 𝔸) (e : real x = real (site a)) (i : Window.InCell _ (finite x) ((atomsOf c D).addr a).2) :
      finite ((m : ℚ)⁻¹ • x) ∈ lattice (Fin n) (D : ℚ)⁻¹ ∧ ∀ b : atomsOf c D, real ((m : ℚ)⁻¹ • x) = real (site b) →
      Window.InCell _ (finite ((m : ℚ)⁻¹ • x)) ((atomsOf c D).addr b).2 → b ≠ 0 ∧ τ + c.zp D ≤ (atomsOf c D).time b := by
    have E : (m : ℚ)⁻¹ • x - u = (m : ℚ)⁻¹ • (x - m • u) := by rw [smul_sub, ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ z]
    have F : finite ((m : ℚ)⁻¹ • x - u) ∈ lattice (Fin n) (L : ℚ)⁻¹ := by
      obtain ⟨j, e⟩ := d
      rw [E, finite_qsmul, ← sub_add_sub_cancel x (site a), map_add]
      exact lattice_le j (by field_simp; exact mod_cast (by linarith)) (smul_mem_lattice (m : ℚ)⁻¹ (add_mem (by simpa using! i) f))
    refine ⟨by simpa using add_mem (lattice_inv_le d' (NeZero.ne D) F) hu, fun b e' i' => h b ?_ ?_⟩
    · simpa using! sub_mem F (one_le_lattice hL (lattice_le_one i'))
    · grw [map_sub, ← e', ← map_sub, E, real_qsmul, norm_smul, Real.norm_eq_abs, o, one_mul, map_sub, e, ← map_sub, r]
  have ne : a ≠ 0 := by
    rintro rfl
    exact ((key 0 (by simp) (by simp [Window.inCell_zero])).2 0 (by simp) (by simp [Window.inCell_zero])).1 rfl
  refine ⟨ne, ?_⟩
  obtain s | p := z_cases c
  · by_contra! lt
    obtain ⟨y, i, mem⟩ := ((atomsOf c D).addr_mem_atoms (a := a) s).2 fun _ => le_rfl
    obtain ⟨F, K⟩ := key (vec ((atomsOf c D).addr a).1 y) rfl i
    obtain ⟨b, i'⟩ := (Window.exists_inCell (N := .of D 1)).2 F
    have l' : (atomsOf c D).time a + c.zp D < stopTime c w := by linarith
    have := (period D hw g s l').1 ((m : ℚ)⁻¹ • vec ((atomsOf c D).addr a).1 y) (by
      obtain ⟨j, e⟩ := d.trans (Int.natCast_dvd_natCast.2 d')
      rw [add_sub_cancel_right, smul_smul, show (D : ℚ) * (m : ℚ)⁻¹ = j by field_simp; exact mod_cast e, Int.cast_smul_eq_zsmul]
      exact zsmul_mem mem j)
    obtain ⟨b', e, T⟩ := ((atomsOf c D).sharp s _ (mem_times hw l') (real ((m : ℚ)⁻¹ • vec ((atomsOf c D).addr a).1 y), b)).1 ⟨_, i', this⟩
    obtain ⟨z, k⟩ := K b' (by rw [real_site, e]) (by rwa [e])
    linarith [T z]
  obtain ⟨B⟩ := (atomsOf c D).nonempty_lift p
  obtain ⟨F, K⟩ := key _ (B.real_eq a) (B.inCell a)
  rw [← map_smul] at F K
  obtain ⟨b, e⟩ := B.surj F
  obtain ⟨z, k⟩ := K b (e ▸ B.real_eq b) (e ▸ B.inCell b)
  rw [atom_zp_eq_zero_of_z_pos p, add_zero] at k
  grw [k, ← div_le_div_iff_of_pos_right p, ← Real.exp_le_exp, ← B.norm_root z, ← B.norm_root ne, e, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul,
    Real.norm_eq_abs, o, one_mul]

variable {c : P → Chain n} {t τ : P → ℝ}

theorem tiny_z : Tiny c fun p => (c p).z := (Tiny.fibre one_ne_zero).of_le fun p => (abs_of_nonneg (c p).z_nonneg).trans_le (z_le_fibre ..)

theorem tiny_narrow (hw : 0 < w) (g : ∀ p, IsLargeOrder (c p)) (l : ∀ p, t p < stopTime (c p) w) (h : Test.HasLevel φ D)
    (r : ∀ x, φ x ≠ 0 → ‖real x‖ ≤ w / D) : Tiny c fun p => (c p).before 1 (t p) (shrink D φ) - φ 0 * t p := by
  have : NeZero D := ⟨h.ne_zero⟩
  have z := NeZero.ne (D : ℚ)
  obtain ⟨C, _, H⟩ := exists_before_sub hw (fits_shrink (D := D) (M := D) ⟨h.support, h.periodic⟩ dvd_rfl)
  obtain ⟨E, _, K⟩ := exists_sum_sub hw (.of (D * D) 1) (shrink D φ)
  refine ⟨D * D, NeZero.ne _, C + (E + |φ 0|) * (D * D : ℕ), fun p => ?_⟩
  have l := (l p).trans_eq (stop_atomsOf _ (D * D)).symm
  have o := mul_nonneg (D * D).cast_nonneg (fibre_nonneg (c p) (D * D))
  have a := H (g p) l
  have b := K (g p) (sub_le_self _ o) l.le
  rw [sum_eq (t := _ - _) fun x ne m => ?_, shrink_apply z, smul_zero] at b
  · grw [z_le_fibre _ (D * D)] at a
    rw [abs_le] at *
    constructor <;> nlinarith [le_abs_self (φ 0), neg_abs_le (φ 0)]
  have := r _ (shrink_apply z φ _ ▸ m)
  rw [real_qsmul, norm_smul, Rat.cast_natCast, Real.norm_natCast, ← le_div_iff₀' (mod_cast NeZero.pos D), div_div] at this
  linarith [stopTime_le_time hw (g p) ne (by simpa [Window.point] using this), stop_atomsOf (w := w) (c p) (D * D)]

variable [HasField n]

theorem tiny_fieldAnomaly (f : ∀ p, (c p).IsFixed) (a : (Fld n)ˣ) : Tiny c fun p => (c p).fieldAnomaly a := by
  have key (a : (Fld n)ˣ) : ∃ u, Tiny c u ∧ ∀ p, -(c p).fieldAnomaly a ≤ u p := by
    obtain ⟨y, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (.of_finite ℚ a.1)).exists_integral_multiple
    have hd := Int.natAbs_ne_zero.2 z
    let d : (Fld n)ˣ := .mk0 y.natAbs (Nat.cast_ne_zero.2 hd)
    have i : IsIntegral ℤ (d * a).1 := by
      convert i.zsmul y.sign using 1
      rw [smul_smul, Int.sign_mul_self_eq_natAbs, natCast_zsmul, nsmul_eq_mul]; rfl
    refine ⟨_, (Tiny.fibre hd).add (tiny_z.mul (∑ v : NumberField.InfinitePlace _, |Real.log (v (d * a).1)|)), fun p => ?_⟩
    have e := (f p).fieldAnomaly_eq (d * a)
    rw [(f p).fieldAnomaly_mul, (c p).fieldAnomaly_rat (a := d) (k := y.natAbs) (Rat.cast_natCast _).symm, (c p).anomaly_nat hd] at e
    have h := Real.log_nonpos (apply_nonneg ..) (Chain.Period.mk_le_one.2 ((c p).prime.valuation_le_one (K := Fld n) ⟨_, i⟩))
    have k := (le_abs_self _).trans (Finset.single_le_sum (f := fun v : NumberField.InfinitePlace _ => |Real.log (v (d * a).1)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (c p).place))
    replace h : (c p).zFin (c p).prime * Real.log (NumberField.FinitePlace.mk (c p).prime (d * a).1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ((c p).zFin_nonneg _) h
    nlinarith [(c p).z_nonneg, chain_zp_le_fibre (c p) y.natAbs, Real.log_natCast_nonneg y.natAbs]
  obtain ⟨u, h, a'⟩ := key a
  obtain ⟨v, k, b⟩ := key a⁻¹
  exact (h.abs.add k.abs).of_le fun p => by have := (f p).fieldAnomaly_inv a; grind

theorem tiny_before_mult (hw : 0 < w) (g : ∀ p, IsLargeOrder (c p)) (f : ∀ p, (c p).IsFixed) (l : ∀ p, t p < stopTime (c p) w) (a : (Fld n)ˣ) (φ) :
    Tiny c fun p => (c p).before 1 (t p) ((multGL n a)⁻¹ • φ) - (c p).before 1 (t p) φ := by
  have all (p : P) : ∃ r s, r ≤ t p ∧ s ≤ t p ∧ (r = t p ∨ s = t p) ∧
      ∀ φ, (c p).before 1 r ((multGL n a)⁻¹ • φ) = (c p).before 1 s φ + φ 0 * (c p).fieldAnomaly a := by
    have m := mem_times hw (l p)
    obtain h | h := le_total ((c p).shift 1 a (t p)) (t p)
    · exact ⟨_, _, le_rfl, h, .inl rfl, (f p).before_shift 1 a m⟩
    refine ⟨_, _, ((f p).shift_le_shift 1 a⁻¹ h ((f p).shift_mem 1 a m)).trans_eq ((f p).shift_inv 1 a m), le_rfl, .inr rfl, fun φ => ?_⟩
    have := (f p).shift_inv 1 a⁻¹ m
    rw [inv_inv] at this
    rw [(f p).before_shift 1 a ((f p).shift_mem 1 _ m), this]
  choose r s hr hs one e using all
  have κ := tiny_fieldAnomaly f a
  have near : Tiny c fun p => r p - s p := by
    obtain ⟨D, _, d⟩ := Test.LevelSeminormBound.of_unit (multGL n a)
    have hD : (0 : ℝ) < D := mod_cast d.ne_zero.bot_lt
    obtain ⟨δ, hδ, eδ⟩ : ∃ δ > 0, (‖realMap (multGL n a)⁻¹.1‖ + 1) * δ = w / D := ⟨w / D / _, by positivity, mul_div_cancel₀ _ (by positivity)⟩
    have B := isBump_round (E := Euc (Fin n)) hδ
    have o := norm_nonneg (realMap (multGL n a)⁻¹.1)
    have L : Test.HasLevel (bump (round (Euc (Fin n)) δ) 1 0) 1 := Test.hasLevel_iff.2 ⟨one_ne_zero, level_bump_dvd (by simp) dvd_rfl⟩
    have h := tiny_narrow hw g (fun p => (hs p).trans_lt (l p)) (L.mono (one_dvd D) d.ne_zero) fun x m => by
      have := (near_of_bump B m).2; rw [sub_zero] at this; nlinarith
    have k := tiny_narrow (φ := (multGL n a)⁻¹ • bump (round _ δ) 1 0) (D := D) hw g (fun p => (hr p).trans_lt (l p))
      (by simpa using! d.level L) fun x m => by
      have := (near_of_bump (x := (multGL n a).1 *ᵥ x) B m).2
      rw [sub_zero] at this
      grw [← Chain.inv_mulVec_mulVec (multGL n a) x, real_mulVec, ContinuousLinearMap.le_opNorm]; nlinarith
    refine ((h.sub k).add κ).congr fun p => ?_
    rw [show shrink D ((multGL n a)⁻¹ • bump (round _ δ) 1 0) = (multGL n a)⁻¹ • shrink D (bump (round _ δ) 1 0) by
      ext; simp [shrink_apply (Nat.cast_ne_zero.2 d.ne_zero), mulVec_smul], e]
    simp [shrink_apply (Nat.cast_ne_zero.2 d.ne_zero), B.zero]; ring
  have move (φ) (x : P → ℝ) (h : ∀ p, x p = r p ∨ x p = s p) : Tiny c fun p => (c p).before 1 (t p) φ - (c p).before 1 (x p) φ := by
    obtain ⟨C, _, H⟩ := exists_before_sub_before hw φ
    exact ((near.abs.add tiny_z).mul C).of_le fun p => (H (g p) (by grind) (l p)).trans (by gcongr; grind)
  exact (((move ((multGL n a)⁻¹ • φ) r (by simp)).sub (move φ s (by simp))).add (κ.mul (φ 0))).congr fun p => by rw [e]; ring

theorem tiny_upto_mult (hw : 0 < w) (g : ∀ p, IsLargeOrder (c p)) (f : ∀ p, (c p).IsFixed) (l : ∀ p, τ p ≤ stopTime (c p) w) (a : (Fld n)ˣ) (φ) :
    Tiny c fun p => (c p).upto (radiusAt (c p) (τ p)) ((multGL n a)⁻¹ • φ) - (c p).upto (radiusAt (c p) (τ p)) φ := by
  obtain ⟨N, z, C, H⟩ := tiny_before_mult (c := fun x : Σ p, Iio (τ p) => c x.1) (t := (·.2)) hw (g ·.1) (f ·.1)
    (fun x => lt_of_lt_of_le x.2.2 (l _)) a φ
  exact ⟨N, z, C, fun p => le_of_tendsto ((tendsto_before hw (g p) (l p) _).sub (tendsto_before hw (g p) (l p) _)).abs
    (eventually_nhdsWithin_of_forall fun t o => H ⟨p, t, o⟩)⟩

end FormsAsCovers.Boundary.Half
