import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.OperatorFamilies
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Symmetry

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology

variable {n : ℕ} {A B A' B' : FormOperator n} {F W : Forms n} {b : ℂ} {x : Point n}

def inside (n : ℕ) : Submodule ℂ (Forms n) where
  carrier := {W | ∀ x ∈ dom n, 1 < rho x → W x = 0}
  zero_mem' _ _ _ := rfl
  add_mem' a b x hx l := by simp [a x hx l, b x hx l]
  smul_mem' c _ a x hx l := by simp [a x hx l]

def Outer (A B : FormOperator n) : Prop := B ∈ diffOps n ∧ ∀ W, dil 2 (A W) - B (dil 2 W) ∈ inside n

theorem graded_outer : Graded fun _ => Outer (n := n) where
  zero _ := ⟨zero_mem _, by simp⟩
  one := ⟨one_mem _, by simp⟩
  sub a b := ⟨sub_mem a.1 b.1, fun W => by convert sub_mem (a.2 W) (b.2 W) using 1; simp; abel⟩
  mul {_ _ A A' B B'} a b := ⟨mul_mem a.1 b.1, fun W => by
    have : A' _ ∈ inside n := vanishes_op (continuousOn_rho.isOpen_inter_preimage isOpen_dom (isOpen_Ioi (a := 1))) a.1 (b.2 W)
    simpa using add_mem (a.2 (B W)) this⟩

def pot (t : ℝ) : FormOperator n := potential - ((t * Real.log 4 : ℝ) : ℂ) • quot ddcSmoothLogForm fubiniStudyForm (n - 1)

theorem outer_potential_succ (t) : Outer (pot (t + 1)) (pot t : FormOperator n) := by
  have r := graded_outer (n := n)
  have m {A B A' B' : FormOperator n} := r.mul (j := 0) (k := 0) (a := A) (b := A') (c := B) (d := B')
  have l {B} (a : B ∈ diffOps n) (b : B ∈ level n) : Outer B B := ⟨a, by simp [dil_level b]⟩
  have d (e) := l (ops_le (del_mem e)) (del_level e)
  have h {A B : FormOperator n} (a : Outer A B) : Outer (ddc A) (ddc B) :=
    have := r.sub (k := 0) (m (d true) a) (m a (d true))
    r.add (k := 0) (m (d false) this) (m this (d false))
  have f (k x) : smoothLogCoef k (x : Point n) = smoothLogDeriv k (rho x ^ 2) := rfl
  have z (x : Point n) : rho (zoom 2 x) ^ 2 = 4 * rho x ^ 2 := by rw [rho_zoom two_pos.le]; ring
  have s (t : ℝ) : Outer (mul (smoothLogCoef 0) - (((t + 1) * Real.log 4 : ℝ) : ℂ) • 1) (mul (smoothLogCoef 0) - ((t * Real.log 4 : ℝ) : ℂ) • 1 : FormOperator n) :=
    ⟨sub_mem (mul_mem_diffOps _) (Subalgebra.smul_mem _ (one_mem _) _), fun W x _ l => by
      simp only [Forms.sub_apply, dil_apply, LinearMap.sub_apply, mul_apply, f, z, LinearMap.smul_apply, Forms.smul_apply,
        Module.End.one_apply, map_sub, map_smul]
      rw [smoothLogDeriv_eq.1 _ (by nlinarith), smoothLogDeriv_eq.1 _ (by nlinarith), Real.log_mul (by norm_num) (by positivity)]; push_cast; module⟩
  have c (z : ℂ) : ddc (mul (smoothLogCoef 0) - z • 1) = (ddcSmoothLogForm : FormOperator n) := by simp [ddcSmoothLogForm, ddc, mul_sub, sub_mul]
  have ζ : Outer ddcSmoothLogForm (ddcSmoothLogForm : FormOperator n) := by simpa only [c] using h (s 0)
  have η : Outer fubiniStudyForm (fubiniStudyForm : FormOperator n) := h (l (mul_mem_diffOps _) (mul_homog (k := 0) fun _ _ _ => by simp; rfl))
  have ω : Outer (bott sC) (bott sC : FormOperator n) := by
    have a (e) : contact e sC ∈ diffOps n :=
      contact_eq e (sC (n := n)) ▸ ops_le (wedgeOp_inl_mem e fun i => sub_mem (βC_mem i) (mul_mem isBase_yCoord.mem (dualP_mem_invariants i)))
    have b (e) : contact e sC ∈ homog n 1 :=
      contact_eq e (sC (n := n)) ▸ wedgeOp_homog e fun a t _ x => by cases a <;> simp [sC]; ring
    refine ⟨mul_mem (mul_mem_diffOps _) (mul_mem (a _) (a _)), fun W x _ l => ?_⟩
    simp only [Forms.sub_apply, bott, Module.End.mul_apply]
    rw [dil_apply, mul_apply, map_smul, ← dil_apply, b _ 2 two_ne_zero, b _ 2 two_ne_zero, mul_apply, f, f, z,
      smoothLogDeriv_eq.2.1 _ (by nlinarith), smoothLogDeriv_eq.2.1 _ (by nlinarith)]
    simp only [map_smul, Forms.smul_apply]; push_cast; simp only [zpow_one]; module
  convert r.add (k := 0) (m (s t) (r.quot ζ η (n - 1))) (m ω (r.rest (g := gammaF) (g' := gammaF) ζ η (h ω) (n - 1))) using 1 <;>
    simp only [pot, potential, sub_mul, smul_mul_assoc, one_mul] <;> abel

def scale (k : ℕ) : ℝ := 2⁻¹ ^ k

theorem scale_pos (k) : 0 < scale k := by unfold scale; positivity
@[simp] theorem scale_ne (k) : scale k ≠ 0 := (scale_pos k).ne'
@[simp] theorem scale_zero : scale 0 = 1 := pow_zero _
theorem scale_succ (k) : 2 * scale (k + 1) = scale k := by unfold scale; ring
theorem scale_le {j k} (h : j ≤ k) : scale k ∈ Set.Ioc 0 (scale j) := ⟨scale_pos k, pow_le_pow_of_le_one (by norm_num) (by norm_num) h⟩
theorem scale_mem (k) : scale k ∈ Set.Ioc 0 1 := scale_zero ▸ scale_le k.zero_le

def rate (k : ℕ) : ℝ := (3 / 4) ^ k

theorem rate_pos (k) : 0 < rate k := by unfold rate; positivity
theorem summable_rate : Summable rate := summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem scale_le_rate (k) : |scale k * (k + 1)| ≤ 2 * rate k := by
  have := one_add_mul_le_pow (a := (2⁻¹ : ℝ)) (by norm_num) k
  rw [abs_of_pos (mul_pos (scale_pos k) (by positivity)), show rate k = scale k * (1 + 2⁻¹) ^ k by rw [scale, ← mul_pow]; norm_num [rate]]
  nlinarith [scale_pos k]

def thomAt (k : ℕ) : FormOperator n := dil (scale k)⁻¹ * thom

def potentialAt (k : ℕ) : FormOperator n := dil (scale k)⁻¹ * pot k

def kappa (k : ℕ) : FormOperator n := dil (scale k)⁻¹ * (dil 2 * pot (k + 1) * dil 2⁻¹ - pot k)

def small (k : ℕ) : FormOperator n := ((0 ^ k : ℝ) : ℂ) • (flatten * thomAt k) + (del false * del true - d₁ * d₂) * kappa k

def source : FormOperator n := total fun k => P 1 * (flatten * small k)

theorem potential_mem_diffOps (t) : pot t ∈ diffOps n := (outer_potential_succ t).1

theorem IsForm.diffOps {k} (h : IsForm k B) : B ∈ diffOps n := by
  induction h with
  | coef h => exact mul_mem_diffOps h
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem a b
  | wedge _ _ a => exact mul_mem (cliff_mem_diffOps _) a

theorem thom_mem {S : Subalgebra ℂ (FormOperator n)} (h : ∀ {k B}, IsForm k B → B ∈ S) : thom ∈ S :=
  Graded.chern (G := fun _ (B _ : FormOperator n) => B ∈ S) (z' := 0) (h' := 0) (g' := 0) ⟨fun _ => zero_mem _, one_mem _, sub_mem, mul_mem⟩
    (h ((IsForm.coef _).isForm_ddc (k := 0))) (h ((IsForm.coef _).isForm_ddc (k := 0))) (h ((isForm_bott _).isForm_ddc (k := 1))) _

theorem kappa_maps : kappa ∈ maps n scale fun k => k + 1 := Maps.mk fun {ι} j w F f => by
  have p {F : ι → Forms n} (f : Bdd (dom n) w fun i => F i) (t : ι → ℝ) (l : ∀ i, |t i| ≤ |(j i : ℝ) + 1|) :
      Bdd (dom n) (fun i => w i * (j i + 1)) fun i => pot (t i) (F i) := by
    have a := f.op (potential_mem_diffOps 0)
    refine ((a.index id 1 fun i => ?_).add ((((f.op (potential_mem_diffOps 1)).sub a).scale t).index id 1 fun i => ?_)).congr fun i x _ => ?_
    · simpa using le_mul_of_one_le_right (abs_nonneg (w i)) (le_abs.2 (.inl (by simp)))
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left (l i) (abs_nonneg (w i))
    · simp only [pot, id, LinearMap.sub_apply, LinearMap.smul_apply, Forms.sub_apply, Forms.smul_apply, ← Complex.coe_smul]
      push_cast; module
  have e (k) (F : Forms n) : dil (scale k) (kappa k F) = dil 2 (pot (k + 1) (dil 2⁻¹ F)) - pot k F := by
    rw [kappa, Module.End.mul_apply, dil_dil]; simp
  refine ⟨?_, 1, fun i x hx l => ?_⟩ <;> simp only [e]
  · exact ((p (f.dil _) _ fun _ => le_rfl).dil 2).sub (p f (j ·) fun i => abs_le_abs_of_nonneg (by positivity) (by simp))
  · simpa [dil_dil] using (outer_potential_succ (j i)).2 (dil 2⁻¹ (F i)) x hx (by linarith [norm_nonneg (yAt x)])

theorem zeta_good : ddcSmoothLogForm ∈ good n (1, 1) := by simpa only [zero_add, ddcSmoothLogForm] using ddc_mem_good (smoothLogDeriv_good (n := n) 0)
theorem gamma_good : gammaF ∈ good n (2, 2) := by simpa [gammaF] using ddc_mem_good (bott_good (n := n))

theorem potential_mem_good (t) : pot t ∈ good n ((n - 1 : ℕ) - 1, (n - 1 : ℕ) - 1) := by
  have q := graded_good.quot (z' := 0) (h' := 0) (zeta_good (n := n)) eta_good (n - 1)
  have r := graded_good.rest (z' := 0) (h' := 0) (g' := 0) (zeta_good (n := n)) eta_good gamma_good (n - 1)
  exact sub_mem (add_mem (good_mul (smoothLogDeriv_good 0) q) (good_mul bott_good r (by simp; ring))) (Submodule.smul_mem _ _ q)

theorem kappa_good (k) : kappa k ∈ good n ((n - 1 : ℕ) - 1, (n - 1 : ℕ) - 1) := good_mul (dil_good (by simp))
  (sub_mem (good_mul (good_mul (dil_good two_ne_zero) (potential_mem_good _) (zero_add _)) (dil_good (by simp)) (add_zero _)) (potential_mem_good _)) (zero_add _)

theorem thomAt_good (k) : thomAt k ∈ good n ((n - 1 : ℕ), (n - 1 : ℕ)) := good_mul (dil_good (by simp))
  (graded_good.chern (z' := 0) (h' := 0) (g' := 0) (zeta_good (n := n)) eta_good gamma_good (n - 1))

theorem small_good (k) : flatten * small k ∈ good n ((n - 1 : ℕ), (n - 1 : ℕ)) :=
  good_mul flatten_good (add_mem (Submodule.smul_mem _ _ (good_mul flatten_good (thomAt_good k) (zero_add _)))
    (good_mul (sub_mem (good_mul (del_good _) (del_good _) rfl) (good_mul d₁_good d₂_good rfl)) (kappa_good k))) (zero_add _)

variable [NeZero n]

theorem thomAt_maps : (fun k => flatten * thomAt k) ∈ maps n scale 1 := Maps.mk fun j w F f => by
  have e (k) (F : Forms n) : dil (scale k) (thomAt k F) = thom F := by simp [thomAt, dil_dil]
  refine flatten_strong (C := 1) ?_ (fun i x hx y l => ?_) fun _ => scale_pos _ <;> simp only [e, Pi.one_apply, mul_one]
  exacts [f.op (thom_mem IsForm.diffOps), value_thom hx y l _]

theorem small_maps : small ∈ maps n scale rate := by
  refine add_mem (maps_index thomAt_maps id (0 ^ ·) 1 (fun _ _ => by rw [LinearMap.smul_apply, map_smul]; rfl)
    fun k => by cases k <;> simp [rate]) (maps_mono (c := fun k => scale k * (k + 1)) ?_ 2 scale_le_rate)
  · convert sub_mem (Keeps.maps (keeps_level scale_mem (del_mem false) (del_level _)) (maps_theta scale_mem false kappa_maps))
      (maps_theta scale_mem true (Keeps.maps (keeps_d₂ scale_mem) (kappa_maps (n := n)))) using 1
    funext k; simp only [Pi.sub_apply, d₁, d₂]; noncomm_ring

theorem smooth_total {A : ℕ → FormOperator n} {c} (s : Summable c) (a : A ∈ maps n (fun _ => 1) c) :
    (∀ F, Sums (A · F) (total A F)) ∧ (fun _ : Unit => total A) ∈ maps n 1 1 :=
  (maps_total (κ := Unit) (r := 1) (c := 1) (A := fun a => A a.2) s (by simp)
    (by simpa using (maps_reindex a Prod.snd : _ ∈ maps n _ _))).imp (· ()) id

omit [NeZero n] in
theorem mapsWeakToStrong_one {κ : Type} : (fun _ : κ => P 1) ∈ smooths n fun _ => 1 := mapsWeakToStrong_P (by simp) (t := 1) (by simp) (by simp)

theorem source_spec : (∀ F : Forms n, Sums (fun k => P 1 (flatten (small k F))) (source F)) ∧ (fun _ : Unit => source) ∈ maps n 1 1 :=
  smooth_total summable_rate (maps_smooth (by simp) mapsWeakToStrong_one small_maps scale_mem)

theorem source_good : source ∈ good n ((n - 1 : ℕ), (n - 1 : ℕ)) :=
  sum_good (A := fun k => P 1 * (flatten * small k)) source_spec.1 fun k => good_mul (P_good 1) (small_good k)

structure IsFlat (F : Forms n) : Prop where
  dil (t) : dil t F = F
  del (e) : del e F = 0

abbrev onGraph (b : ℂ) : Forms n →ₗ[ℂ] Forms n ⧸ ideal n b 0 := Submodule.mkQ _

omit [NeZero n] in
theorem onGraph_op (h : ∀ {W}, W ∈ ideal n b 0 → B W ∈ ideal n b 0) (e : onGraph b W = onGraph b F) : onGraph b (B W) = onGraph b (B F) :=
  (Submodule.Quotient.eq _).2 (map_sub B W F ▸ h ((Submodule.Quotient.eq _).1 e))

theorem onGraph_flatten (z : b ≠ 0) (W : Forms n) : onGraph b (flatten W) = onGraph b W := ((Submodule.Quotient.eq _).2 (flatten_sub z W)).symm

omit [NeZero n] in
theorem onGraph_value (y : yAt x = 0) (e : onGraph (detAt x) W = onGraph (detAt x) F) : value x W = value x F :=
  sub_eq_zero.1 (map_sub (value x) W F ▸ value_of_mem ((Submodule.Quotient.eq _).1 e) y)

def thomClosednessDefectLeak (e : Bool) (k : ℕ) : FormOperator n := theta e * (flatten * thomAt k)

theorem leak_remainder_mem_maps_scale (e) : thomClosednessDefectLeak e ∈ maps n scale scale := by simpa using! (maps_theta scale_mem e thomAt_maps : _ ∈ maps n _ _)

def error (Y : FormOperator n) (k : ℕ) : FormOperator n := d₁ * Y * (flatten * thomClosednessDefectLeak false k) + (d₂ * Y - Y * d₂) * (flatten * thomClosednessDefectLeak true k)

theorem error_maps {κ : Type} {r : κ → ℝ} {Y : κ → FormOperator n} (m : ∀ a, r a ∈ Set.Ioc 0 1) (y : Y ∈ smooths n r) (k : κ → ℕ)
    (l : ∀ a, scale (k a) ∈ Set.Ioc 0 (r a)) : (fun a => error (Y a) (k a)) ∈ maps n r fun a => scale (k a) :=
  (maps n _ _).add_mem (maps_smooth m (Keeps.after (keeps_d₁ m) y) (maps_reindex (leak_remainder_mem_maps_scale _) k) l)
    (maps_smooth m (sub_mem (Keeps.after (keeps_d₂ m) y) (Keeps.before (keeps_d₂ m) y)) (maps_reindex (leak_remainder_mem_maps_scale _) k) l)

def pieces (M : ℕ) (F : Forms n) : Forms n := ∑ k ∈ range (M + 1), flatten (small k F)

omit [NeZero n] in
theorem tendsto_value {U : ℕ → Forms n} (u : U ∈ strong n (fun _ => 1) scale) (hx : x ∈ dom n) :
    Tendsto (fun M => value x (U (M + 1))) atTop (𝓝 0) := by
  obtain ⟨C, -, l⟩ := strong_near u (by simp) hx 1
  refine (squeeze_zero_norm (fun M => l M (by simp)) ?_).comp (tendsto_add_atTop_nat 1)
  simpa [scale] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul C

omit [NeZero n] in
theorem Sums.tendsto {U : ℕ → Forms n} (s : Sums U W) (hx : x ∈ dom n) :
    Tendsto (fun M => Thom.value x (∑ k ∈ range (M + 1), U k)) atTop (𝓝 (Thom.value x W)) := by
  simpa only [map_sum, Function.comp_def] using (s.value hx).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

namespace IsFlat

variable (f : IsFlat F)
include f

omit [NeZero n] in
theorem kappa_eq (k) : kappa k F = potentialAt (k + 1) F - potentialAt k F := by simp [kappa, potentialAt, f.dil, dil_dil, scale, pow_succ, mul_comm]

omit [NeZero n] in
theorem del_thomAt (e k) : Newton.del e (thomAt k F) = 0 := by
  rw [thomAt, Module.End.mul_apply, ← dil_level (del_level e) (by simp), ← Module.End.mul_apply _ thom, del_thom]; simp [f.del]

omit [NeZero n] in
theorem del_del_potentialAt (k) :
    Newton.del false (Newton.del true (potentialAt k F)) = thomAt k F - ((n - 1 + 1) • (-fubiniStudyForm) ^ (n - 1) : FormOperator n) F := by
  have c (e) : Commute (Newton.del e) (quot ddcSmoothLogForm fubiniStudyForm (n - 1) : FormOperator n) := Graded.quot (G := fun _ (a _ : FormOperator n) => Commute (Newton.del e) a)
    (z' := 0) (h' := 0) ⟨by simp, by simp, .sub_right, .mul_right⟩ (commute_del_ddc e _) (commute_del_ddc e _) _
  have l : mul logNormSqCoef ∈ level n := mul_homog (k := 0) fun _ _ _ => by simp; rfl
  replace l := sub_mem (mul_mem (del_level true) l) (mul_mem l (del_level true))
  replace l : (n - 1 + 1) • (-fubiniStudyForm) ^ (n - 1) ∈ level n :=
    nsmul_mem (pow_mem (neg_mem (add_mem (mul_mem (del_level false) l) (mul_mem l (del_level false)))) _) _
  have p : (scale k)⁻¹ ≠ 0 := by simp
  have := LinearMap.congr_fun (c true) F
  simp only [Module.End.mul_apply, f.del, map_zero] at this
  simp only [potentialAt, thomAt, Module.End.mul_apply, ← dil_level (del_level _) p, thom_eq, LinearMap.add_apply, map_add,
    dil_level l p, f.dil, add_sub_cancel_left]
  simp [pot, this, ddc, ac, f.del]

theorem pieces_eq (z : b ≠ 0) (M) :
    onGraph b (pieces M F) = onGraph b (thomAt (M + 1) F - d₁ (d₂ (∑ k ∈ range (M + 1), kappa k F))) := by
  have e := f.del_del_potentialAt
  have s (k) : onGraph b (flatten (small k F)) = ((0 ^ k : ℝ) : ℂ) • onGraph b (thomAt k F) +
      (onGraph b (thomAt (k + 1) F) - onGraph b (thomAt k F)) - onGraph b (d₁ (d₂ (kappa k F))) := by
    rw [onGraph_flatten z]
    simp only [small, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_add, map_smul,
      onGraph_flatten z, f.kappa_eq, map_sub, e]
    abel
  simp only [pieces, map_sum, s, map_sub]
  rw [sum_sub_distrib, sum_add_distrib, sum_range_sub fun k => onGraph b (thomAt k F), sum_range_succ']
  simp

theorem d_pieces (z : b ≠ 0) (M) : onGraph b (d₁ (pieces M F)) = onGraph b (flatten (thomClosednessDefectLeak true (M + 1) F)) ∧
    onGraph b (d₂ (pieces M F)) = onGraph b (-flatten (thomClosednessDefectLeak false (M + 1) F)) := by
  rw [onGraph_op d₁_ideal (f.pieces_eq z M), onGraph_op d₂_ideal (f.pieces_eq z M)]
  simp only [map_neg, onGraph_flatten z, thomClosednessDefectLeak, Module.End.mul_apply, onGraph_op (theta_ideal _) (onGraph_flatten z _), map_sub,
    d₁_d₁_apply, d₂_d₁_apply, d₂_d₂_apply, map_zero]
  simp [d₁, d₂, f.del_thomAt]

theorem hat_pieces (z : b ≠ 0) (y : ∀ {W}, W ∈ ideal n b 0 → B W ∈ ideal n b 0) (M) :
    onGraph b (hat B (pieces M F)) = onGraph b (d₁ (d₂ (B (pieces M F))) + error B (M + 1) F) := by
  obtain ⟨p, q⟩ := f.d_pieces z M
  simp only [hat, error, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_add, map_sub, map_neg,
    onGraph_op d₁_ideal (onGraph_op y q), onGraph_op d₂_ideal (onGraph_op y p), onGraph_op y (onGraph_op d₂_ideal p)]
  abel

theorem closed (z : b ≠ 0) : d₁ (source F) ∈ ideal n b 0 ∧ d₂ (source F) ∈ ideal n b 0 := by
  have k {d : FormOperator n} (e) (m : d ∈ ops n) (c : Commute d (P 1))
      (h : ∀ M, onGraph b (d (pieces M F)) = onGraph b (flatten (thomClosednessDefectLeak e (M + 1) F))) : d (source F) ∈ ideal n b 0 := by
    refine mem_ideal z ?_
    rintro x hx rfl y
    refine tendsto_nhds_unique (((source_spec.1 F).op (ops_le m)).tendsto hx) ((tendsto_value
      (maps_apply (maps_smooth (by simp) mapsWeakToStrong_one (leak_remainder_mem_maps_scale e) scale_mem) F) hx).congr fun M => ?_)
    rw [← map_sum d, ← map_sum (P 1), ← Module.End.mul_apply d, c]
    exact (onGraph_value y (onGraph_op (made_ideal (P_made 1)) (h M))).symm
  exact ⟨k true d₁_mem (d₁_P 1) fun M => (f.d_pieces z M).1, neg_mem_iff.1 (k (d := -d₂) false (neg_mem d₂_mem) (d₂_P 1).neg_left
    fun M => by rw [LinearMap.neg_apply, map_neg, (f.d_pieces z M).2, map_neg, neg_neg])⟩

end IsFlat

end FormsAsCovers.Infinity.Thom
