import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Hypotheses
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem sq {Y : Type} [TopologicalSpace Y] (F : C(unitInterval × unitInterval, Y))
    (a b c d : C(unitInterval, Y)) (ha : ∀ s, F (0, s) = a s) (hb : ∀ s, F (1, s) = b s)
    (hc : ∀ s, F (s, 0) = c s) (hd : ∀ s, F (s, 1) = d s) : curveClass₂ d * curveClass₂ a = curveClass₂ b * curveClass₂ c := by
  have := curveClass_mul_profinitePathMap_of_homotopy F a b ha hb c d hc hd (curveClass_mem_paths (ContinuousMap.id _) rfl rfl)
  rwa [gmap_curveClass, gmap_curveClass] at this

private def ml (τ : ℍ) (c : ℂ) (v : V) : V :=
  ![(c * zz τ v).im / τ.im, (c * zz τ v).re - τ.re * ((c * zz τ v).im / τ.im)]

private theorem zz_ml_eq_mul (τ : ℍ) (c : ℂ) (v : V) : zz τ (ml τ c v) = c * zz τ v := by
  have := τ.im_pos.ne'
  unfold ml
  generalize c * zz τ v = z
  apply Complex.ext
  · simp only [zz, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      cons_val_zero, cons_val_one, coe_re, coe_im]; ring
  · simp only [zz, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      cons_val_zero, cons_val_one, coe_re, coe_im]; field_simp; ring

private theorem periodCoord_inj (τ : ℍ) {v w : V} (h : zz τ v = zz τ w) : v = w := by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp [zz, τ.im_pos.ne'] at h1 h2
  funext k
  fin_cases k
  · exact h1
  · simpa [h1] using h2

private theorem periodCoord_smul (τ : ℂ) (r : ℝ) (v : V) : zz τ (r • v) = r * zz τ v := by
  simp [zz]; ring
private theorem periodCoord_add (τ : ℂ) (v w : V) : zz τ (v + w) = zz τ v + zz τ w := by
  simp [zz]; ring
private theorem zz_map_sub (τ : ℂ) (v w : V) : zz τ (v - w) = zz τ v - zz τ w := by
  simp [zz]; ring
private theorem periodCoord_zero (τ : ℂ) : zz τ 0 = 0 := by simp [zz]

private theorem exists_zz_rm_eq_mul_zz_smul (g : SL(2, ℤ)) (τ : ℍ) : ∃ μ : ℂ, ∀ v, zz τ (rm v g) = μ * zz (g • τ : ℍ) v := by
  have hc := coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hc
  have hμ : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have him := (g • τ).im_pos
    rw [h0, div_zero] at hc
    rw [UpperHalfPlane.im, hc] at him
    simp at him
  refine ⟨((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ), fun v => ?_⟩
  rw [zz, zz, hc, mul_add _ (_ * _), ← mul_assoc, mul_div_cancel₀ _ hμ]
  simp only [rm, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  push_cast
  ring

private theorem eq_zero_of_lattice_of_norm_lt_nat {n : ℕ} {v : V} (h : Lat n v) (hv : ‖v‖ < n) : v = 0 := by
  funext k
  obtain ⟨m, e⟩ := h k
  have h1 := (norm_le_pi_norm v k).trans_lt hv
  rw [e, Real.norm_eq_abs] at h1
  have h2 : |(n : ℤ) * m| < n := by exact_mod_cast h1
  have h3 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro m rfl) h2
  rw [e, h3]; simp

private theorem lat_zero (n : ℤ) : Lat n 0 := fun _ => ⟨0, by simp⟩

private theorem ok_ml_of_norm_lt_one {K : Type} (τ : ℍ) {c : ℂ} (hc : c ≠ 0) {A : K → V} (h : IsAdmissibleTuple A)
    (hn : ∀ i, ‖ml τ c (A i)‖ < 1) : IsAdmissibleTuple fun i => ml τ c (A i) := by
  have key : ∀ v w : V, zz τ w = c * zz τ v → w = 0 → ∀ n, Lat n v := fun v w e e0 n => by
    rw [e0, periodCoord_zero] at e
    rw [periodCoord_inj τ (((mul_eq_zero.1 e.symm).resolve_left hc).trans (periodCoord_zero _).symm)]
    exact lat_zero n
  refine ⟨fun i l => h.1 i (key _ _ (zz_ml_eq_mul ..) (eq_zero_of_lattice_of_norm_lt_nat (n := 1) l (by simpa using hn i)) _),
    fun i j ij => ⟨fun l => (h.2 i j ij).1 (key _ _ ?_ (eq_zero_of_lattice_of_norm_lt_nat (n := 2) l ?_) _),
      fun l => (h.2 i j ij).2 (key _ _ ?_ (eq_zero_of_lattice_of_norm_lt_nat (n := 2) l ?_) _)⟩⟩
  · simp only [zz_map_sub, zz_ml_eq_mul]; ring
  · refine (norm_sub_le _ _).trans_lt ?_
    have := hn i; have := hn j; push_cast; linarith
  · simp only [periodCoord_add, zz_ml_eq_mul]; ring
  · refine (norm_add_le _ _).trans_lt ?_
    have := hn i; have := hn j; push_cast; linarith

private theorem norm_le_norm_periodCoord (v : V) : ‖v‖ ≤ ‖zz Complex.I v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  fin_cases k
  · simpa [zz] using Complex.abs_im_le_norm (zz Complex.I v)
  · simpa [zz] using Complex.abs_re_le_norm (zz Complex.I v)

private theorem continuous_complexMul {Y : Type} [TopologicalSpace Y] {τ : Y → ℍ} {c : Y → ℂ} {v : Y → V}
    (h1 : Continuous τ) (h2 : Continuous c) (h3 : Continuous v) :
    Continuous fun y => ml (τ y) (c y) (v y) := by
  have hz : Continuous fun y => c y * zz (τ y) (v y) := by
    have := UpperHalfPlane.continuous_coe.comp h1
    unfold zz
    exact h2.mul ((this.mul (by fun_prop)).add (by fun_prop))
  have hd : Continuous fun y => (c y * zz (τ y) (v y)).im / (τ y).im :=
    (Complex.continuous_im.comp hz).div (UpperHalfPlane.continuous_im.comp h1) fun y => (τ y).im_pos.ne'
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact hd
  · exact (Complex.continuous_re.comp hz).sub ((UpperHalfPlane.continuous_re.comp h1).mul hd)

private def N {K : Type} (x : X K) (c : ℂ) : ℍ × (K → V) := (x.1.1, fun i => ml x.1.1 c (x.1.2 i))

private theorem valueMap_scale_eq_of_isDeckRelated (e : El) {K : Type} [Finite K] {x y : X K} {g s} (h : IsDeckRelated x y g s 0) (c : ℂ)
    (hx hy) : e.Wm K ⟨N x c, hx⟩ = e.Wm K ⟨N y c, hy⟩ := by
  refine (e.cov.fib K _ _).2 ⟨g, s, 0, h.1, h.2.1, fun i => periodCoord_inj y.1.1 ?_⟩
  obtain ⟨μ, hμ⟩ := exists_zz_rm_eq_mul_zz_smul g y.1.1
  have z0 : (fun k => ((2 * (0 : K → Fin 2 → ℤ) i k : ℤ) : ℝ)) = (0 : V) := by funext k; simp
  simp only [N]
  rw [zz_ml_eq_mul, h.2.2 i, z0, add_zero, add_zero, periodCoord_smul, periodCoord_smul, hμ, hμ, ← h.2.1, zz_ml_eq_mul]
  ring

private theorem N_neg (e : El) {K : Type} [Finite K] (x : X K) {c c' : ℂ} (h : c' = -c)
    (hx hy) : e.Wm K ⟨N x c, hx⟩ = e.Wm K ⟨N x c', hy⟩ := by
  refine (e.cov.fib K _ _).2 ⟨1, -1, 0, fun i j => by simp, (one_smul _ _).symm,
    fun i => periodCoord_inj x.1.1 ?_⟩
  have z0 : (fun k => ((2 * (0 : K → Fin 2 → ℤ) i k : ℤ) : ℝ)) = (0 : V) := by funext k; simp
  have r1 : ∀ v, rm v 1 = v := fun v => by simp [rm]
  simp only [N]
  rw [zz_ml_eq_mul, z0, add_zero, periodCoord_smul, r1, zz_ml_eq_mul, h]
  simp

private def ex (t : unitInterval) : ℂ := Complex.exp ((Real.pi * t : ℝ) * Complex.I)
private theorem ex0 : ex 0 = 1 := by simp [ex]
private theorem ex1 : ex 1 = -1 := by simp [ex]
private theorem norm_unitExp (t) : ‖ex t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private theorem exc : Continuous ex := by unfold ex; fun_prop

private theorem ml_real_mul_eq_smul (τ : ℍ) (r : ℝ) (c : ℂ) (v : V) : ml τ (r * c) v = r • ml τ c v :=
  periodCoord_inj τ (by rw [zz_ml_eq_mul, periodCoord_smul, zz_ml_eq_mul, mul_assoc])
private theorem complexMul_one (τ : ℍ) (v : V) : ml τ 1 v = v := periodCoord_inj τ (by rw [zz_ml_eq_mul, one_mul])
private theorem ml_ex_eq_rot (t : unitInterval) (v : V) :
    ml I (ex t) v = rot ((1 : ℕ) * Real.pi * t) v := by
  refine periodCoord_inj I ?_
  rw [zz_ml_eq_mul, ex, Complex.exp_mul_I, Nat.cast_one, one_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [zz, rot, cons_val_zero, cons_val_one, coe_I]
  generalize Real.cos _ = a
  generalize Real.sin _ = b
  push_cast
  linear_combination (b * v 0 : ℂ) * Complex.I_mul_I

private theorem small {K : Type} [Finite K] {x y : X K} (p : Path x y) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ a t i, ‖ml (p a).1.1 (ε * ex t) ((p a).1.2 i)‖ < 1 := by
  have := Fintype.ofFinite K
  have hc : Continuous fun (u : unitInterval × unitInterval) (i : K) =>
      ml (p u.1).1.1 (ex u.2) ((p u.1).1.2 i) :=
    continuous_pi fun i => continuous_complexMul (by fun_prop) (exc.comp continuous_snd) (by fun_prop)
  obtain ⟨C, hC0, hC⟩ := (isCompact_range hc).isBounded.exists_pos_norm_le
  refine ⟨1 / (C + 1), by positivity, by rw [div_le_one (by positivity)]; linarith, fun a t i => ?_⟩
  have h := (norm_le_pi_norm _ i).trans (hC _ ⟨(a, t), rfl⟩)
  rw [ml_real_mul_eq_smul, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ (by positivity)]
  linarith

private theorem gen (e : El) {K : Type} [Finite K] {x y : X K} {T} (hI : x.1.1 = I)
    (hn : ∀ i, ‖zz Complex.I (x.1.2 i)‖ < 1) (hT : e.IsHalfTurnLoop 1 x T) (p : Path x y) {g s}
    (hd : IsDeckRelated x y g s 0) (hp : ∀ a, ∀ r ∈ Set.Ioc (0 : ℝ) 1, IsAdmissibleTuple (r • (p a).1.2)) :
    Commute (e.w (cls p)) T := by
  obtain ⟨γ, hγ, rfl⟩ := hT
  obtain ⟨ε, e0, e1, hε⟩ := small p
  let ρ : unitInterval → ℝ := fun r => 1 - (1 - ε) * r
  have hρ : ∀ r, ρ r ∈ Set.Ioc (0 : ℝ) 1 := fun r => by
    have := r.2.1; have := r.2.2
    constructor <;> simp only [ρ] <;> nlinarith
  have ρ0 : ρ 0 = 1 := by simp [ρ]
  have ρ1 : ρ 1 = ε := by simp [ρ]
  have ρc : Continuous ρ := by fun_prop
  clear_value ρ
  have hne : ∀ r t, (ρ r : ℂ) * ex t ≠ 0 := fun r t =>
    mul_ne_zero (by exact_mod_cast (hρ r).1.ne') (Complex.exp_ne_zero _)
  let H : unitInterval × unitInterval × unitInterval → ℍ × (K → V) :=
    fun w => N (p w.1) (ρ w.2.1 * ex w.2.2)
  have Hc : Continuous H := by
    have := exc
    exact Continuous.prodMk (by fun_prop)
      (continuous_pi fun i => continuous_complexMul (by fun_prop) (by fun_prop) (by fun_prop))
  let Φ : C({w // IsAdmissibleTuple (H w).2}, MM K) := (e.Wm K).comp
    ⟨fun w => ⟨H w.1, w.2⟩, (Hc.comp continuous_subtype_val).subtype_mk _⟩
  have o1 : ∀ a r, IsAdmissibleTuple (H (a, r, 0)).2 := fun a r => by
    have : (H (a, r, 0)).2 = ρ r • (p a).1.2 := by
      funext i; simp only [H, N]; rw [ex0, ml_real_mul_eq_smul, complexMul_one]; rfl
    rw [this]; exact hp a _ (hρ r)
  have o2 : ∀ r t, IsAdmissibleTuple (H (0, r, t)).2 := fun r t => by
    refine ok_ml_of_norm_lt_one _ (hne r t) (p 0).2 fun i => (norm_le_norm_periodCoord _).trans_lt ?_
    simp only [p.source, hI]
    have := zz_ml_eq_mul I (ρ r * ex t) (x.1.2 i)
    rw [coe_I] at this
    rw [this, norm_mul, norm_mul, norm_unitExp, mul_one, Complex.norm_real, Real.norm_of_nonneg (hρ r).1.le]
    exact mul_lt_one_of_nonneg_of_lt_one_right (hρ r).2 (norm_nonneg _) (hn i)
  have o3 : ∀ a t, IsAdmissibleTuple (H (a, 1, t)).2 := fun a t =>
    ok_ml_of_norm_lt_one _ (hne 1 t) (p a).2 fun i => by rw [ρ1]; exact hε a t i
  have hd' : IsDeckRelated (p 0) (p 1) g s 0 := by simpa using hd
  let u : C(unitInterval, MM K) := Φ.comp ⟨fun r => ⟨(0, r, 0), o1 _ _⟩, by fun_prop⟩
  let q : C(unitInterval, MM K) := Φ.comp ⟨fun a => ⟨(a, 1, 0), o1 _ _⟩, by fun_prop⟩
  let T' : C(unitInterval, MM K) := Φ.comp ⟨fun t => ⟨(0, 1, t), o2 _ _⟩, by fun_prop⟩
  have s1 := sq (Φ.comp ⟨fun w => ⟨(w.1, w.2, 0), o1 _ _⟩, by fun_prop⟩) u u ((e.Wm K).comp p) q
    (fun _ => rfl) (fun r => (valueMap_scale_eq_of_isDeckRelated e hd' _ (o1 0 r) (o1 1 r)).symm)
    (fun a => congrArg (e.Wm K) (Subtype.ext (Prod.ext rfl (funext fun i => by
      change ml _ (ρ 0 * ex 0) _ = _
      rw [ρ0, ex0, Complex.ofReal_one, one_mul, complexMul_one]; rfl)))) (fun _ => rfl)
  have s2 := sq (Φ.comp ⟨fun w => ⟨(0, w.1, w.2), o2 _ _⟩, by fun_prop⟩) ((e.Wm K).comp γ) T' u u
    (fun t => congrArg (e.Wm K) (Subtype.ext (Prod.ext
      (by change (p 0).1.1 = _; rw [p.source, hI, (hγ t).1]) (funext fun i => by
      change ml (p 0).1.1 (ρ 0 * ex t) ((p 0).1.2 i) = _
      rw [ρ0, Complex.ofReal_one, one_mul, p.source, hI, ml_ex_eq_rot, (hγ t).2]))))
    (fun _ => rfl) (fun _ => rfl)
    (fun r => (N_neg e _ (by simp [ex0, ex1]) (o2 r 0) (o2 r 1)).symm)
  have s3 := sq (Φ.comp ⟨fun w => ⟨(w.1, 1, w.2), o3 _ _⟩, by fun_prop⟩) T' T' q q
    (fun _ => rfl) (fun t => (valueMap_scale_eq_of_isDeckRelated e hd' _ (o3 0 t) (o3 1 t)).symm) (fun _ => rfl)
    (fun a => (N_neg e _ (by simp [ex0, ex1]) (o3 a 0) (o3 a 1)).symm)
  rw [El.w, El.w, pathClass_eq_curveClass p p fun _ => rfl, gmap_curveClass, gmap_curveClass]
  refine mul_left_cancel (a := curveClass₂ u) ?_
  rw [← mul_assoc, ← s1, mul_assoc, s2, ← mul_assoc, s3, mul_assoc, s1, ← mul_assoc, ← s2, mul_assoc]

theorem gaugeMatrix_eighth_lemma : D3 := fun e _ _ _ T hI hn hT _ hy =>
  closure_minimal (t := {y | y * T = T * y})
    (by rintro _ ⟨y, p, g, s, hd, hp, rfl⟩; exact gen e hI hn hT p hd hp)
    (isClosed_eq (by fun_prop) (by fun_prop)) hy

theorem mem_pi_wm_of_mem_dn (e : El) (K : Type) [Finite K] (x : X K) : ∀ y ∈ e.AuxiliaryModuliSubset x, y ∈ ProfiniteFundamentalGroup (e.Wm K x) :=
  fun _ hy => mem_Pi.2 (closure_minimal (by
    rintro _ ⟨y, p, g, s, hd, -, rfl⟩
    have := P.map (e.Wm K) (cls_mem p)
    rwa [← (e.cov.fib K x y).2 ⟨g, s, 0, hd⟩] at this) (P.closed _ _) hy)

theorem norm_zz_lt_one_of_norm_le_half {v : V} (h : ‖v‖ ≤ 1 / 2) : ‖zz Complex.I v‖ < 1 := by
  have h0 := abs_le.1 ((norm_le_pi_norm v 0).trans h)
  have h1 := abs_le.1 ((norm_le_pi_norm v 1).trans h)
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp [zz]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

theorem scalableLoops_le_centralizer_halfTurn (hy : Hy) (e : El) (K : Type) [Finite K] (x : X K) (hI : x.1.1 = I)
    (hn : ∀ i, ‖x.1.2 i‖ ≤ 1 / 2) (T : G (MM K)) (hT : e.IsHalfTurnLoop 1 x T) :
    ∀ y ∈ e.AuxiliaryModuliSubset x, y ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ Commute y T := fun y h =>
  ⟨mem_pi_wm_of_mem_dn e K x y h, gaugeMatrix_eighth_lemma e K x T hI (fun i => norm_zz_lt_one_of_norm_le_half (hn i)) hT y h⟩

end PadicSections.GrothendieckTeichmullerTheory.R
