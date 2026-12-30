import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.Tube
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.AdelicFrames

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.𝔸 Grand.Chain Set Filter Topology Half NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global
open FormsAsCovers.Tube hiding fibre
open scoped Matrix
variable {n M N : ℕ} {c d : Chain n} {w s : ℝ} {x y : Global.Frame n} {u : Fin n → 𝔸} {v : Fin n → ℤ}

theorem accurate_congr (a : Stays c) (b : Stays d) (e : ∀ s, c.fwd.stab s = d.fwd.stab s) (h : Accurate c M) : Accurate d M := by
  obtain ⟨s, D, t⟩ := d.exists_time b.start_mem.1
  have C : c.Atomic s := by rwa [Atomic, e]
  have g : c.group 1 (c.time 1 s) = d.group 1 (start d) := by rw [← t, C.group_time 1, D.group_time 1, e]
  exact fun v => (h v).imp fun _ => .imp_left fun m => g ▸ group_mono _ _ (a.grid_le_iff.1 (by simpa only [points, g] using b.start_mem.2.ge)) m

@[fun_prop] theorem continuous_adelic : Continuous (adelic (n := n)) := by
  have h : Continuous fun x : Global.Frame n => (adelic x).1 := continuous_matrix fun i j => by simp only [adelic_apply]; fun_prop
  exact Units.continuous_iff.2 ⟨h, by simpa only [Function.comp_def, map_inv] using h.comp continuous_inv⟩

instance instCompactSpaceGeneralLinearGroupFinSubtype𝔸fMemSubringZhat : CompactSpace (GL (Fin n) Zhat) :=
  have : CompactSpace Zhat := isCompact_iff_compactSpace.1 isCompact_Zhat
  have : CompactSpace (Matrix (Fin n) (Fin n) Zhat) := inferInstanceAs (CompactSpace (_ → _ → _))
  inferInstance

theorem exists_tame {K : Set (GL (Fin n) 𝔸)} (k : IsCompact K) : ∃ D ≠ 0, ∃ R > 0, ∀ a ∈ K, Tame D R a := by
  obtain ⟨D, z, int⟩ := (divisible_ne_zero.and (eventually_subset_lattice ((k.prod (isCompact_box (ι := Fin n) 0 1)).image
    (f := fun p => finite (p.1.1 *ᵥ p.2)) (by fun_prop)))).exists
  obtain ⟨R, p, le⟩ := (k.image (f := fun a => realMap a.1) (continuous_clm_apply.2 fun u => by
    simpa [real_mulVec] using (by fun_prop : Continuous fun a : GL (Fin n) 𝔸 => real (a.1 *ᵥ 𝔸.vec u 0)))).isBounded.exists_pos_norm_le
  refine ⟨D, z, R, p, fun a m => ⟨fun {x} i => ?_, fun x => real_mulVec a.1 x ▸ ContinuousLinearMap.le_of_opNorm_le _ (le _ ⟨a, m, rfl⟩) _⟩⟩
  have := smul_mem_lattice D (int (finite (a.1 *ᵥ x)) ⟨(a, 𝔸.vec 0 (finite x)), ⟨m, by simp, by simpa⟩, by simp [finite_mulVec]⟩)
  rwa [mul_inv_cancel₀ (by simpa), Nat.cast_smul_eq_nsmul, ← map_nsmul] at this

theorem real_transpose : real ((adelic x).1ᵀ *ᵥ u) = WithLp.toLp 2 (x.1.1ᵀ *ᵥ real u) := real_mulVec ..

theorem finite_transpose (h : finite u ∈ lattice (Fin n) 1) : finite ((adelic x).1ᵀ *ᵥ u) ∈ lattice (Fin n) 1 := by
  rw [finite_mulVec, mem_lattice_one]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, adelic_apply]
  exact fun i => sum_mem fun j _ => mul_mem (x.2.1 j i).2 (mem_lattice_one.1 h j)

theorem finite_transpose_one (g) : finite ((adelic (g, 1)).1ᵀ *ᵥ u) = finite u := by
  rw [finite_mulVec]; funext i; simp [Matrix.mulVec, dotProduct, adelic_apply, Matrix.one_apply, apply_ite Subtype.val]

def density (g : GL (Fin n) ℝ) : ℝ := |g.1.det|⁻¹

theorem density_pos (g : GL (Fin n) ℝ) : 0 < density g := inv_pos.2 (abs_pos.2 g.det_ne_zero)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

def turn (y : Global.Frame n) : GL (Fin n) 𝔸 := (dualGL (ratGL (Tube.coords n).mat * adelic y))⁻¹ * twist n

theorem val_turn : (turn y).1 = (ratGL (Tube.coords n).mat * adelic y).1ᵀ * (twist n).1 := rfl

theorem turn_mul (y x : Global.Frame n) (u) : (turn (y * x)).1 *ᵥ u = (adelic x).1ᵀ *ᵥ (turn y).1 *ᵥ u := by
  simp only [val_turn, map_mul, Units.val_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, mul_assoc]

@[fun_prop] theorem continuous_turn : Continuous fun y : Global.Frame n => turn y := 
  have c : Continuous fun a : GL (Fin n) 𝔸 => dualGL a := Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
  (c.comp (continuous_const.mul continuous_adelic)).inv.mul continuous_const

variable (n) in
def cov (i : Fin (frank n)) : Fin n → ℤ := (Tube.coords n).covec (Pi.single i 1)

theorem cov_ne (i) : cov n i ≠ 0 := by simp [cov]

def dual (y : Global.Frame n) (i : Fin (frank n)) : Fin n → 𝔸 := (turn y)⁻¹.1 *ᵥ diag (cov n i)

theorem turn_mult (m : y ∈ frames n) (a : 𝓞 (Fld n)) (i) : (turn y).1 *ᵥ multIn n 𝔸 a *ᵥ dual y i = diag ((Tube.coords n).covec (Pi.single i a)) := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  obtain ⟨b, o⟩ : IsUnit (a : Fld n) := by simpa
  have k := conj_mult m b
  rw [show Frame.toGL y * ratGL (Tube.coords n).mat = ratGL (Tube.coords n).mat * adelic y by simp [Frame.toGL]] at k
  have d : dualGL (multGL n b) = twist n * (multGL n b)⁻¹ * (twist n)⁻¹ := by
    rw [← inverseTransposeOverField_multGL, inverseTransposeOverField_eq]; nth_rw 1 [← twist_inv]; group
  have e : turn y * (multGL n b * (turn y)⁻¹) = dualGL (reframe.symm (multGL n b))⁻¹ := by simp only [← k, turn, map_inv, map_mul, d]; group
  rw [← o, dual, Matrix.mulVec_mulVec _ (multIn n 𝔸 b), Matrix.mulVec_mulVec]
  rw [← val_multGL, ← Units.val_mul, ← Units.val_mul, e, (isInt_mult o).transpose.diag,
    transpose_toInt, Matrix.transpose_smul, Matrix.transpose_one, cov, Tube.scalar_mulVec, ← Pi.single_smul', smul_eq_mul, mul_one]

abbrev sight (c : Chain n) (y : Global.Frame n) : Chain n := look (view c 1) y

theorem sight_eq : sight c y = (ratGL (Tube.coords n).mat * adelic y)⁻¹ • c := by simp [sight, look, view, mul_smul]

@[simp] theorem zp_auxiliary_chain_eq : (sight c y).zp N = c.zp N := by rw [sight_eq, smul_fibreWeight]

theorem turn_smul : turn y • c.fieldMirror = (dualGL (ratGL (Tube.coords n).mat * adelic y))⁻¹ • c.mirror := by rw [turn, mul_smul, twist_fmirror]

theorem stab_turn (s) : (sight c y).mirror.fwd.stab s = (turn y • c.fieldMirror).fwd.stab s := by rw [sight_eq, mirror_stab, map_inv, turn_smul]

theorem stays_turn (h : Stays (sight c y)) : Stays (turn y • c.fieldMirror) ∧ duration (turn y • c.fieldMirror) = density y.1 * duration (sight c y) ∧
    ∀ v, age (turn y • c.fieldMirror) v = density y.1 * age (sight c y).mirror v := by
  have e : density y.1 * absDet (ratGL (Tube.coords n).mat * adelic y) = 1 := by
    rw [map_mul, absDet_rationalGL, one_mul, show absDet (adelic y) = _ from absDet_joinGL y.1 ⟨y.2, rfl⟩]; exact inv_mul_cancel₀ (abs_ne_zero.2 y.1.det_ne_zero)
  rw [← h.duration_mirror, turn_smul]
  rw [sight_eq] at h ⊢
  obtain ⟨s, d, a⟩ := h.mirror.dualGL_inv_smul_mirror
  exact ⟨s, by rw [← d, ← mul_assoc, e, one_mul], fun v => by rw [← a, ← mul_assoc, e, one_mul]⟩

theorem stays_sight (h : Stays (turn y • c.fieldMirror)) : Stays (sight c y) := by
  rw [turn_smul] at h
  simpa only [sight_eq, dualGL_dualGL, mirror_mirror] using h.mirror.dualGL_inv_smul_mirror.1

def Narrow (w : ℝ) (Y : Set (GL (Fin n) ℝ)) : Prop :=
  ∃ D : ℕ, D ≠ 0 ∧ ∃ R > 0, D * (R * w) < 1 ∧ ∀ y : Global.Frame n, y.1 ∈ Y → Tame D R (turn y) ∧ Tame D R (turn y)⁻¹

variable {Y : Set (GL (Fin n) ℝ)}

theorem eventually_narrow (k : IsCompact Y) : ∀ᶠ w in 𝓝 0, Narrow w Y := by
  have k := (k.prod isCompact_univ).image continuous_turn
  obtain ⟨D, z, R, p, h⟩ := exists_tame (k.union k.inv)
  filter_upwards [(by fun_prop : Continuous fun w : ℝ => D * (R * w)).continuousAt.eventually_lt continuousAt_const (by simp : D * (R * 0) < 1)] with w l
  exact ⟨D, z, R, p, l, fun y m => ⟨h _ (.inl ⟨y, ⟨m, trivial⟩, rfl⟩), h _ (.inr ⟨y, ⟨m, trivial⟩, rfl⟩)⟩⟩

variable (hw : 0 < w) (nar : Narrow w Y)
include hw nar

theorem Narrow.half_eq (φ : Test (Fin n) ℝ) : ∃ N ≠ 0, ∃ C, ∀ {c : Chain n} {y : Global.Frame n} {i}, y.1 ∈ Y → IsLargeOrder c.fieldMirror → Stays (sight c y) →
    Accurate (sight c y) N → c.zp N < duration (sight c y) → c.mirror.zp N < density y.1 * duration (sight c y) → Beside (turn y • φ) (cov n i) →
    |half c.fieldMirror w φ - φ (dual y i) * (density y.1 * (duration (sight c y) + right (sight c y) i))| ≤ C * c.mirror.zp N := by
  obtain ⟨D, z, R, p, small, tame⟩ := nar
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨1, one_ne_zero, 0, fun {c} => (c.dim_ne_zero rfl).elim⟩
  have o := mul_ne_zero φ.level_ne_zero z
  obtain ⟨N, ne, C, h⟩ := exists_half_eq hn hw z p small φ o
  refine ⟨N, ne, C, fun {c y i} m g st acc a b near => ?_⟩
  obtain ⟨s, dur, age⟩ := stays_turn st
  have := h (tame y m).1 (tame y m).2 g s (accurate_congr st.mirror s stab_turn (acc.mirror st ne (by rwa [zp_auxiliary_chain_eq]))) (by rwa [dur, fmirror_zp_eq_mirror_zp]) (cov_ne i) near
    fun x ov => by
      simp only [Test.act_apply]
      refine φ.hasLevel.periodic (sub_eq_zero.1 ?_) ?_ <;> rw [← map_sub, ← Matrix.mulVec_sub]
      · exact (tame y m).2.real_zero (by simp [ov.1])
      have := nsmul_integral φ.level ((tame y m).2.int (inv_smul_integral o ov.2))
      rwa [smul_smul, Matrix.mulVec_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 o)] at this
  rwa [dur, age, ← mul_add, fmirror_zp_eq_mirror_zp, Test.act_apply] at this

theorem Narrow.exists_tube (m : y ∈ frames n) (o : N ≠ 0) {U} (nhd : U ∈ 𝓝 (1 : GL (Fin n) ℝ)) (sub : ∀ g ∈ U, y.1 * g ∈ Y) :
    ∃ M ≠ 0, ∀ᶠ x in 𝓝 (dual y), ∀ {c : Chain n} {s}, c.IsFixed → c.fieldMirror.z = 0 → c.fieldMirror.Atomic s →
    c.fieldMirror.time 1 s + c.mirror.zp M < cutTime c.fieldMirror w → (∀ i, x i ∈ c.fieldMirror.fwd.stab s) → ∃ g ∈ U, Stays (sight c (y * (g, 1))) ∧
      (c.zp N < duration (sight c (y * (g, 1))) → Accurate (sight c (y * (g, 1))) N) ∧ ∀ {φ : Test (Fin n) ℝ} {i}, Beside (turn (y * (g, 1)) • φ) (cov n i) →
      |c.fieldMirror.upto s φ| ≤ φ.seminorm 0 * (density (y.1 * g) * (duration (sight c (y * (g, 1))) + right (sight c (y * (g, 1))) i)) := by
  obtain ⟨D, z, R, p, -, tame⟩ := nar
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨1, one_ne_zero, .of_forall fun _ c => (c.dim_ne_zero rfl).elim⟩
  obtain ⟨M, ne, h⟩ := exists_stays hn hw z p o
  let X (x : Fin (frank n) → Fin n → 𝔸) (j) := ∑ i, multIn n 𝔸 ((Tube.coords n).covec.symm (Pi.single j 1) i) *ᵥ x i
  have lim (j) : Tendsto (fun x => (turn y).1 *ᵥ X x j) (𝓝 (dual y)) (𝓝 (diag (Pi.single j 1))) := Continuous.tendsto' (by fun_prop) _ _ <| by
    simp only [X, Matrix.mulVec_sum, turn_mult m, ← map_sum, Finset.univ_sum_single, AddEquiv.apply_symm_apply]
  let L (x) : Flat.Label n := fun i j => real ((turn y).1 *ᵥ X x j) i
  have label : Tendsto L (𝓝 (dual y)) (𝓝 Flat.std) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    (Continuous.tendsto' (f := fun u : Fin n → 𝔸 => real u i) (by fun_prop) _ _ (by rw [real_diag]; simp [Flat.std, Pi.single_apply, eq_comm])).comp (lim j)
  have unit : ∀ᶠ l : Flat.Label n in 𝓝 Flat.std, (Matrix.of l)ᵀ.det ≠ 0 := (continuous_id.matrix_transpose.matrix_det).continuousAt.eventually_ne <| by
    rw [← columns_one]; exact Matrix.det_one.trans_ne one_ne_zero
  refine ⟨M, ne, ?_⟩
  filter_upwards [label.eventually unit, (Flat.tendsto_frame.comp label).inv.eventually_mem (s := U) (by rwa [inv_one]), eventually_all.2 fun j =>
    (lim j).eventually_mem (((isOpen_lattice (Nat.cast_ne_zero.2 ne)).preimage (f := fun u : Fin n → 𝔸 => finite (u - diag (Pi.single j 1))) (by fun_prop)).mem_nhds (by simp))]
    with x unit mem acc c s fixed sharp S early old
  have row : (Flat.frame (L x)).1 = (Matrix.of (L x))ᵀ := by simp only [Flat.frame, (Matrix.isUnit_iff_isUnit_det _).2 unit.isUnit, ↓reduceDIte]; rfl
  change (Flat.frame (L x))⁻¹ ∈ U at mem
  generalize Flat.frame (L x) = g at mem row
  have t := tame (y * (g⁻¹, 1)) (sub _ mem)
  let H : AddSubgroup (Fin n → ℤ) := .ofSub {v | ∃ u ∈ (turn (y * (g⁻¹, 1)) • c.fieldMirror).fwd.stab s, Over M u v} ⟨0, 0, zero_mem _, by simp [Over]⟩
    fun _ ⟨_, a, b⟩ _ ⟨_, a', b'⟩ => ⟨_, sub_mem a a', by simp only [← sub_eq_add_neg, map_sub, b.1, b'.1], by
      rw [← sub_eq_add_neg, map_sub diag, sub_sub_sub_comm, map_sub]; exact sub_mem b.2 b'.2⟩
  have basis (j) : Pi.single j 1 ∈ H := by
    refine ⟨_, (c.fieldMirror.carries_smul _).mem_stab (u := X x j) (sum_mem fun i _ => ?_), ?_, by rw [turn_mul, map_sub, finite_transpose_one, ← map_sub]; exact acc j⟩
    · generalize (Tube.coords n).covec.symm (Pi.single j 1) i = a
      obtain rfl | z := eq_or_ne a 0
      · simp
      simpa only [val_multGL, Units.val_mk0] using! keeps_mult (b := .mk0 a (by simpa)) fixed.isFixed_fieldMirror sharp rfl s S _ (old i)
    rw [turn_mul, real_transpose, Matrix.mulVec_transpose]
    ext i
    have k : (Matrix.of (L x))ᵀ * g⁻¹.1 = 1 := by rw [← row, g.mul_inv]
    exact (congrFun₂ k j i).trans (by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  obtain ⟨s', acc, le⟩ := h t.1 t.2 sharp S (by rwa [fmirror_zp_eq_mirror_zp]) fun v =>
    show v ∈ H from Finset.univ_sum_single v ▸ sum_mem fun j _ => by simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using zsmul_mem (basis j) (v j)
  have st := stays_sight s'
  obtain ⟨-, dur, age⟩ := stays_turn st
  refine ⟨_, mem, st, fun l => ?_, fun near => (le (cov_ne _) near).trans_eq (by rw [dur, age, ← mul_add]; rfl)⟩
  rw [← zp_auxiliary_chain_eq (y := y * (g⁻¹, 1))] at l
  simpa only [mirror_mirror] using (accurate_congr s' st.mirror (fun _ => (stab_turn _).symm) acc).mirror st.mirror o
    (by rwa [st.mirror_zp_eq_of_min_lt_duration o (min_lt_of_left_lt l), st.duration_mirror])

end FormsAsCovers.Boundary.FinitePlaceVanishing
