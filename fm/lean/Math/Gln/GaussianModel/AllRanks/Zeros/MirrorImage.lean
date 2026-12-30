import Gln.GaussianModel.AllRanks.Zeros.ClassOfZero
import Gln.GaussianModel.AllRanks.HodgeSign.TubeReflection
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.FibreMultiples
import Gln.GaussianModel.AllRanks.Limit.Twist

noncomputable section
namespace Grand.Zero
open Matrix MeasureTheory Set Limit Tube Label 𝔸
open scoped ComplexConjugate
variable {n M o : ℕ} [HasField n] {P : Type} [Setting n P] {N : Window} {c : Chain n} {ξ : Class P}

theorem z_mul_unclean {U : Chart n N} {D : P → ℂ} (s : U.Supports D) (h : ¬U.datum.Clean) : cls (z (P := P)) * cls D = 0 ∧ cls (z' (P := P)) * cls D = 0 := by
  have m {p} (ne : D p ≠ 0) := U.mem_patch (mt s.eq_zero ne)
  have e {p} (ne : D p ≠ 0) : z p = 0 := (not_lt.1 (mt (Chart.clean_of_pos (m ne)) h)).antisymm (Chain.z_nonneg _)
  constructor <;> refine cls_ofReal (P := P) _ ▸ cls_mul_cls_eq_zero fun p => or_iff_not_imp_right.2 fun ne => Complex.ofReal_eq_zero.2 ?_
  exacts [e ne, (Chain.mirror_z_eq_zero _ (Chart.inTube (m ne))).2 (e ne)]

variable [NeZero M] {U : Chart n (.sym M)} {D w : P → ℂ}

theorem second_fibre (s : U.Supports D) (l : U.IsLabel w) (e : ∀ p, U.IsSharp (chain p) → w p = (U.ball (chain p)).density) {j} (A : U.Adapted j)
    {x y : P → ℝ} (tx : Tame x) (ty : Tame y) (ex : ∀ p, U.IsSharp (chain p) → x p = U.cutTime j (chain p))
    (ey : ∀ p, U.IsSharp (chain p) → y p = (chain p).mirror.total (.sym M) (exactCut _ (-j) 0)) (m : ℕ) :
    U.Supports (fun p => (-1) ^ m * w p ^ (m + 1) * D p) ∧
      cls (z' (P := P)) * cls D * cls y ^ m = cls (z (P := P)) * cls (fun p => (-1) ^ m * w p ^ (m + 1) * D p) * cls x ^ m := by
  induction m with
  | zero =>
    simpa using And.intro (l.mul s) <| Chart.z'_mul s (l.mul s).tame fun p o => mul_eq_mul_right_iff.2 <| or_iff_not_imp_right.2 fun ne => e p (Chart.isSharp_of_ne s ne o)
  | succ m ih =>
    have := Chart.z_slope ih.1 l ty.ofReal tx.neg.ofReal ((Chart.isTrivial_hodge' A 1).congr fun p h => by
      simp [e p h, ex p h, ey p h, hodge', hodge, AtomicBall.zeroMass, -exactCut_zero])
    rw [cls_ofReal, cls_ofReal, cls_neg] at this
    rw [show (fun p => (-1) ^ (m + 1) * w p ^ (m + 1 + 1) * D p) = fun p => -(w p * ((-1) ^ m * w p ^ (m + 1) * D p)) from funext fun _ => by ring, cls_neg]
    exact ⟨(l.mul ih.1).neg, by linear_combination cls y * ih.2 + cls x ^ m * this⟩

theorem exists_dual (U : Chart n (.sym M)) : ∃ R, ∀ c, U.IsSharp c → ∃ t ∈ c.fieldMirror.times M, (HodgeSignConclusion.dual (U.ball c)).twisted = c.fieldMirror.ball (.sym M) t ∧
    (c.fieldMirror.ball (.sym M) t).HeightLE R ∧ (c.fieldMirror.ball (.sym M) t).density = (U.ball c).density⁻¹ := by
  simp only [Chain.times_fieldMirror, Chain.ball_fieldMirror, AtomicBall.heightLE_twisted, AtomicBall.density_twisted]
  obtain ⟨C, k⟩ := HodgeSignConclusion.shapeLE_flip n
  refine ⟨big (max M (2 * U.height)) ^ C, fun c h => ?_⟩
  obtain ⟨t, i, a, b, d⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo (U.enter c) (U.leave c)) (by simpa using h.enter_lt)
    (ae_restrict_of_ae ((HodgeSignConclusion.ball_flip M h.2).and ((k M c _ (le_max_left _ (2 * U.height))).and (HodgeSignConclusion.density_flip M c))))
  have m := h.meets (Ioo_subset_Ico_self i)
  have f : t ∈ c.fullTimes M := ⟨m.time, _, i.1, h.meets_enter.heightLE.rank_eq⟩
  rw [Chart.ball, ← m.ball]
  exact ⟨_, (c.flip_mem M f).1, congrArg _ (a f), (b f (m.heightLE.shapeLE.mono (le_max_right ..))).heightLE ((HodgeSignConclusion.isSharp_flip h.2 f).blurLE (pow_pos (big_pos _) C).le), d f⟩

theorem sharp_mem {U : Chart n N} (h : U.IsSharp c) : sharp (of.symm (U.g c)) ∈ U.box := h.point_mem

theorem density_eq_covol {U : Chart n N} (h : U.IsSharp c) (cl : U.datum.Clean) : (U.ball c).density = (covol (of.symm (U.g c)))⁻¹ := by
  simp [h.density_ball, cl.1, covol]

variable {e₀ : ℝ} {W W' : Chart n (.sym M) → Jet 2 (Mat n)}

variable (P e₀ W W') in
def IsDualPair : Prop := ∀ (U U' : Chart n (.sym M)) (p : P) (u) (δ : GL (Fin n) ℤ), U.IsSharp (chain (mirror p)) → U'.IsSharp (chain p) → ¬(chain p).leg ∣ M →
  U.datum = .clean u → U'.datum = .clean (twistIn n _ * Zero.dualGL u * .map (Int.castRingHom _) δ) →
  U'.g (chain p) = (twistIn n ℝ).1 * (U.g (chain (mirror p)))⁻¹ᵀ * ofInt δ.1 →
    value U' (W' U') p = (covol (of.symm (U.g (chain (mirror p)))) ^ e₀ : ℝ) * conj (value U (W U) (mirror p))

theorem IsDualPair.value_eq (k : IsDualPair P e₀ W W') {U' : Chart n (.sym M)} {p : P} (h : U.IsSharp (chain (mirror p))) (h' : U'.IsSharp (chain p))
    (big : (Window.sym M).size < (chain p).leg) (cl : U.datum.Clean) (e : (HodgeSignConclusion.dual (U.ball (chain (mirror p)))).twisted = U'.ball (chain p)) :
    value U' (W' U') p = (covol (of.symm (U.g (chain (mirror p)))) ^ e₀ : ℝ) * conj (value U (W U) (mirror p)) := by
  obtain ⟨u, q⟩ := cl.exists_eq
  have pr := proper_sharp (g := of.symm (U.g (chain (mirror p)))⁻¹ᵀ) (by simpa [covol] using h.det_ne_zero)
  have d : HodgeSignConclusion.dual (U.ball (chain (mirror p))) = _ := HodgeSignConclusion.dual_ball (f := U.datum.frame (U.point (chain (mirror p)))) (f' := (Datum.clean (Zero.dualGL u)).frame _)
    ((Datum.isSharp_ball _ pr).2 ⟨rfl, rfl⟩) cl.1 rfl (by exact (congrArg₂ (·ᵀ * ·) pr.forms_g h.proper.forms_g).trans (nonsing_inv_mul _ h.det_ne_zero.isUnit)) (by rw [q]; exact u.inv_mul)
  rw [d, AtomicBall.twisted_ball] at e
  obtain ⟨δ, a, b⟩ := (FramedBall.ball_eq_iff_coords (f' := U'.datum.frame (U'.point (chain p)))).1 e
  exact k U U' p u δ h h' (Nat.not_dvd_of_pos_of_lt (NeZero.pos M) (lt_of_le_of_lt (Nat.le_self_pow two_ne_zero M) big)) q
    ((Datum.eq_of_atoms (AddSubgroup.map_bot _) b).trans (Datum.ext (AddSubgroup.map_bot _) rfl))
    (h'.proper.forms_g.symm.trans ((congrArg Coord.g a).trans (congrArg ((twistIn n ℝ).1 * · * ofInt δ.1) pr.forms_g)))

variable [NeZero n]

theorem IsDualPair.reflect_eq (pair : IsDualPair P e₀ W W') {U' : Chart n (.sym M)} {J : Jet 2 (Mat n)} (hJ : ∀ g, sharp g ∈ U.box → J g = (covol g ^ (e₀ - frank n) : ℝ))
    {v x x' : P → ℝ} (sv : U.Supports fun p => v (mirror p)) (s' : U'.Supports v) (tx : Tame x) (tx' : Tame x')
    (q : ∀ p, chain p ∈ U.patch → x p = (chain p).total (.sym M) (exactCut _ 0 0)) (q' : ∀ p, chain p ∈ U'.patch → x' p = (chain p).total (.sym M) (exactCut _ 0 0)) :
    reflect (cls (z (P := P)) * cls (fun p => value U' (W' U') p * v p) * cls x' ^ (frank n - 1)) =
      cls (z (P := P)) * cls (fun p => value U ((-1 : ℂ) ^ (frank n - 1) • J.mulConj (W U)) p * v (mirror p)) * cls x ^ (frank n - 1) := by
  have L := isLabel_value (P := P) U
  have t' := ((isLabel_value U' (W' U')).mul s'.ofReal).tame
  by_cases cl : U.datum.Clean
  swap
  · rw [map_mul, map_mul, reflect_z, reflect_cls, (z_mul_unclean ((L _).mul sv.ofReal) cl).1,
      (z_mul_unclean ((sv.mul ‖W' U'‖).of_le (isSymmetry_mirror.tame t') fun p => ?_) cl).2, zero_mul, zero_mul]
    grw [norm_mul, norm_mul, norm_norm, value, Jet.norm_apply_le, Complex.norm_real]
  obtain ⟨j, A, step, lives⟩ := exists_adapted P U
  obtain ⟨R, dual⟩ := exists_dual U
  obtain ⟨a, pos, b, range⟩ := exists_range (-j)
  obtain ⟨y, ty, ey⟩ := exists_cut P (.sym M) R (-j)
  obtain ⟨u, tu, eu⟩ := exists_time P U j
  obtain ⟨Δ, -, eΔ⟩ := exists_power n (-1)
  obtain ⟨K, -, eK⟩ := exists_power n e₀
  have S := (L ((K U.box).mulConj (W U))).mul sv.ofReal
  have dp := U.density_pos
  have alone : LivesOn (cls (z (P := P))) {p | v p ≠ 0 → value U' (W' U') p = value U ((K U.box).mulConj (W U)) (mirror p) ∧ x' p = y p} :=
    (livesOn_alone_leg P U' (a := min a (2 * U.density)⁻¹) (by positivity) (max b (U.density / 2)⁻¹)).mono fun p ⟨big, o, k⟩ ne => by
    have m' := Chart.isSharp_of_ne s' ne o
    have m := Chart.isSharp_of_ne sv (p := mirror p) (by simpa) ((z_mirror p).trans ((Chain.mirror_z_eq_zero _ (Chart.inTube m'.1)).2 o))
    obtain ⟨t, time, e, -, den⟩ := dual _ m
    obtain ⟨l, r⟩ : (U.ball _).density ≤ _ ∧ _ ≤ _ * (U.ball _).density := Chart.density_near m.point_mem
    rw [← chain_mirror, Limit.mirror_mirror] at time e den
    rw [k m'.1 t time (den ▸ ⟨min_le_of_right_le (inv_anti₀ (by linarith) (by linarith)), le_max_of_le_right (inv_anti₀ (by linarith) (by linarith))⟩)] at e den
    refine ⟨(pair.value_eq m m' big cl e).trans (congrArg (· * _) (eK _ _ (sharp_mem m)).symm), ?_⟩
    obtain ⟨t, time, -, h, -⟩ := dual _ m
    rw [← chain_mirror, Limit.mirror_mirror] at time h
    rw [q' p m'.1, ey p ⟨t, time, h⟩]
    refine .symm (total_congr (by simp only [exactCut_origin (NeZero.ne n)]) fun t time => ?_)
    simp only [exactCut_zero]
    refine by_contra fun ne => ne ?_
    rw [k m'.1 t time (Icc_subset_Icc (min_le_left ..) (le_max_left ..) (range _ right_mem_uIcc _ ne)), den, ← neg_zero, stepAt_inv (by linarith), stepAt_inv (by linarith)]
    exact congrArg _ (step _ m.point_mem)
  obtain ⟨S', e⟩ := second_fibre S (L (Δ U.box)) (fun p m => (eΔ _ _ (sharp_mem m)).trans (by rw [density_eq_covol m cl, Real.rpow_neg_one])) A tu
    (isSymmetry_mirror.tame ty) (fun p m => (eu p m.1).trans (total_eq_cutTime m A))
    (fun p m => by obtain ⟨t, time, -, h, -⟩ := dual _ m; rw [ey _ (chain_mirror p ▸ ⟨t, time, h⟩), chain_mirror, total_exactCut_fmirror]) (frank n - 1)
  rw [mul_pow_congr ((alone.mul_cls fun p => value U' (W' U') p * v p).congr tx' ty fun p m => (m.1 (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul m.2))).2),
    alone.congr t' (isSymmetry_mirror.tame S.tame) fun p m => by by_cases ne : v p = 0; exacts [by simp [ne], by simp [(m ne).1]],
    mul_pow_congr ((lives.mul_cls _).congr tx tu ?_)]
  · simp only [map_mul, map_pow, reflect_z]
    simp only [reflect_cls, Limit.mirror_mirror, e]
    refine congrArg (· * _) (livesOn_z.congr S'.tame ((L _).mul sv.ofReal).tame fun p o => ?_)
    by_cases ne : v (mirror p) = 0
    · simp [ne]
    have m := Chart.isSharp_of_ne sv ne o
    simp only [value, Jet.coe_smul, Pi.smul_apply, smul_eq_mul, Jet.mulConj_apply, eΔ _ _ (sharp_mem m), eK _ _ (sharp_mem m), hJ _ (sharp_mem m),
      Real.rpow_neg_one, Nat.sub_add_cancel NeZero.one_le, Real.rpow_sub_natCast (x := covol (of.symm (U.g (chain p)))) (abs_ne_zero.2 m.det_ne_zero)]
    push_cast
    ring
  rintro p ⟨⟨o, k⟩, ne⟩
  have m := (Chart.isSharp_of_ne sv.ofReal (right_ne_zero_of_mul ne) o).1
  rw [q p m, eu p m]
  exact .symm (total_congr (by simp only [exactCut_origin (NeZero.ne n)]) (k m j right_mem_uIcc))

theorem HasLabel.mirror {h : 3 ≤ (Window.sym M).size} (k : HasLabel h ξ fun i => W' (.of h i)) (ex : Explicit (frank n - 1) ξ) (pair : IsDualPair P e₀ W W')
    {J : Box n → Jet 2 (Mat n)} (hJ : ∀ b g, sharp g ∈ b → J b g = (covol g ^ (e₀ - frank n) : ℝ)) :
    HasLabel h (reflect ξ) fun i => (-1 : ℂ) ^ (frank n - 1) • (J (Chart.of h i).box).mulConj (W (.of h i)) := hasLabel_of_real fun i D sup x tx q => by
  have bound (c) : (Chart.of h i).time c ≤ stay (.sym M) (2 * (Chart.of h i).height) c :=
    (Finset.single_le_sum (f := fun i => (Chart.of h i).time c) (fun _ _ => Chart.time_nonneg ..) (mem_indices.2 le_rfl)).trans (sum_le_stay h _ c)
  generalize Chart.of h i = U at sup q bound ⊢
  have L := isLabel_value (P := P) U
  generalize eW : (-1 : ℂ) ^ (frank n - 1) • (J U.box).mulConj (W U) = V
  obtain ⟨A, a⟩ := sup.le
  obtain ⟨C, c⟩ := HodgeSignConclusion.stay_mirror_le n M
  replace c := c (2 * U.height)
  have pos := pow_pos (big_pos (2 * U.height)) C
  generalize big (2 * U.height) ^ C = R at c pos
  suffices _ by simpa only [Limit.mirror_mirror] using (split_charts h (Q := fun v => U.Supports (fun p => v (Limit.mirror p)) ∧
    cls (fun p => v (Limit.mirror p)) * reflect ξ = cls (z (P := P)) * cls (fun p => value U V p * v (Limit.mirror p)) * cls x ^ (frank n - 1))
    (fun u v _ _ a b => ⟨a.1.add b.1, by
      simp only [Complex.ofReal_add, mul_add, add_mul, cls_add a.1.tame b.1.tame, cls_add ((L V).mul a.1.ofReal).tame ((L V).mul b.1.ofReal).tame, a.2, b.2]⟩)
    (E₀ := fun p => |A| * R * z p) (M := |A| * R) (R := R) (fun _ => mul_nonneg (by positivity) (Chain.z_nonneg _)) (by positivity) (isSymmetry_mirror.tame sup.tame)
    (fun p => (a _).trans <| (mul_le_mul (le_abs_self A) ((bound _).trans (by simpa only [chain_mirror, stay_fmirror] using c (chain p) : _ ≤ R * (z p + stay (.sym M) R (chain p)))) (U.time_nonneg _) (abs_nonneg A)).trans_eq (by ring)) this).2
  intro v t l alt
  have sv : U.Supports fun p => v (Limit.mirror p) := sup.of_le (isSymmetry_mirror.tame t) fun p => by simpa using l (Limit.mirror p)
  refine ⟨sv, ?_⟩
  rw [← reflect_cls, ← map_mul]
  obtain l | ⟨i', s'⟩ := alt
  · rw [k.of_le_z ex t l, map_zero, livesOn_z.mul_eq_zero fun p o => mul_eq_zero_of_right _ (by_contra fun ne => ne ?_), zero_mul]
    simpa [z_mirror, (Chain.mirror_z_eq_zero _ (Chart.inTube (Chart.isSharp_of_ne sv.ofReal ne o).1)).2 o] using l (Limit.mirror p)
  obtain ⟨x', tx', q'⟩ := exists_time P (.of h i')
  rw [← cls_ofReal v, k i' _ x' s'.ofReal tx' fun p o ne => q' p (Chart.isSharp_of_ne s'.ofReal ne o).1, ← eW]
  exact pair.reflect_eq (hJ _) sv s' tx tx' q q'

end Grand.Zero
