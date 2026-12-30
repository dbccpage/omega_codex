import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.FlatMajorant
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.InfinitePlace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.BandUnits

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Real MeasureTheory Grand Grand.𝔸 Set FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders FormsAsCovers.Boundary.Lower
open FormsAsCovers.Tube (ι)
open Grand.Chain (shrink)
open scoped SchwartzMap

variable {n K : ℕ} {c : Chain n} {s B m : ℝ}

variable (K c s B) in
def IsLean : Prop := ∀ f : Test (Fin n) ℝ, f.level ∣ 1 → f 0 = 0 → ∀ A ≥ 0, (∀ x, f x ≤ A / (1 + ‖real x‖) ^ (2 * K + 4)) → c.upto s f ≤ A * B

variable (K c s B) in
structure Splits : Prop where
  scale (M : ℕ) : M ≠ 0 → c.fwd.scale M s ≤ s
  lean : IsLean K c s B
  dual : IsLean K c.mirror (-s) B

theorem Splits.mirror (h : Splits K c s B) : Splits K c.mirror (-s) B := ⟨fun M z => by
  rw [Boundary.Bars.scale_mirror _ (Nat.cast_ne_zero.2 z), neg_le_neg_iff, ← (c.fwd.scale M).le_iff_le, Boundary.Bars.scale_inv _ (Nat.cast_ne_zero.2 z)]; exact h.scale M z,
  h.dual, (neg_neg s).symm ▸ h.lean⟩

theorem Splits.mono (h : Splits K c s m) (l : m ≤ B) : Splits K c s B :=
  ⟨h.1, fun f a z A p k => (h.2 f a z A p k).trans (by gcongr), fun f a z A p k => (h.3 f a z A p k).trans (by gcongr)⟩

theorem theta_le {F g : Euc (Fin 2) → ℝ} {A : ℝ} (p : IsPair F g) (zero : F 0 = 0) (A0 : 0 ≤ A) (le : ∀ x, F x ≤ A / (1 + ‖x‖) ^ (2 * K + 4)) (σ O) :
    theta F σ O ≤ A * 288 * exp ((K + 2) * σ) := hasSum_le_of_sum_le (p.hasSum σ O) fun s => by
  have sum := Entry.sum_le_of_apart (s := s) (p := ι) (d := 2) 0 (by simp) one_pos fun v _ w _ ne => (one_le_norm (sub_ne_zero.2 ne)).trans_eq (by rw [map_sub])
  refine (Finset.sum_le_sum fun v _ => ?_).trans ((Finset.mul_sum ..).ge.trans ((mul_le_mul_of_nonneg_left sum (a := A * 16 * exp ((K + 2) * σ)) (by positivity)).trans_eq (by ring)))
  obtain rfl | ne := eq_or_ne v 0
  · rw [node_zero, zero]; positivity
  have one := one_le_norm ne
  grw [le, norm_node, sub_zero, show 1 + exp (-σ / (2 : ℕ)) * ‖ι v‖ ≥ exp (-σ / 2) * ((1 + ‖ι v‖) / 2) by grw [← le_add_of_nonneg_left zero_le_one (a := _ * _)]; push_cast; gcongr; linarith,
    mul_pow, ← exp_nat_mul, ← pow_le_pow_right₀ (by linarith : 1 ≤ (1 + ‖ι v‖) / 2) (Nat.le_add_left 4 (2 * K)), show (2 * K + 4 : ℕ) * (-σ / 2) = -((K + 2) * σ) by push_cast; ring, exp_neg]
  exact le_of_eq (by field_simp; ring)

theorem setIntegral_le_of_exp_decay (sum : HasSum (fun σ => densityTime c σ * exp (-(K + 1) * |σ|)) m) {h : ℝ → ℝ} {S} (ms : MeasurableSet S) (int : IntegrableOn h S) (B0 : 0 ≤ B)
    (le : ∀ t ∈ S, 0 < h t → ∃ σ, t ∈ timesAt c σ ∧ h t ≤ B * exp (-(K + 1) * |σ|)) : ∫ t in S, h t ≤ B * m := by
  have pos σ : 0 ≤ densityTime c σ * exp (-(K + 1) * |σ|) := mul_nonneg measureReal_nonneg (exp_pos _).le
  have := sum.summable.countable_support.to_subtype
  have each σ : MeasurableSet (timesAt c σ) ∧ volume (timesAt c σ) = .ofReal (densityTime c σ) :=
    let ⟨_, _, e⟩ := exists_Ico c σ; ⟨e ▸ measurableSet_Ico, (ofReal_measureReal (by simp [e])).symm⟩
  replace sum := ((hasSum_subtype_support (f := fun σ => densityTime c σ * exp (-(K + 1) * |σ|))).2 sum).mul_left B
  dsimp only [Function.comp] at sum
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part int]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_le_of_le_ofReal (sum.nonneg fun _ => mul_nonneg B0 (pos _)) ((setLIntegral_mono' ms
    (g := fun t => ∑' σ : Function.support fun σ => densityTime c σ * exp (-(K + 1) * |σ|), (timesAt c σ).indicator (fun _ => .ofReal (B * exp (-(K + 1) * |σ.1|))) t) fun t m => ?_).trans
      ((setLIntegral_le_lintegral ..).trans_eq ?_)))
  · obtain l | l := le_or_gt (h t) 0
    · simp [ENNReal.ofReal_of_nonpos l]
    obtain ⟨σ, k, l⟩ := le t m l
    exact le_trans (by grw [l, indicator_of_mem k]) (ENNReal.le_tsum ⟨σ, mul_ne_zero (densityTime_ne_zero.2 ⟨t, k⟩) (exp_ne_zero _)⟩)
  rw [lintegral_tsum fun σ => (measurable_const.indicator (each _).1).aemeasurable, ← sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg B0 (pos _)) sum.summable]
  exact tsum_congr fun σ => by rw [lintegral_indicator_const (each _).1, (each _).2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem halves_le (two : n = 2) (h : Turns c) (z : c.z = 0) (line : Chain.HasRealLine c.core) (sum : HasSum (fun σ => densityTime c σ * exp (-(K + 1) * |σ|)) m) {f : Test (Fin n) ℝ}
    (level : f.level ∣ 1) (zero : f 0 = 0) : c.late f.mirror = 0 ∧ ∀ τ ∈ c.times 1, ∀ A ≥ 0, (∀ x, f x ≤ A / (1 + ‖real x‖) ^ (2 * K + 4)) →
      ((∀ t < τ, ∀ σ, t ∈ timesAt c σ → σ ≤ 0) → c.upto (c.radius 1 τ) f ≤ A * (288 * m)) ∧ ∀ σ ≥ 0, τ ∈ timesAt c σ → c.mirror.upto (-c.radius 1 τ) f ≤ A * (288 * m) := by
  subst two
  have one {f : Test (Fin 2) ℝ} (l : f.level ∣ 1) : Test.cell (f.slice 0) 0 1 = f := by
    have k := Test.hasLevel_iff.2 ⟨one_ne_zero, l⟩
    ext x; rw [Test.cell_apply _ _ one_ne_zero, Test.slice_apply]; split_ifs with m
    exacts [(k.periodic (by simp) (by simpa using m)).symm, by_contra fun z => m (by simpa using k.support (Ne.symm z))]
  obtain ⟨F, eF, val⟩ : ∃ F, Test.cell F 0 1 = f.mirror.mirror ∧ ∀ u, F u = (f (vec u 0) + f (vec (-u) 0)) / 2 :=
    ⟨_, one (f.mirror.level_mirror_dvd.trans (f.level_mirror_dvd.trans level)), fun u => by
      rw [Test.slice_apply, Test.mirror_mirror, show -vec u 0 = vec (-u) 0 from ext_parts (by simp) (by simp)]⟩
  obtain ⟨G, pair⟩ : ∃ G : 𝓢(_, ℝ), IsPair F G := have pair : IsPair F _ := ⟨⟨F, rfl⟩, fun _ => by simp [val, add_comm], fun _ => rfl⟩
    ⟨(Test.mirror (Test.cell F 0 1)).slice 0, pair.congr (fun _ => rfl) fun x => by simp [Test.slice_apply, pair.mirror_apply]⟩
  have F0 : F 0 = 0 := by simp [val, zero]
  have late : c.late (Test.cell G 0 1) = 0 := second_half_eq_zero fun ξ k => by simp [pair.symm.mirror_apply, h.perp_real line k, F0]
  refine ⟨by rwa [← pair.mirror, eF, Chain.mirror_three] at late, fun τ time A A0 le => ?_⟩
  have bound := theta_le (K := K) pair F0 A0 fun u => by grw [val, le, le]; simp
  have key {H : 𝓢(_, ℝ)} {S} (ms : MeasurableSet S) (int : IntegrableOn (c.mass 1 · (Test.cell H 0 1)) S) (off : ∀ t ∈ S, t ∈ c.times 1 → H 0 ≠ 0 → ∃ σ, t ∈ timesAt c σ)
      (l : ∀ t ∈ S, ∀ σ, t ∈ timesAt c σ → ∀ O, theta H σ O ≤ A * 288 * exp (-(K + 1) * |σ|)) : ∫ t in S, c.mass 1 t (Test.cell H 0 1) ≤ A * (288 * m) := by
    refine (setIntegral_le_of_exp_decay (B := A * 288) sum ms int (by positivity) fun t i pos => ?_).trans_eq (by ring)
    have k : t ∈ c.times 1 := by_contra fun k => by simp [Chain.mass_apply, c.measure_of_notMem 1 k] at pos
    obtain ⟨σ, o⟩ : ∃ σ, t ∈ timesAt c σ := by_contra fun no => no (off t i k (h.mass_of_not z k (not_exists.1 no) ▸ pos).ne')
    exact ⟨σ, o, (h.mass_eq o).trans_le (l t i σ o _)⟩
  refine ⟨fun early => ?_, fun σ₀ pos mem => ?_⟩
  · rw [c.upto_congr (ψ := Test.cell F 0 1) (by rw [eF, Chain.mirror_three]), ← c.before_eq_upto 1 time]
    simpa [Chain.before, F0, integral_Iic_eq_integral_Iio] using key (H := F) measurableSet_Iio
      (by simpa [F0] using (c.integrableOn_Iic 1 time (Test.cell F 0 1)).mono_set Iio_subset_Iic_self) (fun _ _ _ => absurd F0) fun t i σ k O =>
        (bound σ O).trans (by have := early t i σ k; rw [abs_of_nonpos this]; gcongr _ * exp ?_; linarith)
  have mean := pair.symm.integral_cell.trans F0
  have split := c.upto_add_mirror (c.radius 1 τ) (Test.cell G 0 1)
  rw [c.G_eq 1 τ mean, c.before_eq_upto 1 time, late, add_zero, add_right_inj, pair.symm.mirror] at split
  rw [c.mirror.upto_congr (ψ := Test.cell F 0 1) (by rw [eF, Chain.mirror_three]), split]
  refine key measurableSet_Ioi (c.integrableOn_Ioi 1 τ mean)
    (fun t i k _ => (h.lattice z k fun e => points_ne_bot mem (bot_unique ((Tube.points_mono c (le_of_lt i)).trans_eq e))).imp fun _ h => h.choose_spec.1) fun t i σ k O => ?_
  grw [pair.symm.theta_eq, bound, mul_left_comm, ← exp_add, abs_of_nonneg (pos.trans (timesAt_le mem k (le_of_lt i)).1)]; exact le_of_eq (by ring_nf)

theorem exists_lean (two : n = 2) (h : Turns c) (z : c.z = 0) (line : Chain.HasRealLine c.core) (sum : HasSum (fun σ => densityTime c σ * exp (-(K + 1) * |σ|)) m)
    (apart : ∀ ⦃σ σ'⦄, densityTime c σ ≠ 0 → densityTime c σ' ≠ 0 → |σ - σ'| < log 2 → σ = σ') : ∃ s, Splits K c s (288 * m) := by
  have sharp := c.sharp_or_blurred.resolve_right fun ⟨_, _, b⟩ => b.1.ne' z
  have key {f} := halves_le (f := f) two h z line sum
  obtain none | some := {σ | 0 ≤ σ ∧ densityTime c σ ≠ 0}.eq_empty_or_nonempty
  swap
  · obtain ⟨σ, ⟨pos, ne⟩, near⟩ := Real.lt_sInf_add_pos some (log_pos one_lt_two)
    obtain ⟨a, b, e⟩ := exists_Ico c σ
    have mem : a ∈ timesAt c σ := e ▸ left_mem_Ico.2 (nonempty_Ico.1 (e ▸ densityTime_ne_zero.1 ne))
    refine ⟨_, fun _ => sharp.scale_le (c.atomic_radius mem.2.1), fun f l o A p le => ((key l o).2 a mem.2.1 A p le).1 fun t less x k => not_lt.1 fun big => ?_,
      fun f l o A p le => ((key l o).2 a mem.2.1 A p le).2 σ pos mem⟩
    have other := densityTime_ne_zero.2 ⟨t, k⟩
    obtain rfl := apart ne other (by
      rw [abs_of_nonneg (sub_nonneg.2 (timesAt_le k mem less.le).1)]; linarith [csInf_le (s := {σ | 0 ≤ σ ∧ densityTime c σ ≠ 0}) ⟨0, fun _ => And.left⟩ ⟨big.le, other⟩])
    exact less.not_ge (e ▸ k).1
  have early {r} (a : c.Atomic r) : IsLean K c r (288 * m) := fun f l o A p le => a.radius_time (M := 1) ▸
    ((key l o).2 _ (a.time_mem 1) A p le).1 fun t _ σ k => not_lt.1 fun pos => none.subset ⟨pos.le, densityTime_ne_zero.2 ⟨t, k⟩⟩
  obtain ⟨s, top⟩ := Real.exists_isLUB (s := {r | c.Atomic r}) c.exists_atomic <| by
    obtain ⟨level, -, -, one, mean, -⟩ : (Chain.origin n).level = 1 ∧ _ ∧ _ ∧ Chain.origin n 0 = 1 ∧ (n ≠ 0 → ∫ x, Chain.origin n x = 0) ∧ _ := (Chain.exists_origin n).choose_spec
    obtain ⟨r, big⟩ := ((c.tendsto_upto_atTop_atTop (φ := (Chain.origin n).mirror) (by rw [← Test.mirror_apply_zero, Test.mirror_mirror]; simp)).eventually_gt_atTop
      ((Chain.origin n).mirror.seminorm (2 * K + 4) * (288 * m))).exists
    exact ⟨r, fun x (a : c.Atomic x) => not_lt.1 fun l => big.not_ge (early (a.mono l.le) _ (level ▸ Test.level_mirror_dvd _) ((Test.mirror_apply_zero _).trans (mean c.dim_ne_zero)) _
      (Test.seminorm_nonneg ..) fun x => le_of_abs_le ((le_div_iff₀' (by positivity)).2 ((Chain.origin n).mirror.le_seminorm _ x)))⟩
  have closed {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) (l : ∀ r, c.Atomic r → f r ≤ g r) : f s ≤ g s :=
    le_on_closure (s := {r | c.Atomic r}) l a.continuousOn b.continuousOn (top.mem_closure c.exists_atomic)
  refine ⟨s, fun M o => closed (OrderIso.continuous _) continuous_id fun _ a => sharp.scale_le a o,
    fun f l o A p le => closed (c.continuous_upto f) continuous_const fun _ a => early a f l o A p le, fun f l o A p _ => ?_⟩
  have : Nonempty {r | c.Atomic r} := nonempty_subtype.2 c.exists_atomic
  have eq := tendsto_nhds_unique (((c.continuous_upto f.mirror).tendsto s).comp (SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ top))
    (c.tendsto_upto_G_sub_tailPart (f := Subtype.val) Subtype.prop (fun r a => Filter.eventually_ge_atTop (⟨r, a⟩ : {r | c.Atomic r})) (by rw [← Test.mirror_apply_zero, Test.mirror_mirror]; simp [o]))
  have := sum.nonneg fun _ => mul_nonneg measureReal_nonneg (exp_pos _).le
  linarith [c.upto_add_mirror s f.mirror, c.mirror.upto_congr (Chain.mirror_three f) (-s), (key l o).1, mul_nonneg p this]

theorem exists_splits [HasField n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [RankOne n] [IsGauss (Fld n)] [NeZero n] (two : n = 2) (fixed : c.IsFixed) (z : IsFinite c) (K) :
    ∃ m s, HasSum (fun σ => graph c σ * exp (-((K : ℕ) + 1) * |σ|)) m ∧ Splits K (square c) s (288 * m) := by
  obtain ⟨m, sum⟩ := summable_graph (ψ := fun σ => exp (-(K + 1) * |σ|)) (C := 1) fixed fun σ => by
    rw [abs_exp, one_mul, exp_le_exp]; linarith [mul_nonneg K.cast_nonneg (abs_nonneg σ), neg_abs_le σ, abs_nonneg σ]
  have fin : IsFinite (square c) := ⟨(Chain.smul_z ..).trans z.1, by rw [GraphBandOrders.square, Chain.z, Horoball.mirror_anomaly _ two_ne_zero, absDet_squareFrame, one_mul, ← Chain.z, z.2]⟩
  refine ⟨m, exists_and_left.2 ⟨sum, ?_⟩⟩
  rw [← densityTime_square] at sum
  by_cases line : Chain.HasRealLine (square c).core
  · exact exists_lean two (turns fixed) fin.1 line sum (by rw [densityTime_square]; exact fun _ _ => FormsAsCovers.Tests.Global.graph_apart fixed)
  obtain ⟨none, other⟩ := (turns fixed).hasRealLine fin.1 line
  have o σ : densityTime (square c).mirror σ = 0 := by_contra fun k => line (Chain.hasRealLine_core _ ((Chain.inTube_mirror _).1 (inTube_of_mem (densityTime_ne_zero.1 k).some_mem)))
  exact ⟨_, (exists_lean (K := K) (m := m) two (turns_mirror fixed) fin.2 other (by simpa only [none, o] using sum) fun σ _ k => absurd (o σ) k).choose_spec.mirror⟩

theorem level_shrink {f : Test (Fin n) ℝ} {M : ℕ} (l : f.level ∣ 1) (z : M ≠ 0) : (shrink M f).level ∣ M := by
  have k := Test.hasLevel_iff.2 ⟨one_ne_zero, l⟩; have z' : (M : ℚ) ≠ 0 := mod_cast z
  have sub : 𝔸.lattice (Fin n) M ≤ 𝔸.lattice (Fin n) (1 : ℕ) := lattice_le_of_dvd (one_dvd M)
  refine (Test.hasLevel_iff.1 { ne_zero := z, support := fun {x} ne => ?_, periodic := fun {x y} e m => ?_ }).2 <;> simp only [Chain.shrink_apply z'] at *
  · simpa [smul_smul, z] using smul_mem_lattice (M : ℚ)⁻¹ (k.support ne)
  exact k.periodic (by simp [e]) (by simpa [smul_sub, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul] using nsmul_mem (sub m) M)

variable (n K) in
theorem exists_level : ∃ k, ∃ C ≥ 0, ∀ ⦃c : Chain n⦄ ⦃s B⦄, Splits K c s B → 0 ≤ B → ∀ φ : Test (Fin n) ℝ, φ 0 = 0 → c.anomaly φ.level ≤ φ.level * B → c.upto s φ ≤ φ.gauge k * (C * B) := by
  let d := 2 * K + 4
  obtain ⟨k, θ, theta, ⟨T, sum⟩, big⟩ := exists_thetas n one_ne_zero d
  obtain ⟨g, level, one⟩ : ∃ g : Test (Fin n) ℝ, g.level ∣ 1 ∧ g 0 = 1 := let ⟨F, e⟩ := (isPair_gauss (d := n)).schwartz; ⟨.cell F 0 1, by simp, by simp [e, gauss]⟩
  have decay (f : Test (Fin n) ℝ) x : |f x| ≤ f.sobolev d / (1 + ‖real x‖) ^ (2 * K + 4) :=
    (le_div_iff₀' (by positivity)).2 ((f.le_seminorm d x).trans (le_max_of_le_left (f.seminorm_le_gauge d)))
  have T0 := sum.nonneg fun _ => sobolev_nonneg ..; have g0 := sobolev_nonneg g d
  refine ⟨k + 1, T * (3 + 2 * g.sobolev d), by positivity, fun c s B ⟨scale, lean, _⟩ B0 φ zero anomaly => ?_⟩
  have M0 := φ.level_ne_zero; have M0' : (φ.level : ℚ) ≠ 0 := mod_cast M0; have M1 : (1 : ℝ) ≤ φ.level := mod_cast φ.level_pos; have S0 := φ.seminorm_nonneg k
  have lev (f : Test (Fin n) ℝ) : (f 0 • g).level ∣ 1 := (Test.level_smul_dvd ..).trans level
  have early : Early c s 1 (c.upto s g - g.sobolev d * B) := fun f l p => by
    have := lean (f 0 • g - f) (Test.level_sub_dvd (lev f) l) (by simp [one]) _ (mul_nonneg (p 0) g0) fun x =>
      (sub_le_self _ (p x)).trans ((mul_le_mul_of_nonneg_left (le_of_abs_le (decay g x)) (p 0)).trans_eq (mul_div ..))
    rw [map_sub, map_smul, smul_eq_mul] at this; linarith
  have each j : c.upto s (shrink φ.level (θ j)) - shrink φ.level (θ j) 0 * (c.upto s g - g.sobolev d * B - c.anomaly φ.level) ≤
      (θ j).sobolev d * ((3 + 2 * g.sobolev d) * (φ.level * B)) := by
    have top : θ j 0 ≤ (θ j).sobolev d := by simpa using le_of_abs_le (decay (θ j) 0)
    have θ0 := (theta j).2 0; have := θ0.trans top
    have main := lean (θ j - θ j 0 • g) (Test.level_sub_dvd (theta j).1 (lev _)) (by simp [one]) ((θ j).sobolev d + θ j 0 * g.sobolev d) (by positivity) fun x => by
      simp only [Test.sub_apply, Test.smul_apply, smul_eq_mul]; linear_combination le_of_abs_le (decay (θ j) x) + θ j 0 * (abs_le.1 (decay g x)).1
    rw [map_sub, map_smul, smul_eq_mul] at main
    grw [c.upto_shrink M0', upto_mono (theta j).2 (scale _ M0), Chain.shrink_apply M0', smul_zero]
    linear_combination main + 2 * θ j 0 * anomaly + (2 * g.sobolev d * B + 2 * φ.level * B) * top + (θ j).sobolev d * (1 + 2 * g.sobolev d) * B * M1
  let w (j : ℕ) := Finset.Ico (j * (φ.level + 1)) ((j + 1) * (φ.level + 1))
  have merge (f : ℕ → ℝ) (J) : ∑ j ∈ .range J, ∑ i ∈ w j, f i = ∑ i ∈ .range (J * (φ.level + 1)), f i := by
    induction J with
    | zero => simp
    | succ J h => rw [Finset.sum_range_succ, h, Finset.sum_range_add_sum_Ico _ (by gcongr; simp)]
  refine ((early.level M0 (scale _ M0)).le (k := k) (θ := fun j => (φ.level ^ k : ℝ) • ∑ i ∈ w j, shrink φ.level (θ i))
    (B := φ.level ^ k * (T * ((3 + 2 * g.sobolev d) * (φ.level * B)))) M0
    (fun j => ⟨(Test.level_smul_dvd ..).trans (Test.level_sum_dvd fun i _ => level_shrink (theta i).1 M0), fun x => ?_, fun x => ?_⟩) (fun J x l => ?_) (fun J => ?_) dvd_rfl zero S0
      fun x => le_of_abs_le (φ.hasLevel.le_envelope k x)).trans (by grw [Test.gauge, ← φ.seminorm_mono (k.le_add_right 1)]; exact le_of_eq (by ring)) <;>
    simp only [map_smul, map_sum, Test.smul_apply, Test.sum_apply, smul_eq_mul]
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Chain.shrink_apply M0' (θ i) x ▸ (theta i).2 _)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by rw [Chain.mirror_shrink M0', Chain.shrink_apply (inv_ne_zero M0')]; exact (theta i).3 _)
  · have real : 1 + ‖real ((φ.level : ℚ) • x)‖ ≤ φ.level * (1 + ‖real x‖) := by grw [Nat.cast_smul_eq_nsmul, map_nsmul, norm_nsmul_le]; linarith
    simp only [← Finset.mul_sum, merge, Chain.shrink_apply M0']
    grw [← big _ _ (real.trans_lt ((mul_lt_mul_of_pos_left l (by positivity)).trans_le (by
      rw [mul_add_one, pow_add]; gcongr
      exact_mod_cast φ.level.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun e => l.not_ge (by simp [e])))))))]
    by_cases m : finite x ∈ 𝔸.lattice (Fin n) (φ.level : ℚ)⁻¹
    · grw [Test.envelope, Test.envelope, indicator_of_mem m, indicator_of_mem (by simpa using smul_mem_lattice φ.level m), Pi.one_apply, Pi.one_apply, real, mul_pow]
      exact le_of_eq (by field_simp)
    rw [Test.envelope, indicator_of_notMem m, zero_mul]; exact mul_nonneg (by positivity) (Test.envelope_nonneg ..)
  simp only [mul_assoc, ← mul_sub, ← Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, merge]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => each j).trans (sum_le_hasSum _ (fun j _ => mul_nonneg (sobolev_nonneg ..) (by positivity)) (sum.mul_right _)))
    (by positivity)

theorem anomaly_le {m M : ℕ} (pos : 0 < c.zp m) (z : M ≠ 0) : c.anomaly M ≤ (M - 1) * c.zp m := by
  have mul {a b : ℕ} (z : a * b ≠ 0) : c.anomaly (a * b : ℕ) = c.anomaly a + c.anomaly b := by
    have ⟨x, y⟩ := (mul_ne_zero_iff (M₀ := ℚ)).1 (Nat.cast_mul (α := ℚ) a b ▸ Nat.cast_ne_zero.2 z)
    rw [Chain.anomaly, show shrink (a * b : ℕ) (Chain.origin n) = shrink b (shrink a (Chain.origin n)) by ext; simp [Chain.shrink_apply, x, y, mul_smul],
      c.G_shrink_of_integral y ((Chain.integral_shrink x (Chain.origin n)).trans ((Chain.exists_origin n).choose_spec.2.2.2.2.1 c.dim_ne_zero))]
    simp [Chain.shrink_apply x, Chain.anomaly]
  have off {d} (h : ¬c.leg ∣ d) : c.anomaly d ≤ 0 := max_eq_right_iff.1 (c.fibreWeight_eq_zero h)
  induction M using Nat.recOnMul with
  | zero => exact absurd rfl z
  | one => simpa using off c.leg_prime.not_dvd_one
  | mul a b x y =>
    have ⟨a0, b0⟩ := mul_ne_zero_iff.1 z
    have one {a : ℕ} (z : a ≠ 0) : (0 : ℝ) ≤ a - 1 := sub_nonneg.2 (mod_cast z.bot_lt)
    rw [mul z, Nat.cast_mul]; linarith [x a0, y b0, mul_nonneg (mul_nonneg (one a0) (one b0)) pos.le]
  | prime q prime =>
  refine le_mul_of_one_le_left pos.le (by grw [← prime.two_le]; norm_num) |>.trans' ((em' _).elim (off · |>.trans pos.le) fun h => ?_)
  obtain ⟨k, rfl⟩ := (Nat.prime_dvd_prime_iff_eq c.leg_prime prime).1 h ▸ not_imp_comm.1 c.fibreWeight_eq_zero pos.ne'
  have ne : q * k ≠ 0 := fun e => by rw [e] at pos; simp [Chain.zp, Chain.anomaly, shrink] at pos
  exact le_max_of_le_left (mul ne ▸ le_add_of_nonneg_right (c.sharp_or_blurred.elim (·.anomaly_nonneg (right_ne_zero_of_mul ne)) fun ⟨_, _, b⟩ => absurd (c.zp_eq_zero_of_z_pos b.1 _) pos.ne'))

end FormsAsCovers.Summit.Far.Boxes
