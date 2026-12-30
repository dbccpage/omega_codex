import Gln.GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.Main
import Gln.GaussianModel.FormsAsCovers.Cover.Base.Degrees
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LineHeights.SmallLineHeights

noncomputable section

namespace FormsAsCovers.Cover.Thick
open GaussianFoundations GaussianFoundations.Integers Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Close GraphMeasures Filter Topology NumberField Real

section
variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [RankOne n]

variable (n) in
theorem exists_sum_le : ∃ C ≥ 0, ∀ c : Chain n, c.IsFixed → ∀ s : Finset {σ // graph c σ ≠ 0}, ∑ h ∈ s, exp (-|h.1| / 8) ≤ C := by
  have geo := (summable_exp_nat_mul_iff (a := -1 / 16)).2 (by norm_num)
  have sum : Summable fun j : ℤ => exp 1 * exp (|(j : ℝ)| * (-1 / 16)) := .mul_left _ (.of_nat_of_neg (by simpa using geo) (by simpa using geo))
  refine ⟨_, tsum_nonneg fun _ => by positivity, fun c f s => le_trans ?_ (sum.sum_le_tsum (s.image fun h => ⌊2 * h.1⌋) fun _ _ => by positivity)⟩
  rw [Finset.sum_image fun a _ b _ e => Subtype.ext (GraphBandOrders.graph_apart f a.2 b.2 (by have := Int.abs_sub_lt_one_of_floor_eq_floor e; grind))]
  refine Finset.sum_le_sum fun h _ => ?_
  have := Int.floor_le (2 * h.1); have := Int.lt_floor_add_one (2 * h.1)
  rw [← exp_add, exp_le_exp]; grind

theorem exists_shallow {P : Type} [Divisors P] {c : P → Chain n} (k : IsChains c) (𝔭) {z z' : P → ℝ} (e : z = fun p => (c p).zFin 𝔭 * step 𝔭)
    (e' : z' = fun p => (c p).fieldMirror.zFin 𝔭 * step 𝔭) (div : IsDivisor z') (R : ℝ) : ∃ U, IsDivisor U ∧ ∀ ⦃W : ℝ → ℝ⦄ ⦃η⦄, 0 ≤ η → (∀ t, W t ≤ η * exp (-|t| / 8)) →
      ∀ p, min (min (z p) (z' p)) (band (c p) (turn n W)) ≤ exp (-R) * (z p + z' p) + η * U p := by
  obtain ⟨C, C0, sum⟩ := exists_sum_le n
  obtain ⟨N, unit, cover, -⟩ := k.exists_cover (ψ := fun σ => max (R + 1 - |σ|) 0) (by fun_prop)
    (.intro (isCompact_closedBall 0 (R + 1)) fun σ m => by simp at m ⊢; linarith)
  refine ⟨_, (div.add (((IsDivisor.of_unit unit).max .zero).const_mul (exp R))).const_mul (fdeg n * C), fun W η η0 le p => ?_⟩
  have s : 0 < step 𝔭 := GraphBandOrders.step_pos
  have a : 0 ≤ z p := e ▸ mul_nonneg ((c p).zFin_nonneg _) s.le
  have b : 0 ≤ z' p := e' ▸ mul_nonneg ((c p).fieldMirror.zFin_nonneg _) s.le
  obtain small | big := le_or_gt (min (z p) (z' p)) (exp (-R) * (z p + z' p))
  · exact min_le_of_left_le (le_add_of_le_of_nonneg small (by positivity))
  obtain ⟨x, y⟩ := lt_min_iff.1 big
  have sharp {c : Chain n} (h : 0 < c.zFin 𝔭 * step 𝔭) : c.z = 0 := c.z_nonneg.eq_or_lt'.resolve_right fun z => by simp [c.zFin_of_z_pos z 𝔭] at h
  have fin : IsFinite (c p) := ⟨sharp ((x.trans_le' (by positivity)).trans_eq (congrFun e p)),
    by simpa using sharp ((y.trans_le' (by positivity)).trans_eq (congrFun e' p))⟩
  have bound (σ) : exp σ * graph (c p) σ ≤ z' p + exp R * max (N p) 0 := by
    obtain l | eq : graph (c p) σ ≤ min (z p) (exp (-σ) * z' p) ∨ exp (-σ) * z' p = z p := e ▸ e' ▸ graph_le (k.fixed p) 𝔭 σ
    · grw [l, min_le_right, ← mul_assoc, ← exp_add]; simp; positivity
    have near : |σ| ≤ R := abs_le'.2 ⟨neg_le_neg_iff.1 (exp_le_exp.1 (le_of_not_gt fun l => by nlinarith [exp_pos (-R)])),
      neg_le.1 (exp_le_exp.1 (le_of_not_gt fun l => by rw [exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero σ)] at eq; nlinarith [exp_pos (-R)]))⟩
    refine le_add_of_nonneg_of_le b (mul_le_mul (exp_le_exp.2 (le_of_abs_le near)) (le_max_of_le_left (le_trans ?_ (cover p fin))) (graph_nonneg ..) (by positivity))
    refine (le_mul_of_one_le_right (graph_nonneg ..) (le_max_of_le_left (by linarith))).trans
      ((summable_graph (ψ := fun σ => max (R + 1 - |σ|) 0) (C := 2 * exp ((R + 1) / 2)) (k.fixed p) fun σ => ?_).le_tsum σ fun _ _ => mul_nonneg (graph_nonneg ..) (by simp))
    rw [abs_of_nonneg (le_max_right ..), mul_assoc, ← exp_add]
    exact max_le (by linarith [add_one_le_exp ((R + 1) / 2 + σ / 2), neg_abs_le σ]) (by positivity)
  refine min_le_of_right_le (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [band, ← tsum_subtype_eq_of_support_subset (f := fun σ => graph (c p) σ * turn n W σ) (s := {σ | graph (c p) σ ≠ 0}) fun _ => left_ne_zero_of_mul]
  refine tsum_le_of_sum_le' (by positivity) fun s => (Finset.sum_le_sum (g := fun σ => η * fdeg n * (z' p + exp R * max (N p) 0) * exp (-|σ.1| / 8)) fun σ _ => ?_).trans ?_
  · have := graph_nonneg (c p) σ
    grw [turn, le, abs_neg, ← bound σ]; linarith
  rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum _ (k.fixed p) s) (by positivity)).trans (by linarith)

end

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n d : ℕ} [HasField n] [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {P : Type} [Meets d P]
  {E : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z} {x : P → Pair n × (ℕ → ℝ)} {A : Set (Fibre R (base n))} {𝒯 : AddSubmonoid (flow Γ → ℝ)}
  {D : Period.Base ((boxes (n := base n) R Γ).only A) (total P) 𝒯}

theorem hasClasses (h : IsTrue E x D) (k : IsChains fun p => (x p).1.det) (unit : ∀ χ, (fun p => Over.extra (x p).2 χ) ∈ units P) :
    HasClasses D fun p => (x p).1.det.mirror.z := by
  have o := h.orders
  have fast := Plain.leg_convex k.fixed fun b => Set.mem_of_eq_of_mem (funext fun p => (val_anomalyExponent (x p).1.det b).symm) (k.unit (anomalyExponent b).val)
  have slow := Plain.leg_convex (k.fixed · |>.isFixed_fieldMirror) fun b =>
    Set.mem_of_eq_of_mem (funext fun p => (val_fmirror_anomalyExponent (x p).1.det b).symm) (k.unit (anomalyExponent b).exponentFieldMirror.val)
  have sharp {c : Chain (base n)} {𝔭} (h : 0 < c.zFin 𝔭 * step 𝔭) : c.z = 0 := c.z_nonneg.eq_or_lt'.resolve_right fun z => by simp [c.zFin_of_z_pos z 𝔭] at h
  have first {𝔭 p} (l : 0 < D.z 𝔭 p) : (x p).1.det.z = 0 := sharp (l.trans_eq congr($(o.legs.1) 𝔭 p))
  have second {𝔭 p} (l : 0 < D.z' 𝔭 p) : (x p).1.det.fieldMirror.z = 0 := sharp (l.trans_eq congr($(o.legs.2) 𝔭 p))
  have convex (J) : IsConvex (D.fibre J) := show _ ∈ (total P).Convex by simpa using (D.fibre_class J 1).1
  have f0 : (0 : ℝ) < fdeg (base n) := Nat.cast_pos.2 (fieldDegree_pos ..)
  have same (J) : cl (D.fibre J) = cl D.fast := by
    obtain ⟨-, χ, -, e⟩ := h.fibre J
    rw [← sub_eq_zero, ← map_sub]
    refine Meets.cl_unit (((units P).smul_mem_iff (mul_pos f0 J.1.pos).ne').1 (Set.mem_of_eq_of_mem (funext fun p => ?_) (unit χ)))
    rw [smul_sub, Pi.sub_apply]; erw [e p]
    simp [Triple.deg₁, Triple.deg₂, o.fast]; field_simp; ring
  have square (J) : cl (D.fibre J) * cl (D.fibre J) = 0 := by
    nth_rw 2 [same]
    exact cl_mul_cl (convex J).isDivisor (IsConvex.isDivisor (D.fibre_class J 0).convex) fun p => (D.fibre_nonneg J p).eq_or_lt.imp Eq.symm fun l => by
      simp [o.fast, first (D.z_pos l)]
  have flat {S : Set P} {z t : P → ℝ} {s : ℝ} (l : z - t ∈ units P ∧ (fun p => z p * s) ∈ (total P).Convex) (e : ∀ p ∈ S, t p = 0) :
      IsConvex (fun p => z p * s) ∧ (total P).FlatOn S fun p => z p * s :=
    ⟨l.2, ⟨_, l.2, fun _ _ => rfl⟩, _, Divisors.unit_mem ((units P).smul_mem (-s) l.1), fun p m => by simp [e p m, mul_comm]⟩
  refine ⟨square, fun 𝔭 => ?_, fun J θ m pos => deg_of_between (convex J) (D.fibre_nonneg J) (same J) (square J) (isDivisor (D.theta_div m pos).1) fun s sign ε e => ?_,
    h.integrable, h.tendsto_mass, fun 𝔭 y nef => ?_⟩
  · rintro _ (rfl | rfl)
    · rw [o.legs.1]; exact flat ((fast 𝔭).imp_right And.left) fun p l => by simp [first (lt_min_iff.1 l).1]
    · rw [o.legs.2]; exact flat ((slow 𝔭).imp_right And.left) fun p l => by simp only [second (lt_min_iff.1 l).2, zero_div]
  · obtain ⟨u, mem, a, near, le⟩ := h.exists_unit unit (D.thetas.smul_mem s m) e
    have div : IsDivisor fun p => (x p).1.det.mirror.z := by
      simpa [mul_div_cancel₀, Module.finrank_pos.ne'] using (IsConvex.isDivisor (slow J.1.prime).2.2).const_mul (Module.finrank ℚ (Fld (base n)))
    refine ⟨_, s * a, 0, ((IsDivisor.of_unit mem).add (div.const_mul a)).const_mul s, by simp [cl_mul, cl_add, Meets.cl_unit mem, mul_smul], ?_, fun p l => ?_⟩
    · replace near : |a - s * Rules.mass θ| ≤ ε := (congrArg (|a - ·|) (MeasureTheory.integral_const_mul s θ)).ge.trans near
      clear * - near sign; grind
    · rw [o.theta m pos (first (D.z_pos l))]
      rcases sign with rfl | rfl <;> simpa [add_comm] using le p (first (D.z_pos l))
  have v (j) := D.theta_div (D.slack_mem j).1 (D.slack_mem j).2
  have div (j) := isDivisor (Tests.Space.inf_div (D.special_div 𝔭) (v j).1)
  obtain ⟨a, b⟩ := (D.legs_div 𝔭).imp isDivisor isDivisor
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun j => l.trans_le (nef.nonneg (div j) (le_inf (le_inf_iff.2 (D.legs_nonneg 𝔭)) (v j).2.1)), fun ε e => ?_⟩
  obtain ⟨r, far⟩ := ((tendsto_exp_neg_atTop_nhds_zero.mul_const (Meets.deg (cl (fun p => D.z 𝔭 p + D.z' 𝔭 p) * y))).eventually_lt_const (u := ε / 4) (by simpa)).exists
  obtain ⟨U, u, le⟩ := exists_shallow k 𝔭 (congrFun o.legs.1 𝔭) (congrFun o.legs.2 𝔭) b r
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Meets.deg (cl U * y))).eventually_lt_const (u := ε / 4) (by simpa)] with j small
  obtain ⟨W, late, eq, w⟩ := h.slack j
  refine (nef.mono (div j) ((((a.add b).const_mul (exp (-r))).add (u.const_mul (1 / (j + 1)))).const_mul 2) fun p => ?_).trans_lt ?_
  · grw [← le (by positivity) w p, mul_min_of_nonneg _ _ zero_le_two, ← (h.obeys.lifts p).plain late]
    rw [show 2 * D.order p (W ∘ (flow Γ).pos) = D.order p (D.slack j) by rw [eq, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]]
    have := (v j).2.2 𝔭 p; have := D.order_nonneg (D.slack_mem j).1 (D.slack_mem j).2 p
    have : 0 ≤ D.z 𝔭 p := (D.legs_nonneg 𝔭).1 p; have : 0 ≤ D.z' 𝔭 p := (D.legs_nonneg 𝔭).2 p
    simp only [Period.Base.special, Pi.inf_apply]; rename_i a b c; clear * - a b c this; grind
  · rw [cl_mul, cl_add, cl_mul, cl_mul]; simp only [smul_mul_assoc, add_mul, map_add, map_smul, smul_eq_mul]; linarith

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem poles_two {m : ℕ} [HasField m] {c : Chain m} (f : c.IsFixed) : max (-c.fieldAnomaly (JointVariety.two m)) 0 = log 2 * c.z := by
  have two : (JointVariety.two m).1 = (2 : ℕ) := by simp [JointVariety.two]
  obtain z | z := c.z_nonneg.eq_or_lt
  · rw [f.fieldAnomaly_of_sharp z.symm, ← z, neg_neg, mul_zero, two]
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (c.zFin_nonneg _) (log_nonpos (by positivity) (by simpa only [map_natCast, FinitePlace.mk_apply] using FinitePlace.norm_le_one (Fld m) c.prime (2 : ℕ))))
  · rw [f.fieldAnomaly_of_z_pos z, two, InfinitePlace.map_natCast, neg_neg, mul_comm]; exact max_eq_left (by positivity)

theorem exists_pos {Q : Type} [Meets (2 * frank n - 1) Q] {x : Q → _} {𝓖 𝓗 𝓒 f S} {J : Over.Total (L := L) (n := n) 𝓖 𝓗 𝓒 f} (r : Over.Realises x J.numbers S) :
    ∃ g : Q → ℝ, IsConvex g ∧ 0 < Meets.deg (cl (fun p => (x p).1.det.z) * cl (fun p => (x p).1.det.mirror.z) * cl g ^ (2 * frank n - 1 - 1)) := by
  obtain ⟨Δ, poly, -, pos⟩ := Blur.Lines.exists_pos 𝓖 (m := 2 * frank n - 1 - 1) (by have := NeZero.pos (frank n); omega)
  obtain ⟨c, c0, eq⟩ := J.restrict
  let e := -(AddMonoidHom.inl (Joint n) (ℕ →₀ ℝ)).comp (.inl ..)
  let F := Fin.cons (α := fun _ => _) (Toric.seg (anomalyExponent (JointVariety.two n))) (Fin.cons (Toric.seg (anomalyExponent (JointVariety.two n)).exponentFieldMirror) fun _ : Fin (2 * frank n - 1 - 1) => Δ)
  have shape : ∀ i, IsPolytope (F i) := Fin.cases (Toric.isPolytope_seg _) (Fin.cases (Toric.isPolytope_seg _) fun _ => poly)
  have key := r.computes fun i => ((shape i).comp e).toric
  simp only [← Chow.map_of e (shape _).toric, ← map_prod] at key
  replace key := (mul_pos c0 pos).trans_eq (.trans (by simp [F, Fin.prod_univ_succ]) (key.trans (DFunLike.congr_fun eq _)).symm)
  have a (p) : Toric.seg (anomalyExponent (JointVariety.two n)) ((Over.val (x p)).comp e) = log 2 * (x p).1.det.z := by
    rw [← poles_two (r.dets.fixed p)]; erw [(x p).1.first (JointVariety.two n)]; rw [← val_anomalyExponent]; simp [Toric.seg, e, Over.val, Pair.val]
  have b (p) : Toric.seg (anomalyExponent (JointVariety.two n)).exponentFieldMirror ((Over.val (x p)).comp e) = log 2 * (x p).1.det.mirror.z := by
    rw [← Chain.fieldMirror_z, ← poles_two (r.dets.fixed p).isFixed_fieldMirror]; erw [(x p).1.second (JointVariety.two n)]
    rw [← val_fmirror_anomalyExponent]; simp [Toric.seg, e, Over.val, Pair.val]
  refine ⟨fun p => Δ ((Over.val (x p)).comp e), ?_, by simpa [F, Fin.prod_univ_succ, a, b, cl_mul, mul_assoc, log_pos] using key⟩
  obtain ⟨s, h, rfl⟩ := poly
  exact .sup' h (f := fun φ p => Over.val (x p) (e φ)) fun φ _ => .of_unit ((r.mem_units _).2 ⟨_, rfl⟩)

end FormsAsCovers.Cover.Thick
