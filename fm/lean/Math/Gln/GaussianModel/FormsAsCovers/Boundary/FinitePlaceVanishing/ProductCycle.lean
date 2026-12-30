import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.LocalChart
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.CoordinatesFlat

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.𝔸 Grand.Chain Grand.Limit Set Filter Topology Half NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global Support
open FormsAsCovers.Tube hiding fibre
open scoped Matrix Matrix.Norms.Operator
variable {n M N : ℕ} {P κ : Type} [Fintype κ] {S : Support P n} {u e : P → ℝ} {𝓕 : Filter P}

theorem Slight.prod {a b : κ → P → ℝ} {B : κ → ℝ} (x : ∀ i p, |a i p| ≤ B i) (y : ∀ i p, |b i p| ≤ B i) (h : ∀ i, Slight S 𝓕 fun p => (a i p - b i p) * e p)
    (s : Finset κ) : Slight S 𝓕 fun p => (∏ i ∈ s, a i p - ∏ i ∈ s, b i p) * e p := by
  induction s using Finset.cons_induction with
  | empty => exact .of_small (by simpa using! Small.zero)
  | cons i s _ ih =>
    refine ih.of_le (max (B i) (∏ i ∈ s, B i)) (h i) (.of_forall fun p => ?_)
    rw [Finset.prod_cons, Finset.prod_cons, mul_add]
    refine le_of_eq_of_le (congrArg _ (by ring)) ((abs_add_le ..).trans (add_le_add (norm_mul_le_of_le (α := ℝ) (le_max_of_le_left (x i p)) le_rfl)
      (norm_mul_le_of_le (α := ℝ) (a₁ := ∏ i ∈ s, b i p) (le_max_of_le_right ?_) le_rfl)))
    rw [norm_prod]; gcongr; exact y ..

theorem exists_le_all {Z : κ → P → ℝ} (s : ∀ i, Small S.chain (Z i)) : ∃ W, Small S.chain W ∧ ∀ p i, |Z i p| ≤ W p :=
  (Slight.sum (𝓕 := ⊤) fun i => .of_small (s i)).imp fun _ => .imp_right eventually_top.1

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {U : Set (GL (Fin n) ℝ)} {h y : Global.Frame n} [Divisors P]
  {π : Patch (allPlaces P) (frank n) (Flat.Label n)} {τ : P → ℝ → ℝ} {δ ε w : ℝ}

variable (N S U h π) in
def Inner (y : Global.Frame n) : Prop := y ∈ frames n ∧ ∀ᶠ g in 𝓝 1, h.1⁻¹ * (y.1 * g) ∈ U ∧ ∀ p, Stays (sight (S.chain p) (y * (g, 1))) →
  Accurate (sight (S.chain p) (y * (g, 1))) N → (S.chain p).zp N < duration (sight (S.chain p) (y * (g, 1))) →
  basis h π p = y.1 * g ∧ π.e p = duration (sight (S.chain p) (y * (g, 1))) - (S.chain p).zp N

variable (N S h π) in
def InCore (g : P → ℝ) : Prop := ∀ᶠ p in deep S π.e, g p ≠ 0 → duration (tube S h π p) = π.e p + (S.chain p).zp N

theorem eventually_frames (m : y ∈ frames n) : ∀ᶠ g in 𝓝 1, ∀ c : Chain n, c.IsFixed → Stays (sight c (y * (g, 1))) → y * (g, 1) ∈ frames n := by
  filter_upwards [((show Continuous fun g : GL (Fin n) ℝ => columns g.1 by unfold columns; fun_prop).tendsto' 1 _ columns_one).eventually Flat.eventually_linear] with g h c f s
  have := h c f _ m (by rwa [view_toGL, seen_eq, frame_columns, look_look])
  rw [Flat.frameOf, frame_columns] at this
  exact mul_mem m this

namespace Chart
variable (C : Chart N S U h π τ δ ε w) (inn : Inner N S U h π y)
include C inn

theorem exists_tube {V} (o : V ∈ 𝓝 (1 : GL (Fin n) ℝ)) : ∃ O : _ → Set _, (∀ i, O i ∈ 𝓝 (dual y i)) ∧ ∀ {χ : _ → Test (Fin n) ℝ} {e : P → ℝ},
    (∀ i x, χ i x ≠ 0 → x ∈ O i ∩ room h i) → (∀ i, e ≤ mirrorHalf S.chain w (χ i)) → (∃ B ≥ 0, ∃ Z, Small S.chain Z ∧ ∀ p, e p ≤ B * π.e p + Z p) ∧
    ∀ᶠ p in deep S e, y.1⁻¹ * basis h π p ∈ V ∧ duration (tube S h π p) = π.e p + (S.chain p).zp N := by
  obtain ⟨M, ne, near⟩ := C.narrow.exists_tube C.pos inn.1 C.level (inter_mem (inter_mem o (eventually_frames inn.1)) inn.2) fun _ m => m.2.1
  rw [nhds_pi] at near
  obtain ⟨_, -, O, nhd, near⟩ := Filter.mem_pi.1 near
  refine ⟨O, nhd, fun {χ e} sub le => ?_⟩
  have hn := Half.dim_ne_zero S.chain
  obtain ⟨D, pD, dens⟩ := C.nearlyFixesDualBasis₂.density h
  choose K _ cut using fun i => exists_near_cut hn C.pos (χ i)
  obtain ⟨B, pB, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => (eventually_ge_atTop (K i)).and (eventually_ge_atTop ((χ i).seminorm 0)))).exists
  let Z (p) := 2 * B * (S.chain p).mirror.zp M + 2 * B * D * (S.chain p).zp N
  have small : Small S.chain Z := ((small_primeOrder ne).2.smul _).add ((small_primeOrder C.level).1.smul _)
  have z (p) : 0 ≤ 2 * B * (S.chain p).mirror.zp M ∧ 0 ≤ 2 * B * D * (S.chain p).zp N := by constructor <;> exact mul_nonneg (by positivity) (fibreWeight_nonneg ..)
  suffices ∀ p, Z p < e p → e p ≤ 2 * B * D * π.e p + Z p ∧ y.1⁻¹ * basis h π p ∈ V ∧ duration (tube S h π p) = π.e p + (S.chain p).zp N from
    ⟨⟨2 * B * D, by positivity, Z, small, fun p => (lt_or_ge (Z p) (e p)).elim (this p · |>.1)
      (le_add_of_nonneg_of_le (mul_nonneg (by positivity) (π.isLabel.nonneg p)))⟩, (deep_gt small).mono (this · · |>.2)⟩
  intro p (lt : _ + _ < _)
  obtain ⟨t, eq⟩ : ∃ t, e p = 2 * B * t := ⟨e p / (2 * B), by field_simp⟩
  have early : (S.chain p).mirror.zp M < t := by nlinarith [(z p).2]
  have pt := (fibreWeight_nonneg ..).trans_lt early
  obtain ⟨s, A, time⟩ := (S.chain p).fieldMirror.exists_time (cut_times hn C.pos (sub_lt_self _ pt))
  have low (i) : B * t ≤ (S.chain p).fieldMirror.upto s (χ i) := by
    have := le_of_abs_le (cut i (isGauged C.leg.units p) (C.sharp p) A (by linarith))
    rw [time] at this
    nlinarith [(big i).1, show e p ≤ half (S.chain p).fieldMirror w (χ i) from le i p]
  have (i : Fin (frank n)) : ∃ x ∈ (S.chain p).fieldMirror.fwd.stab s, χ i x ≠ 0 := by
    by_contra! no
    refine ((mul_pos pB pt).trans_le (low i)).ne' ((upto_of_zero _ (no 0 (zero_mem _)) s).trans (MeasureTheory.integral_eq_zero_of_ae ?_))
    exact (A.radius_time 1 ▸ ae_early (C.sharp p) (A.time_mem 1)).mono fun x m => no x (A.group_time 1 ▸ m)
  choose x old nz using this
  obtain ⟨g, ⟨⟨mV, lin⟩, mU, core⟩, st, acc, up⟩ := near (a := x) (fun i _ => (sub i _ (nz i)).1) (C.fixed p) (C.sharp p) A (by linarith) old
  have dur (i) : B * t ≤ B * (D * (duration (sight (S.chain p) (y * (g, 1))) + right (sight (S.chain p) (y * (g, 1))) i)) := by
    have : 0 ≤ duration _ + right _ i := add_nonneg st.duration_pos.le (st.mirror.age_nonneg _)
    have := density_pos (y.1 * g)
    grw [low i, le_of_abs_le (up (C.nearlyFixesDualBasis₂.beside (y := y * (g, 1)) mU (sub i · · |>.2))), (big i).2, (dens _ mU).1]
  have dur : B * t ≤ B * (D * duration (sight (S.chain p) (y * (g, 1)))) := by
    obtain ⟨i, zero⟩ := exists_right st (C.fixed p) (lin _ (C.fixed p) st)
    simpa only [zero, add_zero] using dur i
  have long : (S.chain p).zp N < duration (sight (S.chain p) (y * (g, 1))) := lt_of_mul_lt_mul_left (a := B * D) (by linarith [(z p).1]) (by positivity)
  obtain ⟨b, val⟩ := core p st (acc long) long
  exact ⟨by rw [val]; dsimp only [Z]; linarith [(z p).1], by simpa [b], by rw [val, sub_add_cancel]; exact (same_real st b).2.1⟩

omit inn in
theorem exists_flat (y : Global.Frame n) : ∃ V ∈ 𝓝 (1 : GL (Fin n) ℝ), ∀ i j, Flat.FlatAt {p | y.1⁻¹ * basis h π p ∈ V ∧ 0 < π.piece i j p}
    fun p => duration (tube S h π p) + π.a i p + π.b j p := by
  have units := isUnits_look (isUnits_view ⟨C.units.1, C.units.2⟩ 1) y
  obtain ⟨r, flat, pos⟩ := ((eventually_all.2 fun i => eventually_all.2 fun j =>
    units.flat_link (t := (Tube.coords n).vec (Pi.single i 1)) (by simp) (cov_ne j)).and self_mem_nhdsWithin).exists
  refine ⟨_, (show Continuous fun g : GL (Fin n) ℝ => columns g.1 by unfold columns; fun_prop).tendsto' 1 _ columns_one (Metric.closedBall_mem_nhds _ pos), fun i j => ?_⟩
  have (p) (q : 0 < π.piece i j p) : let c := Flat.seen (sight (S.chain p) y) (columns (y.1⁻¹ * basis h π p).1)
      Stays c ∧ duration c = duration (tube S h π p) ∧ left c i = π.a i p ∧ right c j = π.b j p ∧ π.a i p + π.b j p ≤ 2 * duration (tube S h π p) := by
    have z := q.trans_le (π.piece_le i j p)
    obtain ⟨s, d, l, r⟩ := same_real (y := y * (y.1⁻¹ * basis h π p, 1)) (C.stays z) (mul_inv_cancel_left ..)
    simp only [seen_eq, frame_columns, look_look]
    have a := C.a z i
    have b := C.b z j
    have := C.le_duration z
    rw [π.piece_pos] at q
    exact ⟨s, d, (l i).trans (by grind), (r j).trans (by grind), by linarith⟩
  refine (flat i j _ (fun p => columns (y.1⁻¹ * basis h π p).1) ⟨And.left, fun m => (this _ m.2).1⟩ 2 fun p m => ?_).congr fun p m => ?_ <;>
    obtain ⟨-, d, l, r, le⟩ := this p m.2 <;> simp only [left, right, cov, sight] at d l r le ⊢ <;> linarith

variable {E : Type*} [Values E] (I : Degree S E) (V : S.Proper {π.e}) (σ : κ ≃ Fin (frank n))

omit inn in
variable (S h π) in
abbrev _root_.FormsAsCovers.Boundary.FinitePlaceVanishing.atPlace (M : ℕ) (f : (κ → Fin n → 𝔸) → ℝ) (p : P) : ℝ := f (dual (frameAt S h π M p) ∘ σ)

omit inn in
include V in
theorem product_eq {g χ : κ → Test (Fin n) ℝ} {a : κ → P → ℝ} {Q : Multiset (P → ℝ)} {B : ℝ} {Z : P → ℝ} (ba : ∀ i p, |a i p| ≤ (g i).seminorm 0)
    (mul : ∀ i, Small S.chain fun p => mirrorHalf S.chain w (g i) p - a i p * mirrorHalf S.chain w (χ i) p)
    (hχ : ∀ i, Slight S (deep S π.e) fun p => mirrorHalf S.chain w (χ i) p -
      χ i (dual (frameAt S h π M p) (σ i)) * (density (basis h π p) * (duration (tube S h π p) + right (tube S h π p) (σ i))))
    (hg : ∀ i, Slight S (deep S π.e) fun p => mirrorHalf S.chain w (g i) p -
      g i (dual (frameAt S h π M p) (σ i)) * (density (basis h π p) * (duration (tube S h π p) + right (tube S h π p) (σ i))))
    (one : ∀ i x, g i x ≠ 0 → χ i x = 1) (least : S.IsDiv e ∧ 0 ≤ e ∧ (∀ i p, e p ≤ mirrorHalf S.chain w (χ i) p) ∧ ∀ p, ∃ i, e p = mirrorHalf S.chain w (χ i) p)
    (pB : 0 ≤ B) (sZ : Small S.chain Z) (up : ∀ p, e p ≤ B * π.e p + Z p) (inside : ∀ᶠ p in deep S e, duration (tube S h π p) = π.e p + (S.chain p).zp N)
    (add : atPlace S h π σ M (tensor g) ∈ FinitePlaceVanishing.addressed S π) (dQ : ∀ q ∈ Q, S.IsDiv q)
    (link : ∀ {u : P → ℝ} (x : _ × _), deep S |u| ≤ deep S e → (∀ᶠ p in deep S |u|, 0 < π.piece x.1 x.2 p) → Half.FlatOn S u (π.e + π.b x.2 + π.a x.1))
    (cl : ∀ {u : P → ℝ}, S.Proper {u} → ∀ R : ClassesOn I {u}, (∃ B Y, Small S.chain Y ∧ ∀ i p, |u p| ≤ B * |mirrorHalf S.chain w (g i) p| + Y p) →
      let X := fun p => cutTime (S.chain p).fieldMirror w
      (∀ i {m}, (∀ y ∈ m, S.IsDiv y) → I.deg ((X - mirrorHalf S.chain w (χ i)) ::ₘ u ::ₘ m) = 0) ∧
      (Q.map R.cl).prod = ∑ a ∈ .range (frank n), R.cl X ^ a * (R.cl X - R.cl e) ^ (frank n - 1 - a)) :
    InCore N S h π (atPlace S h π σ M (tensor g)) ∧
    I.deg (((fun p => ∏ i, a i p) * e) ::ₘ (Q + 0)) = (-1 : ℝ) ^ (frank n - 1) • cycle I π (onPatch h π density ^ frank n * atPlace S h π σ M (tensor g)) := by
  classical
  obtain ⟨de, oe, le, hit⟩ := least
  obtain ⟨D, pD, dens⟩ := C.nearlyFixesDualBasis₂.density h
  have lab : onPatch h π density ∈ FinitePlaceVanishing.labelled π := C.labelled_density fun _ _ => contDiffAt_id
  have down := le_deep pB le_rfl sZ (.of_forall up)
  set F := atPlace S h π σ M (tensor g)
  set d := onPatch h π density
  let 𝓖 := deep S π.e ⊓ 𝓟 {p | F p ≠ 0}
  have pos : ∀ᶠ p in 𝓖, 0 < π.e p := (deep_gt .zero).filter_mono inf_le_left
  have val {p} (q : 0 < π.e p) : d p = density (basis h π p) := by simp [d, onPatch, q]
  obtain ⟨Y, sY, near⟩ := Slight.sum hχ
  replace near : ∀ᶠ p in 𝓖, ∀ i, |mirrorHalf S.chain w (χ i) p - d p * (duration (tube S h π p) + right (tube S h π p) (σ i))| ≤ Y p :=
    eventually_inf_principal.2 <| (near.and (deep_gt .zero)).mono fun p l ne i => by
      simpa only [one i (dual (frameAt S h π M p) (σ i)) (Finset.prod_ne_zero_iff.1 ne i (by simp)), one_mul, val l.2] using l.1 i
  have min : ∀ᶠ p in 𝓖, |e p - d p * duration (tube S h π p)| ≤ Y p := by
    filter_upwards [near, pos] with p l q
    obtain ⟨i, z⟩ := exists_right (C.stays q) (C.fixed p) (mul_mem C.mem (C.linear q) : move h (π.label p) ∈ frames n)
    obtain ⟨j, eq⟩ := hit p
    have x := le_of_abs_le (l (σ.symm i))
    rw [σ.apply_symm_apply, show right (tube S h π p) i = 0 from z] at x
    have : 0 ≤ d p * right (tube S h π p) (σ j) := mul_nonneg (val q ▸ density_pos _).le ((C.stays q).mirror.age_nonneg _)
    exact abs_le.2 ⟨by linarith [neg_le_of_abs_le (l j)], by linarith [le (σ.symm i) p]⟩
  have into : 𝓖 ≤ deep S e := le_deep pD.le inf_le_left (sY.smul D) <| by
    filter_upwards [min, pos] with p l q
    change _ ≤ _ + D * Y p
    nlinarith [neg_le_of_abs_le l, val q ▸ (dens _ (C.basis_mem q)).2, C.le_duration q]
  refine ⟨eventually_inf_principal.1 (into inside), ?_⟩
  have zN : Slight S 𝓖 _ := .of_small (small_mul lab.1.choose_spec (small_primeOrder C.level).1)
  have ze : Slight S 𝓖 (e - d * π.e) := zN.of_le 1 ⟨Y, sY, min⟩ ((inside.filter_mono into).mono fun p k => by simp only [k, Pi.sub_apply, Pi.mul_apply]; grind)
  have labels := Slight.prod (S := S) (𝓕 := deep S e) (e := e) (b := fun i p => g i (dual (frameAt S h π M p) (σ i))) ba (fun i _ => (g i).norm_le_seminorm 0 _) (fun i => by
    have x := ((hχ i).mono down).of_le (g := fun p => g i (dual (frameAt S h π M p) (σ i)) * _) ((g i).seminorm 0) (.of_small .zero)
      (.of_forall fun p => norm_mul_le_of_le (α := ℝ) ((g i).norm_le_seminorm 0 _) (le_add_of_nonneg_right (abs_nonneg _)))
    refine (x.of_le (g := fun p => g i (dual (frameAt S h π M p) (σ i)) * mirrorHalf S.chain w (χ i) p - mirrorHalf S.chain w (g i) p) 1 ((hg i).mono down)
      (.of_forall fun p => ?_)).of_le 1 (.of_small (mul i)) (.of_forall fun p => ?_) <;> rw [one_mul]
    · refine le_of_eq_of_le (congrArg _ ?_) (abs_sub ..)
      by_cases z : g i (dual (frameAt S h π M p) (σ i)) = 0
      exacts [by simp [z], by rw [one i _ z]; ring]
    refine le_trans ?_ (abs_add_le ..)
    rw [sub_add_sub_cancel, ← sub_mul, abs_mul, abs_mul, abs_sub_comm]; gcongr _ * ?_; exact abs_le_abs_of_nonneg (oe p) (le i p)) .univ
  obtain ⟨K, bF⟩ := add.1
  obtain ⟨K', bd⟩ := lab.1
  have pa (s : Finset κ) (p) : |∏ i ∈ s, a i p| ≤ |∏ i ∈ s, (g i).seminorm 0| := le_trans (by rw [Finset.abs_prod]; gcongr; exact ba ..) (le_abs_self _)
  have s₁ := labels.small (C := |∏ i, (g i).seminorm 0| + |K|) (by positivity) .zero fun p =>
    (norm_mul_le_of_le (α := ℝ) ((abs_sub ..).trans (add_le_add (pa ..) ((bF p).trans (le_abs_self K)))) (abs_of_nonneg (oe p)).le).trans (by simp)
  have s₂ : Small S.chain (F * (e - d * π.e)) := by
    obtain ⟨W, s, k⟩ := ze
    refine Slight.small (e := π.e) (C := |K| * (B + |K'|)) ⟨_, s.abs.smul |K|, (eventually_inf_principal.1 k).mono fun p k => ?_⟩ (by positivity) (sZ.smul |K|) fun p => ?_
    · by_cases z : F p = 0
      exacts [by simp [z]; positivity, norm_mul_le_of_le (α := ℝ) ((bF p).trans (le_abs_self K)) ((k z).trans (le_abs_self _))]
    exact (norm_mul_le_of_le (α := ℝ) ((bF p).trans (le_abs_self K)) ((abs_sub ..).trans (add_le_add ((abs_of_nonneg (oe p)).trans_le (up p))
      (norm_mul_le_of_le (α := ℝ) ((bd p).trans (le_abs_self K')) (abs_of_nonneg (π.isLabel.nonneg p)).le)))).trans_eq (by simp; ring)
  have small : Small S.chain ((fun p => ∏ i, a i p) * e - d * F * π.e) := (s₁.add s₂).congr fun p => by
    change (_ - F p) * _ + _ = _
    simp only [Pi.mul_apply, Pi.sub_apply]; ring
  have on := tame_of_addressed (mul_mem (addressed_of_labelled lab) add)
  have sum (s : Finset _) : IsBoundedDivisor S π (∑ x ∈ s, d * F * part π x) ∧ I.deg ((∑ x ∈ s, d * F * part π x) ::ₘ Q) = ∑ x ∈ s, I.deg ((d * F * part π x) ::ₘ Q) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨.of_le (zero_mem _) le_rfl π.isLabel.nonneg, I.null (Multiset.forall_mem_cons.2 ⟨.zero, dQ⟩) (null_of_small .zero (by simp))⟩
    | cons x s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih.2]; exact ⟨(on x).add ih.1, I.add ((on x).proper V dQ) (ih.1.proper V dQ)⟩
  replace sum := sum .univ
  rw [← Finset.mul_sum, sum_part] at sum
  rw [add_zero, deg_small I (sum.1.proper V dQ) small, sum.2, cycle, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have P' : S.Proper {d * F * part π x} := (on x).proper (l := 0) V (by simp)
  have nz : ∀ᶠ p in deep S |d * F * part π x|, F p ≠ 0 ∧ 0 < π.piece x.1 x.2 p := (deep_gt .zero).mono fun p (q : 0 < |d p * F p * part π x p|) =>
    ⟨fun z => by simp [z] at q, ((part_nonneg x p).lt_of_ne' (right_ne_zero_of_mul (abs_pos.1 q))).trans_le ((part_le x p).trans inf_le_right)⟩
  have here : deep S |d * F * part π x| ≤ 𝓖 := have ⟨_, c, b⟩ := (on x).2
    le_inf (le_deep c le_rfl .zero (.of_forall fun p => (b p).trans (by simp))) (le_principal_iff.2 (nz.mono fun _ => And.left))
  obtain ⟨R⟩ : Nonempty (ClassesOn I {d * F * part π x}) := inferInstance
  obtain ⟨same, eq⟩ := cl P' R <| by
    obtain ⟨W, sW, b⟩ := exists_le_all mul
    obtain ⟨L, big⟩ := Finite.exists_le fun i => |∏ i ∈ .erase .univ i, (g i).seminorm 0|
    refine ⟨L, _, (sW.smul L).add small.abs, fun i p => ?_⟩
    have k : |(∏ i, a i p) * e p| ≤ L * (|mirrorHalf S.chain w (g i) p| + W p) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      refine norm_mul_le_of_le (α := ℝ) ((pa ..).trans (big i)) (le_trans ?_ ((norm_le_insert (E := ℝ) ..).trans (add_le_add_right (b p i) _)))
      rw [norm_mul, norm_mul]; gcongr _ * ?_; exact abs_le_abs_of_nonneg (oe p) (le i p)
    have l : |d p * F p * part π x p| ≤ |d p * F p * π.e p| := by
      rw [abs_mul, abs_mul _ (π.e p)]; gcongr _ * ?_; exact abs_le_abs_of_nonneg (part_nonneg x p) ((part_le x p).trans inf_le_left)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.abs_apply, Pi.sub_apply, smul_eq_mul]; grind
  rw [show d ^ frank n * F * part π x = d ^ (frank n - 1) * (d * F * part π x) by rw [← pow_sub_one_mul (HasField.fieldRank_pos n).ne']; ring,
    ← theta_mirror I V (on x) lab C.leg.isDiv_cutTime de (C.leg.isDiv _) (same (σ.symm x.2)) (ze.mono here).null (Slight.null ?_)
      (link x (here.trans into) (nz.mono fun _ => And.right)), ← Multiset.singleton_add, Multiset.add_comm, ← R.num_prod dQ, eq, map_sum]
  · refine Finset.sum_congr rfl fun a _ => .trans (by simp [R.cl_sub P' C.leg.isDiv_cutTime de]) (R.num_prod fun u x => ?_)
    obtain x | x := Multiset.mem_add.1 x <;> rw [Multiset.eq_of_mem_replicate x]
    exacts [C.leg.isDiv_cutTime, C.leg.isDiv_cutTime.sub de]
  refine (zN.mono here).of_le 1 ⟨Y, sY, here (near.mono fun _ k => k (σ.symm x.2))⟩ ?_
  filter_upwards [nz, here pos, here (into inside)] with p nz q (k : _ = _)
  have b : π.b x.2 p = right (tube S h π p) x.2 := by have := C.b q x.2; have := (π.piece_pos.1 nz.2).2; grind
  simp only [σ.apply_symm_apply, ← b, k, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; grind

include V in
theorem product : dual y ∘ σ ∈ domain S (fun p => (S.chain p).fieldMirror) w 0 ∧ ∀ᶠ g in shrinking (dual y ∘ σ), ∀ᶠ M in divisible,
    InCore N S h π (atPlace S h π σ M (tensor g)) ∧ I.deg (factors (fun p => (S.chain p).fieldMirror) w .univ g + 0) =
      (-1 : ℝ) ^ (frank n - 1) • cycle I π (onPatch h π density ^ frank n * atPlace S h π σ M (tensor g)) := by
  classical
  have leg := C.leg
  have i₀ := σ.symm ⟨0, HasField.fieldRank_pos n⟩
  obtain ⟨W, nhd, link⟩ := C.exists_flat y
  obtain ⟨O, nhd, tubes⟩ := C.exists_tube inn nhd
  obtain ⟨D, pD, dens⟩ := C.nearlyFixesDualBasis₂.density h
  obtain ⟨r, hr, L, _, den, cl⟩ := leg.exists_clouds (finite_range (dual y)).isCompact
  choose χ pl one sub using fun i => exists_isPlateau (v := dual y (σ i)) hr
    (fun z => cov_ne (σ i) (ι_eq_zero.1 (by rw [← real_diag, ← inv_cancel (turn y) (diag _), ← dual, z]; simp))) (den _ ⟨_, rfl⟩)
    (inter_mem (nhd _) (isOpen_room.mem_nhds (C.nearlyFixesDualBasis₂.dual_mem (by simpa using inn.2.self_of_nhds.1))))
  choose ψ ψ₀ ψz ψ₁ flat using fun i => leg.exists_flatOn cl (pl i) (one i)
  obtain ⟨e, Q, inf, H, T⟩ := exists_isProduct_theta I leg pl (Finset.univ_nonempty_iff.2 ⟨i₀⟩)
  have le (i p) := H.le i (Finset.mem_univ _) p
  have hit (p : P) : ∃ i, e p = half (S.chain p).fieldMirror w (χ i) := by
    rw [inf, Finset.inf'_apply (C := fun _ => ℝ)]; exact (Finset.exists_mem_eq_inf' ..).imp fun _ => And.right
  obtain ⟨⟨B, pB, Z, sZ, up⟩, inside⟩ := tubes (χ := χ ∘ σ.symm) (e := e) (fun i => by simpa using sub (σ.symm i)) fun _ => le _
  have Ve : S.Proper {e} := ⟨by simpa using H.div, vertical_of_le ((on_e.mul ((isWeights π).const B)).proper (l := 0) V (by simp)).2 sZ <| by
    simpa [-abs_mul] using fun p => (abs_of_nonneg (H.nonneg p)).trans_le ((up p).trans (add_le_add (le_abs_self _) (le_abs_self _)))⟩
  refine ⟨⟨χ, fun i => ⟨((pl i).mem · |>.1), (pl i).zero, one_pos.trans_eq (one i).self_of_nhds.symm⟩, by simpa [factors] using (leg.isDiv <| χ ·),
    vertical_of_le Ve.2 .zero ?_⟩, eventually_shrinking.2 ⟨_, eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually
      ((one i).and (continuousAt_const.eventually_lt (ψ i).continuous.continuousAt (two_inv_lt_one.trans_eq (ψ₁ i).symm))), fun g supp => ?_⟩⟩
  · simpa [factors] using fun p => (hit p).imp fun _ k => (congrArg abs k).ge
  obtain ⟨i, z⟩ | all := tensor_cases g
  · obtain ⟨a, b⟩ := Prod.mk_eq_zero.1 (deg_of_zero (l := 0) (I := I) leg (by simp) z).2
    exact .of_forall fun M => .intro (.of_forall (by simp [atPlace, a])) <| by
      rw [a, b, show atPlace S h π σ M 0 = 0 from rfl, mul_zero, show cycle I π 0 = 0 from map_zero (cycleMap I V), smul_zero]
  replace supp (i x) (ne : g i x ≠ 0) : χ i x = 1 ∧ 2⁻¹ < ψ i x := have ⟨v, a, b⟩ := all i x ne; b ▸ supp v a i
  filter_upwards [H.eq (l := 0) (fun i _ => (supp i · · |>.1)) Ve, eventually_level .univ g, eventually_level .univ χ, divisible_ne_zero,
    eventually_all.2 fun i => C.half_eq (sub i · · |>.2), eventually_all.2 fun i => C.half_eq (φ := g i) fun x ne => (sub i x (by simp [supp i x ne])).2,
    eventually_all.2 fun i => C.addressed (g i) (σ i)] with M eq dg dχ ne hχ hg add
  obtain ⟨K⟩ := cl M ne
  rw [eq K]
  have mul (i) := leg.small (K.tiny_mul (pl i) (dχ i (by simp)) (dg i (by simp)) (supp i · · |>.1))
  obtain ⟨a, ea⟩ : ∃ a : κ → P → ℝ, ∀ i p, g i (K.label (real (dual y (σ i))) p) = a i p := ⟨_, fun _ _ => rfl⟩
  have ba (i p) : |a i p| ≤ (g i).seminorm 0 := ea i p ▸ (g i).norm_le_seminorm 0 _
  simp only [ea] at mul ⊢
  refine C.product_eq I V σ (Q := Q) (χ := χ) ba mul hχ hg (supp · · · |>.1) ⟨H.div, H.nonneg, le, fun p => ?_⟩ pB sZ up (inside.mono fun _ => And.right)
    (by simpa only [Finset.prod_fn] using! prod_mem (t := .univ) fun i _ => add i) H.rest (fun {u} x d small => ?_) fun {u} P' R ⟨B, Y, sY, b⟩ => ?_
  · exact hit p
  · obtain ⟨⟨v, cv, a⟩, v', cv', b⟩ := link x.1 x.2
    obtain ⟨Z, s, k⟩ := Slight.spell (u := fun p => |π.e p + π.b x.2 p + π.a x.1 p - v p| + |v p + v' p|) ⟨_, (small_primeOrder C.level).1.abs, by
      filter_upwards [d inside, small] with p m q
      simp only [← a ⟨m.1, q⟩, ← b ⟨m.1, q⟩, m.2, Pi.abs_apply]; grind⟩
    exact ⟨v, v', Z, cv, cv', s, fun p l => by have := (k p).2 l; simp only [Pi.add_apply]; grind⟩
  have same (i) {m} (d : ∀ y ∈ m, S.IsDiv y) : I.deg (((fun p => cutTime (S.chain p).fieldMirror w) - mirrorHalf S.chain w (χ i)) ::ₘ u ::ₘ m) = 0 := by
    refine (flat i).deg_eq I (by simpa using proper_insert (l := 0) P' d) (leg.isDiv_cutTime.sub (leg.isDiv _)) (Multiset.mem_cons_self ..) sY
      (|B| * ((g i).seminorm 0 / 2⁻¹)) fun p => (b i p).trans (add_le_add_left ?_ _)
    have k := abs_le_mul_of_subset (φ := g i) (ψ₀ i) (by simp) (supp i · · |>.2.le)
    have z : g i 0 = 0 := by simpa [ψz] using k 0
    have x := half_nonneg (w := w) (S.chain p).fieldMirror (φ := ((g i).seminorm 0 / 2⁻¹) • ψ i - g i) (by simpa using (le_of_abs_le <| k ·)) (by simp [z, ψz])
    have y := half_nonneg (w := w) (S.chain p).fieldMirror (φ := g i + ((g i).seminorm 0 / 2⁻¹) • ψ i) (by simpa [neg_le_iff_add_nonneg] using (neg_le_of_abs_le <| k ·)) (by simp [z, ψz])
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at x y
    rw [mul_assoc, halves_apply, halves_apply, abs_of_nonneg (half_nonneg _ (ψ₀ i) (ψz i))]
    exact mul_le_mul (le_abs_self B) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (abs_nonneg _)
  refine ⟨same, ?_⟩
  rw [(T R (X := R.cl fun p => cutTime (S.chain p).fieldMirror w) P' fun i => ?_).2, Finset.card_univ, Fintype.card_congr σ, Fintype.card_fin]
  refine (sub_eq_zero.1 (R.cl_sub P' leg.isDiv_cutTime (leg.isDiv _) ▸ R.ext fun m k => ?_)).symm
  rw [R.num_cons (leg.isDiv_cutTime.sub (leg.isDiv _)) k, Multiset.add_comm, Multiset.singleton_add, same i k, zero_mul, map_zero]

theorem eventually_null {D : Set (κ → Fin n → 𝔸)} (c : IsClosed D) (mem : ∀ p, 0 < π.e p → ∀ x ∈ frames n, x.1 = basis h π p → dual x ∘ σ ∈ D) :
    ∀ᶠ v in 𝓝 (dual y ∘ σ), v ∉ D → ∃ g : κ → Test (Fin n) ℝ, (∀ i, (∀ y, 0 ≤ g i y) ∧ g i 0 = 0 ∧ 0 < g i (v i)) ∧
      S.Null (factors (fun p => (S.chain p).fieldMirror) w .univ g + 0) := by
  have : Nonempty κ := ⟨σ.symm ⟨0, HasField.fieldRank_pos n⟩⟩
  obtain ⟨O, nhd, tubes⟩ := C.exists_tube inn univ_mem
  filter_upwards [eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (eventually_mem_nhds_iff.2
    (inter_mem (nhd (σ i)) (isOpen_room.mem_nhds (C.nearlyFixesDualBasis₂.dual_mem (by simpa using inn.2.self_of_nhds.1)))))] with v near out
  obtain ⟨_, -, W, far, out⟩ := Filter.mem_pi.1 (nhds_pi (a := v) ▸ c.compl_mem_nhds out)
  choose g b using fun i => Chain.exists_bump_at (inter_mem (near i) (far i))
  have sub (i x) (ne : g i x ≠ 0) := not_imp_comm.1 (b i).eq_zero ne
  choose i least using fun p => Finite.exists_min fun i => mirrorHalf S.chain w (g i) p
  obtain ⟨⟨B, pB, Z, sZ, up⟩, -⟩ := tubes (χ := g ∘ σ.symm) (e := fun p => mirrorHalf S.chain w (g (i p)) p) (fun i x ne => by simpa using (sub _ x ne).1) fun _ p => least p _
  obtain ⟨M, ne, eq⟩ := (divisible_ne_zero.and (eventually_all.2 fun i => C.half_eq (sub i · · |>.1.2))).exists
  obtain ⟨Y, sY, eq⟩ := Slight.sum eq
  have l := le_deep pB le_rfl sZ (.of_forall up)
  obtain ⟨Z, sZ, no⟩ : ∀ᶠ _ in deep S fun p => mirrorHalf S.chain w (g (i p)) p, False := by
    filter_upwards [l eq, l (C.frameAt_spec ne), l (deep_gt .zero), deep_gt sY] with p eq f q big
    refine out (fun j _ => (sub j _ fun z => ?_).2) (mem p q _ f.1 rfl)
    have := le_of_abs_le (eq j)
    rw [show g j (dual _ (σ j)) = 0 from z] at this; linarith [least p j]
  have z (i) : g i 0 = 0 := by_contra fun ne => cov_ne (σ i) (ι_short (lt_trans (by simpa using (sub i 0 ne).1.2.2) (show (4⁻¹ : ℝ) < 1 by norm_num)))
  exact ⟨g, fun i => ⟨(b i).nonneg, z i, one_pos.trans_eq ((b i).eq_one rfl).symm⟩, _, S.nonempty.some_mem, _, sZ.abs, fun p =>
    .inr ⟨mirrorHalf S.chain w (g (i p)), by simp [factors], (abs_of_nonneg (half_nonneg _ (b _).nonneg (z _))).trans_le (not_lt.1 (no p))⟩⟩

end Chart
end FormsAsCovers.Boundary.FinitePlaceVanishing
