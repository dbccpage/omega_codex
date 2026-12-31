import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.DualBasis
import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.LevelIndependence

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.𝔸 Grand.Chain Grand.Limit Set Filter Topology Half NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global
open FormsAsCovers.Tube hiding fibre
open scoped Matrix Matrix.Norms.Operator
variable {n M N : ℕ} {P : Type} {S : Support P n} {u v e g : P → ℝ} {𝓕 𝓖 : Filter P}

variable (S) in
def Slight (𝓕 : Filter P) (u : P → ℝ) : Prop := ∃ Z, Small S.chain Z ∧ ∀ᶠ p in 𝓕, |u p| ≤ Z p

namespace Slight

theorem of_small (s : Small S.chain u) : Slight S 𝓕 u := ⟨_, s.abs, .of_forall fun _ => le_rfl⟩

theorem mono (h : Slight S 𝓕 u) (l : 𝓖 ≤ 𝓕) : Slight S 𝓖 u := h.imp fun _ => .imp_right (l ·)

theorem of_le (C : ℝ) : Slight S 𝓕 u → Slight S 𝓕 v → (∀ᶠ p in 𝓕, |g p| ≤ C * (|u p| + |v p|)) → Slight S 𝓕 g
  | ⟨_, s, a⟩, ⟨_, t, b⟩, l => ⟨_, (s.add t).smul |C|, by
    filter_upwards [a, b, l] with p a b l using l.trans (mul_le_mul (le_abs_self C) (add_le_add a b) (by positivity) (abs_nonneg C))⟩

theorem sum {κ : Type*} [Fintype κ] {u : κ → P → ℝ} (h : ∀ i, Slight S 𝓕 (u i)) : ∃ Z, Small S.chain Z ∧ ∀ᶠ p in 𝓕, ∀ i, |u i p| ≤ Z p := by
  choose Z s le using h
  exact ⟨_, Finset.sum_induction (s := .univ) _ (Small S.chain) (fun _ _ => .add) .zero fun i _ => (s i).abs, eventually_all.2 fun i => (le i).mono fun p l =>
    (l.trans (le_abs_self _)).trans (Finset.single_le_sum (fun i _ => abs_nonneg (Z i)) (Finset.mem_univ i) p)⟩

theorem spell : Slight S (deep S e) u → ∃ Z, Small S.chain Z ∧ ∀ p, 0 ≤ Z p ∧ (Z p < e p → |u p| ≤ Z p)
  | ⟨Z, s, W, t, h⟩ => ⟨fun p => |Z p| + |W p|, s.abs.add t.abs, fun p => ⟨by positivity, fun l => le_trans (h p (by grind)) (by grind)⟩⟩

theorem null (h : Slight S (deep S |e|) u) : S.Null {u, e} := have ⟨Z, s, l⟩ := h.spell
  ⟨_, S.nonempty.some_mem, Z, s, fun p => .inr (by simpa using (lt_or_ge (Z p) |e p|).imp_left (l p).2)⟩

theorem small {C} (h : Slight S (deep S e) u) (o : 0 ≤ C) (t : Small S.chain v) (le : ∀ p, |u p| ≤ C * e p + v p) : Small S.chain u := by
  obtain ⟨Z, s, l⟩ := h.spell
  refine ((s.smul (C + 1)).add t.abs).of_le fun p => le_trans (b := (C + 1) * Z p + |v p|) ?_ (le_abs_self _)
  obtain b | b := (lt_or_ge (Z p) (e p)).imp_left (l p).2 <;> nlinarith [le p, (l p).1, le_abs_self (v p), abs_nonneg (v p)]

end Slight

theorem le_deep {C} (o : 0 ≤ C) (h : 𝓕 ≤ deep S u) (s : Small S.chain v) (le : ∀ᶠ p in 𝓕, u p ≤ C * e p + v p) : 𝓕 ≤ deep S e := fun _ ⟨Z, t, m⟩ => by
  filter_upwards [le, h (deep_gt ((t.abs.smul C).add s))] with p a (b : C * |Z p| + v p < _) using m p (lt_of_mul_lt_mul_left (by linarith) o)

theorem small_primeOrder (z : N ≠ 0) : Small S.chain (fun p => (S.chain p).zp N) ∧ Small S.chain fun p => (S.chain p).mirror.zp N := by
  constructor <;> refine ⟨N, z, 1, zero_le_one, fun p => ?_⟩ <;> rw [abs_of_nonneg (fibreWeight_nonneg ..), legs] <;>
    linarith [(S.chain p).z_nonneg, (S.chain p).mirror.z_nonneg, (S.chain p).fibreWeight_nonneg N, (S.chain p).mirror.fibreWeight_nonneg N]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {U : Set (GL (Fin n) ℝ)} {h x y : Global.Frame n} {φ : Test (Fin n) ℝ} {i : Fin (frank n)}

theorem same_real {c : Chain n} (s : Stays (sight c x)) (e : y.1 = x.1) : Stays (sight c y) ∧ duration (sight c y) = duration (sight c x) ∧
    (∀ i, left (sight c y) i = left (sight c x) i) ∧ ∀ i, right (sight c y) i = right (sight c x) i := by
  have := change_basis (y := y) (γ := 1) s (by simpa)
  simp [left, right, this]

theorem exists_right {c : Chain n} (s : Stays (sight c x)) (f : c.IsFixed) (m : x ∈ frames n) : ∃ i, right (sight c x) i = 0 := by
  rw [sight, ← view_toGL] at s ⊢; exact s.exists_right f m

structure NearlyFixesDualBasis (U : Set (GL (Fin n) ℝ)) : Prop where
  compact : IsCompact U
  inv : ∀ g ∈ U, ∀ i, ‖WithLp.toLp 2 (g⁻¹.1ᵀ *ᵥ ι (cov n i)) - ι (cov n i)‖ < 4⁻¹
  near : ∀ g ∈ U, ∀ i, ∀ u ∈ Metric.closedBall (ι (cov n i)) 4⁻¹, ‖WithLp.toLp 2 (g.1ᵀ *ᵥ u) - ι (cov n i)‖ < 1

variable (n) in
theorem exists_nearlyFixesDualBasis : ∃ r > 0, ∃ U : Set (GL (Fin n) ℝ), NearlyFixesDualBasis U ∧ ∀ g, ‖g.1 - 1‖ ≤ r → U ∈ 𝓝 g := by
  have a (i) : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, ‖WithLp.toLp 2 (g⁻¹.1ᵀ *ᵥ ι (cov n i)) - ι (cov n i)‖ < 4⁻¹ :=
    (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simp)
  have b (i) : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, ∀ u ∈ Metric.closedBall (ι (cov n i)) 4⁻¹, ‖WithLp.toLp 2 (g.1ᵀ *ᵥ u) - ι (cov n i)‖ < 1 :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun u m => (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const
      (by simpa using (mem_closedBall_iff_norm.1 m).trans_lt (by norm_num))
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))
  obtain ⟨U, m, sub, c⟩ := local_compact_nhds ((eventually_all.2 a).and (eventually_all.2 b))
  obtain ⟨r, p, l⟩ := ((Metric.nhds_basis_closedBall (x := (1 : Matrix (Fin n) (Fin n) ℝ))).comap Units.val).mem_iff.1
    ((Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℝ)).nhds_eq_comap 1 |>.ge (eventually_mem_nhds_iff.2 m))
  exact ⟨r, p, U, ⟨c, fun _ m => (sub m).1, fun _ m => (sub m).2⟩, fun g b => l (mem_closedBall_iff_norm.2 b)⟩

def room (h : Global.Frame n) (i : Fin (frank n)) : Set (Fin n → 𝔸) :=
  {x | finite ((turn h).1 *ᵥ x) ∈ lattice (Fin n) 1 ∧ ‖real ((turn h).1 *ᵥ x) - ι (cov n i)‖ < 4⁻¹}

theorem isOpen_room : IsOpen (room h i) :=
  ((isOpen_lattice one_ne_zero).preimage (f := fun x => finite ((turn h).1 *ᵥ x)) (by fun_prop)).inter 
    (isOpen_lt (f := fun x => ‖real ((turn h).1 *ᵥ x) - ι (cov n i)‖) (by fun_prop) continuous_const)

theorem NearlyFixesDualBasis.dual_mem (s : NearlyFixesDualBasis U) (m : h.1⁻¹ * y.1 ∈ U) : dual y i ∈ room h i := by
  have e : (turn h).1 *ᵥ dual y i = (adelic (h⁻¹ * y)⁻¹).1ᵀ *ᵥ diag (cov n i) := by rw [← inv_cancel (turn y) (diag _), ← turn_mul]; simp [dual]
  exact ⟨e ▸ finite_transpose (finite_diag_mem _), by rw [e, real_transpose, real_diag]; exact s.inv _ m i⟩

theorem NearlyFixesDualBasis.beside (s : NearlyFixesDualBasis U) (m : h.1⁻¹ * y.1 ∈ U) (sub : ∀ x, φ x ≠ 0 → x ∈ room h i) : Beside (turn y • φ) (cov n i) := fun x ne => by
  obtain ⟨a, b⟩ := sub _ (by rwa [Test.act_apply] at ne)
  have e : x = (adelic (h⁻¹ * y)).1ᵀ *ᵥ (turn h).1 *ᵥ (turn y)⁻¹.1 *ᵥ x := by rw [← turn_mul, mul_inv_cancel_left, inv_cancel]
  rw [e, real_transpose]
  exact ⟨finite_transpose a, s.near _ m i _ (mem_closedBall_iff_norm.2 b.le)⟩

@[fun_prop] theorem continuous_dual : Continuous fun y : Global.Frame n => dual y i :=
  (Units.continuous_coe_inv.comp continuous_turn).matrix_mulVec continuous_const

theorem NearlyFixesDualBasis.about (s : NearlyFixesDualBasis U) (h : Global.Frame n) : IsCompact {g | h.1⁻¹ * g ∈ U} := (Homeomorph.mulLeft h.1⁻¹).isCompact_preimage.2 s.compact

theorem NearlyFixesDualBasis.density (s : NearlyFixesDualBasis U) (h : Global.Frame n) : ∃ C > 0, ∀ g, h.1⁻¹ * g ∈ U → density g ≤ C ∧ 1 ≤ C * density g := by
  have c : Continuous (FinitePlaceVanishing.density (n := n)) := .inv₀ (by fun_prop) fun g => abs_ne_zero.2 g.det_ne_zero
  obtain ⟨C, p, le⟩ := ((s.about h).image (c.prodMk (c.inv₀ (density_pos · |>.ne')))).isBounded.exists_pos_norm_le
  exact ⟨C, p, fun g m => (max_le_iff.1 (le _ ⟨g, m, rfl⟩)).imp le_of_abs_le fun l => (inv_le_iff_one_le_mul₀ (density_pos g)).1 (le_of_abs_le l)⟩

variable [Divisors P] {π : Patch (allPlaces P) (frank n) (Flat.Label n)} {τ : P → ℝ → ℝ} {δ ε w : ℝ}

variable (S τ N δ ε U w h π) in
structure Chart : Prop extends IsChart (fun p => view (S.chain p) 1) τ N δ ε h π where
  units : HasUnits S.chain
  fixed (p : P) : (S.chain p).IsFixed
  sharp (p : P) : (S.chain p).fieldMirror.z = 0
  level : N ≠ 0
  mem : h ∈ frames n
  nearlyFixesDualBasis₂ : NearlyFixesDualBasis U
  sub (g : GL (Fin n) ℝ) : ‖g.1 - 1‖ ≤ ε → g ∈ U
  pos : 0 < w
  narrow : Narrow w {g | h.1⁻¹ * g ∈ U}

variable (h π) in
def basis (p : P) : GL (Fin n) ℝ := h.1 * Flat.frame (π.label p)

variable (S h π) in
def frameAt (M : ℕ) (p : P) : Global.Frame n :=
  (basis h π p, Classical.epsilon fun k => (basis h π p, k) ∈ frames n ∧ Accurate (sight (S.chain p) (basis h π p, k)) M)

variable (S h π) in
abbrev tube (p : P) : Chain n := sight (S.chain p) (move h (π.label p))

variable (h π) in
def onPatch (f : GL (Fin n) ℝ → ℝ) (p : P) : ℝ := if 0 < π.e p then f (basis h π p) else 0

namespace Chart
variable (C : Chart N S U h π τ δ ε w)
include C

theorem leg : Leg S (fun p => (S.chain p).fieldMirror) w := .second C.units C.fixed C.pos

theorem basis_mem {p} (q : 0 < π.e p) : h.1⁻¹ * basis h π p ∈ U := by simpa [basis] using C.sub _ (C.near q)

theorem le_duration {p} (q : 0 < π.e p) : π.e p ≤ duration (tube S h π p) := (C.le q).trans (sub_le_self _ (fibreWeight_nonneg ..))

theorem frameAt_spec (z : M ≠ 0) : ∀ᶠ p in deep S π.e, frameAt S h π M p ∈ frames n ∧ Accurate (sight (S.chain p) (frameAt S h π M p)) M := by
  filter_upwards [deep_gt .zero, deep_gt (small_primeOrder z).1] with p q l
  have m : move h (π.label p) ∈ frames n := mul_mem C.mem (C.linear q)
  obtain ⟨k, lin, acc⟩ := Stays.exists_accurate (c := S.chain p) (h := Frame.toGL (move h (π.label p)))
    (by rw [view_toGL]; exact C.stays q) (C.fixed p) m z (by rw [view_toGL]; exact l.trans_le (C.le_duration q))
  refine Classical.epsilon_spec (p := fun k => (basis h π p, k) ∈ frames n ∧ Accurate (sight (S.chain p) (basis h π p, k)) M) ⟨h.2 * k, ?_⟩
  rw [show (basis h π p, h.2 * k) = move h (π.label p) * (1, k) by simp [basis, Global.move, Prod.ext_iff], sight, ← look_look, ← view_toGL]
  exact ⟨mul_mem m lin, acc⟩

theorem labelled {f : Matrix (Fin n) (Fin n) ℝ → ℝ} (d : ∀ g : GL (Fin n) ℝ, ContDiffAt ℝ 1 f g.1) : onPatch h π (f ·.1) ∈ labelled π := by
  let L : Flat.Label n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := .mulLeft ℝ h.1.1 ∘ₗ (Matrix.transposeLinearEquiv _ _ ℝ ℝ).1 ∘ₗ (Matrix.ofLinearEquiv ℝ).1
  have k := C.nearlyFixesDualBasis₂.compact.image (f := fun g => columns g.1) (by unfold columns; fun_prop)
  obtain ⟨K, l⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := f ∘ L) k <| forall_mem_image.2 fun g _ =>
    have ⟨K, t, m, l⟩ := (ContDiffAt.comp (f := L) (columns g.1) (d (h.1 * g)) L.toContinuousLinearMap.contDiff.contDiffAt).exists_lipschitzOnWith
    ⟨K, t, nhdsWithin_le_nhds m, l⟩
  obtain ⟨F, l, e⟩ := l.extend_real
  convert ofWeight_mem π (.mk F l.locallyLipschitz) using 1
  exact funext fun p => ite_congr rfl (fun q => (congrArg (fun a => f (h.1.1 * a)) (C.frame q)).trans
    (e ⟨_, C.sub _ (C.near q), congrArg columns (C.frame q)⟩)) fun _ => rfl

theorem labelled_density {f : ℝ → ℝ} (d : ∀ x > 0, ContDiffAt ℝ 1 f x) : onPatch h π (f ∘ density) ∈ FinitePlaceVanishing.labelled π :=
  C.labelled (f := fun a => f |a.det|⁻¹) fun g => (d _ (density_pos g)).comp g.1 <| .inv (.abs (by
    rw [show (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) = _ from funext Matrix.det_apply']
    exact .sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => (Matrix.entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap.contDiff.contDiffAt))
    g.det_ne_zero) (abs_ne_zero.2 g.det_ne_zero)

theorem half_eq (sub : ∀ x, φ x ≠ 0 → x ∈ room h i) : ∀ᶠ M in divisible, Slight S (deep S π.e) fun p =>
    mirrorHalf S.chain w φ p - φ (dual (frameAt S h π M p) i) * (density (basis h π p) * (duration (tube S h π p) + right (tube S h π p) i)) := by
  obtain ⟨L, z, B, le⟩ := C.narrow.half_eq C.pos φ
  obtain ⟨D, -, low⟩ := C.nearlyFixesDualBasis₂.density h
  filter_upwards [divisible_dvd z, divisible_ne_zero] with M dvd ne
  refine ⟨_, (small_primeOrder z).2.smul B, ?_⟩
  filter_upwards [C.frameAt_spec ne, deep_gt .zero, deep_gt (small_primeOrder z).1, deep_gt ((small_primeOrder z).2.smul D)] with p s q a b
  replace b : D * (S.chain p).mirror.zp L < π.e p := b
  have dur := C.le_duration q
  have mem := C.basis_mem q
  have st : Stays (tube S h π p) := C.stays q
  have e : (frameAt S h π M p).1 = basis h π p := rfl
  generalize frameAt S h π M p = y at e s ⊢
  obtain ⟨st, d, -, r⟩ := same_real st e
  rw [← e] at mem ⊢
  rw [tube, ← d] at dur ⊢
  rw [← r]
  refine le mem (isGauged C.leg.units p) st (s.2.mono dvd) (a.trans_le dur) ?_ (C.nearlyFixesDualBasis₂.beside mem sub)
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (b.trans_le dur) (density_pos y.1))
  rw [← mul_assoc, mul_comm _ D]; exact le_mul_of_one_le_left (fibreWeight_nonneg ..) (low _ mem).2

theorem isDiv_address {Q : Set (Fin n → 𝔸)} (o : IsClopen Q) (i) : ∀ᶠ M in divisible, S.IsDiv ({p | dual (frameAt S h π M p) i ∈ Q}.indicator 1 * π.e) := by
  obtain ⟨φ, b⟩ := Chain.exists_bump ((((C.nearlyFixesDualBasis₂.about h).prod isCompact_univ).image (f := (dual · i)) (by fun_prop)).inter_right o.1)
    ((isOpen_room (h := h) (i := i)).inter o.2) (inter_subset_inter_left _ (image_subset_iff.2 fun _ m => C.nearlyFixesDualBasis₂.dual_mem m.1))
  obtain ⟨D, pos, low⟩ := C.nearlyFixesDualBasis₂.density h
  have sub (x) (ne : φ x ≠ 0) := (not_imp_comm.1 b.eq_zero ne).1
  have nonneg (p) : 0 ≤ mirrorHalf S.chain w φ p := half_nonneg _ b.nonneg <| by_contra fun ne =>
    cov_ne i (ι_short (lt_trans (by simpa using (sub 0 ne).2) (show (4⁻¹ : ℝ) < 1 by norm_num)))
  filter_upwards [C.half_eq sub] with M s
  refine add_sub_cancel (_ : P → ℝ) (_ * π.e) ▸ ((on_e (π := π)).1.inf ((C.leg.isDiv φ).smul D)).add (.of_small <|
    (s.of_le D s ?_).small zero_le_one .zero fun p => ?_)
  · filter_upwards [deep_gt .zero] with p (q : 0 < π.e p)
    have big : π.e p ≤ D * (density (basis h π p) * (duration (tube S h π p) + right (tube S h π p) i)) := by
      nlinarith [(low _ (C.basis_mem q)).2, C.le_duration q, show 0 ≤ right (tube S h π p) i from (C.stays q).mirror.age_nonneg _]
    nth_rw 2 [← abs_of_pos pos]
    rw [mul_add, ← abs_mul, mul_sub]
    by_cases m : dual (frameAt S h π M p) i ∈ Q
    · rw [b.eq_one ⟨⟨frameAt S h π M p, ⟨C.basis_mem q, trivial⟩, rfl⟩, m⟩]; simp [m]; grind
    · rw [b.eq_zero (m ·.2)]; simp [m, -abs_mul]; grind
  have := mul_nonneg pos.le (nonneg p)
  have : 0 ≤ π.e p := π.isLabel.nonneg p
  by_cases m : dual (frameAt S h π M p) i ∈ Q <;> simp [m, -halves_apply] <;> grind

theorem addressed (φ : Test (Fin n) ℝ) (i) : ∀ᶠ M in divisible, (fun p => φ (dual (frameAt S h π M p) i)) ∈ addressed S π := by
  have := QuotientAddGroup.discreteTopology (isOpen_lattice (ι := Fin n) (Nat.cast_ne_zero.2 φ.level_ne_zero))
  let q (x : Fin n → 𝔸) : _ ⧸ lattice (Fin n) φ.level := finite x
  have c : Continuous q := continuous_quotient_mk'.comp (by fun_prop)
  have form (y : Global.Frame n) : dual y i = (turn 1)⁻¹.1 *ᵥ (adelic y⁻¹).1ᵀ *ᵥ diag (cov n i) := by
    rw [← inv_cancel (turn y) (diag _), ← turn_mul, mul_inv_cancel, cancel_inv]; rfl
  have fin := (isCompact_range (f := fun k => q (dual (1, k) i)) (by fun_prop)).finite_of_discrete
  have smooth (a : Fin n → 𝔸f) := (C.labelled (f := fun g => φ.slice a (realMap (turn (n := n) 1)⁻¹.1 (WithLp.toLp 2 ((Ring.inverse g)ᵀ *ᵥ ι (cov n i))))) fun g =>
    let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Euc (Fin n) := ⟨⟨fun g => WithLp.toLp 2 (gᵀ *ᵥ ι (cov n i)), by simp [Matrix.add_mulVec]⟩, by simp [Matrix.smul_mulVec]⟩
    (((φ.slice a).smooth 1).comp ((realMap (turn (n := n) 1)⁻¹.1).contDiff.comp L.toContinuousLinearMap.contDiff)).contDiffAt.comp g.1 (contDiffAt_ringInverse ℝ g)).2
  choose W eq using smooth
  filter_upwards [(eventually_all_finite fin).2 fun a _ => C.isDiv_address ((isClopen_discrete {a}).preimage c) i] with M div
  refine ⟨⟨_, fun _ => φ.norm_le_seminorm 0 _⟩, _, fin.fintype, fun p => ⟨q (dual (frameAt S h π M p) i), (frameAt S h π M p).2, ?_⟩, fun a => W a.1.out,
    fun a => by simpa [Subtype.ext_iff] using div a a.2, (deep_gt .zero).mono fun p (z : 0 < π.e p) => ?_⟩
  · simp only [q, form, finite_mulVec]; rfl
  simp only [← eq _ p z, onPatch, z, ↓reduceIte, Ring.inverse_unit]
  refine φ.hasLevel.periodic ?_ (QuotientAddGroup.eq_iff_sub_mem.1 (Quotient.out_eq _).symm)
  rw [form, real_mulVec, real_transpose, real_diag]; rfl

end Chart
end FormsAsCovers.Boundary.FinitePlaceVanishing
