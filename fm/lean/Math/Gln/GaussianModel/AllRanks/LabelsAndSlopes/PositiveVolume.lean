import Gln.GaussianModel.AllRanks.LabelsAndSlopes.FibreMultiples
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.ConvexDivisors

namespace Grand.Label
open Set Tube Limit Filter Topology Function
open scoped ComplexOrder ContDiff
variable {n k : ℕ} [HasField n] {P : Type} [Setting n P] {N : Window} {U : Chart n N} {S Z : Set P} {H : P → ℝ}

theorem exists_partition {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [AddCommGroup V] (Φ : (X → ℝ) → V) {K : Set X}
    (hK : IsCompact K) (add : ∀ F G, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → Φ (F + G) = Φ F + Φ G)
    (loc : ∀ x ∈ K, ∃ s ∈ 𝓝 x, ∀ F, ContDiff ℝ ∞ F → support F ⊆ s → Φ F = 0) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ (∀ x, |1 - ψ x| ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) ∧ ∀ F, ContDiff ℝ ∞ F → Φ (ψ * F) = 0 := by
  refine hK.induction_on ⟨0, contDiff_const, by simp, by simp, fun F _ => by simpa using add 0 0 contDiff_const contDiff_const⟩
    (fun s t sub ⟨ψ, d, b, o, z⟩ => ⟨ψ, d, b, fun x hx => o x (sub hx), z⟩) (fun s t ⟨ψ, d, b, o, z⟩ ⟨χ, d', b', o', z'⟩ => ?_) fun x hx => ?_
  · have c : ContDiff ℝ ∞ (1 - ψ) := contDiff_const.sub d
    refine ⟨ψ + χ * (1 - ψ), d.add (d'.mul c), fun x => ?_, fun x hx => hx.elim (fun h => by simp [o x h]) fun h => by simp [o' x h], fun F f => ?_⟩
    · exact le_of_eq_of_le (by rw [← abs_mul]; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]; ring_nf) 
        ((mul_le_of_le_one_left (abs_nonneg _) (b x)).trans (b' x))
    · rw [add_mul, mul_assoc, add (ψ * F) (χ * ((1 - ψ) * F)) (d.mul f) (d'.mul (c.mul f)), z F f, z' ((1 - ψ) * F) (c.mul f), add_zero]
  obtain ⟨s, hs, z⟩ := loc x hx
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.1 hs
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨_, nhdsWithin_le_nhds b.eventuallyEq_one, b, b.contDiff, fun y => abs_le.2 ⟨by linarith [b.le_one (x := y)], by linarith [b.nonneg' y]⟩, fun _ h => h,
    fun F f => z _ (b.contDiff.mul f) fun y h => sub (b.support_eq.le (left_ne_zero_of_mul h))⟩

theorem eq_zero_of_le_mul {a : ℂ} (C : ℝ) (h : ∀ ε > 0, ‖a‖ ≤ |ε| * C) : a = 0 :=
  norm_le_zero_iff.1 <| ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((Continuous.tendsto' (f := (|·| * C)) (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall h)

theorem num_eq_zero_of_le (sub : S ⊆ placesNotOverInfinity P U) (hZ : LivesOn (cls (z : P → ℝ)) Z) {ψ b v : P → ℝ} {C : ℝ} (hC : 0 < C) (lψ : U.IsLabel ψ)
    (bψ : ∀ p, ψ p ∈ Icc 0 1) (mem : ∀ p ∈ Z, ψ p ≠ 0 → U.time (chain p) ≠ 0 → p ∈ S) (hb : NefOn U S b)
    (up : ∀ p ∈ S, -b p ≤ C * U.time (chain p)) (low : ∀ p ∈ S, U.time (chain p) ≤ C * -b p) (cH : IsConvex H) (hv : NefOn U S v) (neg : ∀ p ∈ S, H p + v p ≤ 0)
    (zero : num (cls (z : P → ℝ) * cls (fun p => ψ p * U.time (chain p)) * cls b ^ k) = 0) :
    num (cls (z : P → ℝ) * cls (fun p => ψ p * U.time (chain p)) * cls H ^ k) = 0 := by
  have t0 (p : P) := U.time_nonneg (chain p)
  have b0 (p) (hp : p ∈ S) : b p ≤ 0 := neg_nonneg.1 (nonneg_of_mul_nonneg_right ((t0 p).trans (low p hp)) hC)
  have ins {D : P → ℝ} (h : U.Supports D) : Inside U S Z fun p => ψ p * D p :=
    ⟨lψ.mul h, fun p hp z => mem p hp (left_ne_zero_of_mul z) (mt h.eq_zero (right_ne_zero_of_mul z))⟩
  have iE := ins (U.supports_time P)
  have null {D B x} (J : ℝ) (hD : Inside U S Z D) (hB : Inside U S Z B) (hx : x ∈ positive U S Z) (l : ∀ p ∈ S, |D p| ≤ J * B p)
      (e : num (cls (z : P → ℝ) * cls B * x) = 0) : num (cls (z : P → ℝ) * cls D * x) = 0 := by simpa [e] using hD.norm_num_le hB hZ hx l
  have cut {a : P → ℝ} {J : ℝ} (hJ : 0 ≤ J) (t : Tame a) (l : ∀ p ∈ S, a p ∈ Icc (J * b p) 0) : ∃ a' : P → ℝ, U.Supports a' ∧ ∀ p ∈ S, a' p = a p :=
    ⟨_, ⟨((U.tame_time P).mul (J * C)).clip t, _, fun p => abs_clip_le (mul_nonneg (by positivity) (t0 p))⟩,
      fun p hp => clamp_eq_self_of_abs_le (by rw [abs_of_nonpos (l p hp).2]; linarith [(l p hp).1, mul_le_mul_of_nonneg_left (up p hp) hJ])⟩
  have same {D u u' : P → ℝ} (hD : Inside U S Z D) (t : Tame u) (t' : Tame u') (e : ∀ p ∈ S, D p ≠ 0 → u p = u' p) :=
    (hZ.mul_cls D).congr t t' fun p hp => e p (hD.mem p hp.1 hp.2) hp.2
  have key {a : P → ℝ} {J : ℝ} (hJ : 0 ≤ J) (ha : NefOn U S a) (l : ∀ p ∈ S, a p ∈ Icc (J * b p) 0) (i j : ℕ) (e : i + j = k) :
      num (cls (z : P → ℝ) * cls (fun p => ψ p * U.time (chain p)) * (cls a ^ i * cls b ^ j)) = 0 := by
    obtain ⟨a', sa, ea⟩ := cut hJ ha.tame l
    obtain ⟨b', sb, eb⟩ := cut zero_le_one hb.tame fun p hp => ⟨(one_mul _).le, b0 p hp⟩
    obtain ⟨M, hM⟩ := sa.le
    have pos (i j : ℕ) := mul_mem (pow_mem (ha.mem_positive sub hZ) i) (pow_mem (hb.mem_positive sub hZ) j)
    induction i generalizing j with
    | zero => simpa [← e] using zero
    | succ i ih =>
      refine null (-C) iE (ins sb) (pos _ _) (fun p hp => ?_) (Eq.trans (congrArg _ ?_) (null M (ins sa) iE (pos _ _) (fun p _ => ?_) (ih (j + 1) (by omega))))
      · rw [abs_of_nonneg (mul_nonneg (bψ p).1 (t0 p)), eb p hp]; linarith [mul_le_mul_of_nonneg_left (low p hp) (bψ p).1]
      · linear_combination cls a ^ i * cls b ^ j * (Chart.z_slope sa lψ (lψ.mul sb).tame sb.tame (.of_zero fun _ _ => sub_self _) +
          same (ins sa) sb.tame hb.tame (fun p hp _ => eb p hp) - same (ins sb) sa.tame ha.tame fun p hp _ => ea p hp)
      · rw [abs_mul, abs_of_nonneg (bψ p).1, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hM p) (bψ p).1
  refine eq_zero_of_le_mul ‖num (cls (z : P → ℝ) * cls H ^ k * cls (majorant : P → ℝ))‖ fun ε hε => ?_
  have hu := (NefOn.of_convex cH).add hv
  obtain ⟨M, hM⟩ := hu.tame.exists_size
  have M0 := hM.nonneg
  have m (p : P) := mul_pos hε (majorant_pos p)
  let D (p) := max (ψ p * U.time (chain p) - ε * majorant p) 0
  have le (p) : D p ≤ ψ p * U.time (chain p) := max_le (by linarith [m p]) (mul_nonneg (bψ p).1 (t0 p))
  have D0 (p) : 0 ≤ D p := le_max_right _ _
  have iD : Inside U S Z D := ⟨iE.supports.of_le ((iE.supports.tame.sub (tame_majorant.mul ε)).max .zero) fun p => abs_le_abs_of_nonneg (D0 p) (le p),
    fun p hp z => iE.mem p hp (((D0 p).lt_of_ne' z).trans_le (le p)).ne'⟩
  have hJ : 0 ≤ M / ε * C := by positivity
  have e := key hJ (hu.max (hb.mul hJ)) (fun p hp => ⟨le_max_right _ _, max_le (neg p hp) (mul_nonpos_of_nonneg_of_nonpos hJ (b0 p hp))⟩) k 0 rfl
  rw [pow_zero, mul_one] at e
  replace e := null 1 iD iE (pow_mem ((hu.max (hb.mul hJ)).mem_positive sub hZ) k) (fun p _ => by rw [abs_of_nonneg (D0 p), one_mul]; exact le p) e
  rw [mul_pow_congr (same iD (hu.max (hb.mul hJ)).tame hu.tame fun p hp z => max_eq_left ?deep), cls_add cH.tame hv.tame] at e
  case deep =>
    have a : ε * majorant p ≤ C * -b p :=
      (sub_nonneg.1 (le_of_not_ge (mt max_eq_right z))).trans ((mul_le_of_le_one_left (t0 p) (bψ p).2).trans (low p hp))
    replace a := mul_le_mul_of_nonneg_left a (div_nonneg M0 hε.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne'] at a
    linarith [hM.neg_le p]
  have pH := (NefOn.of_convex cH).mem_positive sub hZ
  rw [add_pow, Finset.mul_sum, map_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    iD.num_nonneg D0 (mul_mem (mul_mem (pow_mem pH _) (pow_mem (hv.mem_positive sub hZ) _)) (natCast_mem _ _))] at e
  replace e : num (cls (z : P → ℝ) * cls D * cls H ^ k) = 0 := by simpa using e k (by simp)
  have := (LivesOn.univ _).norm_num_le (mul_mem isConvex_z.mem_nef (pow_mem cH.mem_nef k)) tame_majorant (C := ε)
    fun p _ => (abs_of_nonneg (sub_nonneg.2 (le p))).trans_le (sub_le_comm.1 (le_max_left _ _))
  rwa [cls_sub iE.supports.tame iD.supports.tame, mul_right_comm, mul_sub, sub_mul, map_sub, e, sub_zero] at this

variable (P U) in
noncomputable abbrev labelled (F : Coord n → ℝ) (p : P) : ℝ := F (U.point (chain p)) * U.time (chain p)

theorem supports_labelled {F : Coord n → ℝ} (d : ContDiff ℝ ∞ F) : U.Supports (labelled P U F) := (U.isLabel_point (contDiff_infty.1 d 2)).supports

theorem num_eq_zero_near (cl : U.datum.Clean) (hH : IsFiniteMax H) {x : Coord n} {V} (hV : V ∈ 𝓝 x) (hx : 0 < U.box.ω x)
    (zero : ∀ ψ : ContDiffBump x, support ψ ⊆ V → num (cls (z : P → ℝ) * cls (labelled P U ψ) * (cls (first P U) - cls (last P U)) ^ k) = 0) :
    ∃ s ∈ 𝓝 x, ∀ F, ContDiff ℝ ∞ F → support F ⊆ s → num (cls (z : P → ℝ) * cls H ^ k * cls (labelled P U F)) = 0 := by
  have ⟨s, ne, eH⟩ := hH
  choose d hd ev using exists_nefOn_le P cl
  obtain ⟨ε, hε, ev⟩ := ((eventually_all_finset s).2 fun φ _ => ev φ).exists_gt
  obtain ⟨l, big, prime⟩ := Nat.exists_infinite_primes (s.sup d + 1)
  obtain ⟨J, hJ⟩ := U.box.hasCompactSupport.exists_bound_of_continuous U.box.smooth.continuous
  have J0 := (norm_nonneg _).trans (hJ 0)
  let e (y : Coord n) (j) : Euc (Fin n) := WithLp.toLp 2 fun i => (N.den : ℝ)⁻¹ * y.g i j
  obtain ⟨r, hr, both⟩ := Metric.eventually_nhds_iff_ball.1 <| ((continuousAt_const.eventually_lt U.box.smooth.continuous.continuousAt (half_lt_self hx)).and
    ((show Continuous e by fun_prop).continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε)))).and hV
  have near (y m) := (both y m).1
  let ψ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let S := {p ∈ placesNotOverInfinity P U | (chain p).zp l ≠ 0 ∧ U.point (chain p) ∈ Metric.ball x r}
  have sub : S ⊆ placesNotOverInfinity P U := sep_subset _ _
  obtain ⟨v, hv, neg⟩ : ∃ v, NefOn U S v ∧ ∀ p ∈ S, H p + v p ≤ 0 := by
    choose! v hv le using fun φ hφ => ev φ hφ S sub (fun p hp dv => hp.2.1 <| (chain p).fibreWeight_eq_zero fun a => by
      have := (Nat.le_of_dvd (Nat.pos_of_ne_zero (hd φ)) dv).trans (Finset.le_sup hφ)
      rw [(Nat.prime_dvd_prime_iff_eq (chain p).leg_prime prime).1 a] at this; omega) fun p hp q hq => by
        have := (dist_triangle_right _ _ _).trans (add_le_add (le_of_lt (near _ hp.2.2).2) (le_of_lt (near _ hq.2.2).2))
        simp only [e, Chart.point, Coord.g_mk, add_halves] at this
        exact this
    refine ⟨_, .sum hv, fun p hp => le_trans ?_ (Finset.sum_nonpos fun φ hφ => le φ hφ p hp)⟩
    rw [Finset.sum_add_distrib, eH]
    exact add_le_add (Finset.sup'_le _ _ fun φ hφ => (le_abs_self _).trans (Finset.single_le_sum (f := fun φ => |(chain p).val φ|) (fun _ _ => abs_nonneg _) hφ)) le_rfl
  have eb (p) (hp : p ∈ S) : -(first P U p + -last P U p) = U.leave (chain p) - U.enter (chain p) := by rw [first_eq cl p hp.1, last_eq p hp.1]; ring
  have key := num_eq_zero_of_le (k := k) (C := max J (U.box.ω x / 2)⁻¹) sub (livesOn_fibreWeight_ne_zero prime.one_lt) (by positivity) (U.isLabel_point (ψ.contDiff (n := 2)))
    (fun _ => ⟨ψ.nonneg, ψ.le_one⟩) (fun p hp a b => ⟨⟨U.mem_patch b, (mul_eq_zero.1 ((chain p).z_mul_fibreWeight l)).resolve_right hp⟩, hp, ψ.support_eq.le a⟩)
    (((nefOn_first P U).add (.of_convex (convex_last P U))).mono sub) (fun p hp => ?_) (fun p hp => ?_) hH.convex hv neg
    (by rw [cls_add (tame_first P U) (tame_last P U).neg, cls_neg, ← sub_eq_add_neg]; exact zero ψ fun y m => (both y (ψ.support_eq.le m)).2)
  · refine ⟨_, Metric.closedBall_mem_nhds x (half_pos hr), fun F f sF => ?_⟩
    obtain ⟨C, hC⟩ := (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) sF).exists_bound_of_continuous f.continuous
    rw [mul_right_comm] at key
    refine norm_le_zero_iff.1 (((LivesOn.univ _).norm_num_le (C := C) (mul_mem isConvex_z.mem_nef (pow_mem hH.convex.mem_nef k))
      (supports_labelled (U := U) ψ.contDiff).tame fun p _ => ?_).trans (by rw [key]; simp))
    rw [abs_mul, abs_of_nonneg (U.time_nonneg _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (U.time_nonneg _)
    by_cases z : F (U.point (chain p)) = 0
    · rw [z, abs_zero]; exact mul_nonneg ((norm_nonneg _).trans (hC 0)) ψ.nonneg
    · rw [ψ.one_of_mem_closedBall (sF z), mul_one]; exact hC _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (U.time_nonneg _))
    rw [eb p hp, le_inv_mul_iff₀' (half_pos hx), hp.1.time_eq]
    exact mul_le_mul_of_nonneg_left (near _ hp.2.2).1.le (sub_nonneg.2 hp.1.enter_lt.le)
  · rw [eb p hp, hp.1.time_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left ((le_abs_self _).trans (hJ _))) (sub_nonneg.2 hp.1.enter_lt.le)

def IsExceptional (p₀ : P) : Prop :=
  ∀ E : P → ℝ, Tame E → 0 ≤ E → 0 < E p₀ → ∃ H : P → ℝ, IsFiniteMax H ∧ num (cls (z : P → ℝ) * cls E * cls H ^ (2 * frank n - 2)) ≠ 0

namespace IsExceptional

variable {p₀ : P} (h : IsExceptional p₀)
include h

theorem eq_zero {E : P → ℝ} (t : Tame E) (l : 0 ≤ E) (e : cls (z : P → ℝ) * cls E = 0) : E p₀ = 0 :=
  (l p₀).eq_of_not_lt' fun a => by simpa [e] using h E t l a

theorem z_eq : z p₀ = 0 := h.eq_zero tame_z (fun _ => Chain.z_nonneg _) z_mul_z

theorem fibreWeight_basePoint_eq_zero {d : ℕ} (hd : d ≠ 0) : (chain p₀).zp d = 0 := h.eq_zero (isConvex_fibreWeight d).tame (fun _ => Chain.fibreWeight_nonneg ..) (by simp [class_fibreWeight hd])

protected theorem smul (A : linearGL n) : IsExceptional (A • p₀) := fun E t l pos => by
  classical
  obtain ⟨_, ⟨s, hs, rfl⟩, ne⟩ := h _ ((isSymmetry_smul A).tame t) (fun p => l (A • p)) pos
  refine ⟨_, ⟨s.image (A.1 • ·), hs.image _, rfl⟩, fun e => ne ?_⟩
  simpa only [map_mul, map_pow, pull_cls, z_smul, Finset.sup'_image, Function.comp_def, chain_smul, Chain.smul_val, inv_smul_smul] using
    (num_pull A _).trans (mul_eq_zero_of_right _ e)

theorem exists_num_ne_zero (cl : U.datum.Clean) (s : U.IsSharp (chain p₀)) (pos : 0 < U.box.ω (U.point (chain p₀))) {V} (hV : V ∈ 𝓝 (U.point (chain p₀))) :
    ∃ (x : Coord n) (ψ : ContDiffBump x), support ψ ⊆ V ∧
      num (cls (z : P → ℝ) * cls (labelled P U ψ) * (cls (first P U) - cls (last P U)) ^ (2 * frank n - 2)) ≠ 0 := by
  obtain ⟨r, hr, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <|
    (eventually_mem_nhds_iff.2 hV).and (continuousAt_const.eventually_lt U.box.smooth.continuous.continuousAt pos)
  let β : ContDiffBump (U.point (chain p₀)) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨H, hH, ne⟩ := h _ (supports_labelled (U := U) β.contDiff).tame (fun _ => mul_nonneg β.nonneg (U.time_nonneg _))
    (mul_pos (β.pos_of_mem_ball (Metric.mem_ball_self hr)) (s.time_eq ▸ mul_pos (sub_pos.2 s.enter_lt) pos))
  contrapose! ne
  obtain ⟨ψ, -, -, one, zero⟩ := exists_partition (fun F => num (cls (z : P → ℝ) * cls H ^ (2 * frank n - 2) * cls (labelled P U F)))
    (isCompact_closedBall (U.point (chain p₀)) r)
    (fun F G f g => by rw [← map_add, ← mul_add, ← cls_add (supports_labelled f).tame (supports_labelled g).tame]; congr 3; exact funext fun _ => add_mul ..)
    fun x hx => num_eq_zero_near cl hH (near hx).1 (near hx).2 (ne x)
  have : ψ * β = β := funext fun x => mul_left_eq_self₀.2 (or_iff_not_imp_right.2 fun m => one x (Metric.ball_subset_closedBall (β.support_eq.le m)))
  rw [mul_right_comm, ← zero β β.contDiff, this]

end IsExceptional

end Grand.Label
