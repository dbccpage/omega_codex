import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.SharpCellFlag
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Cells.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main

noncomputable section
namespace FiniteCoverTheory.Converse.Global.Board
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real Metric
open GaussianFoundations.Rules (IsOpenProfile mass)

theorem _root_.FiniteCoverTheory.Converse.IsCells.full {Y : Flow} {E a b k I} [Fintype I] {U : I → Set Y} (c : IsCells E a b k U) :
    ∀ᵐ z, Y.pos z ∈ Icc a b → ∃ i, z ∈ U i := by
  refine ae_iff.2 <| nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun ε p _ =>
    (measure_mono fun z m => ?_).trans ((c.le (ε / exp (2 * k)) (by positivity)).trans (by rw [mul_div_cancel₀ _ (exp_ne_zero _)]; simp))
  exact ⟨of_not_imp m, fun i s => m fun _ => ⟨i, s (mem_ball_self (by positivity))⟩⟩

variable {L : Lin} [World L] {Z Y : Flow} {B : Board L Y} {w : ℕ} {Q ξ ε ρ u θ τ : ℝ} {X : L.Sub Unit} {y y' : Y}

theorem norm_markAt (B : Board L Y) (y) : ‖B.markAt y‖ ≤ B.β := sqrt_le_iff.2 ⟨B.β_pos.le,
  (integral_mono_ae (Flag.integrable_sq _) (integrable_const (B.β ^ 2)) (Eventually.mono (B.markAt_lawSupportedIn_and_mean_zero y).1 fun _ k => sq_le_sq' k.1 k.2)).trans (by simp)⟩

theorem bad_of_near (m : y' ∈ B.bad ε ρ) (d : dist y y' ≤ ρ) (l : ρ ≤ ε) : y ∈ B.bad (2 * ε) (2 * ρ) := by
  have a := abs_le.1 ((Y.abs_pos_sub_le y y').trans d)
  refine ⟨⟨by linarith [m.1.1], by linarith [m.1.2]⟩, mem_iInter.2 fun i => two_mul ρ ▸ ?_⟩
  exact cthickening_cthickening_subset (dist_nonneg.trans d) (dist_nonneg.trans d) _ (mem_cthickening_of_dist_le _ _ _ _ (mem_iInter.1 m.2 i) d)

theorem markAt_near (n : y ∉ B.bad ε ρ) (d : dist y y' ≤ ρ) (l : ρ ≤ ε) : B.markAt y' = B.markAt y := by
  have a := abs_le.1 ((Y.abs_pos_sub_le y y').trans d)
  obtain n | n := not_and_or.1 n
  · have z {x} (d : Y.pos y - Y.pos x ∈ Icc (-ε) ε) : B.markAt x = 0 := (B.markAt_cases x).elim
      (fun ⟨i, m, _⟩ => (n ⟨by linarith [(B.subset i m).1, d.1], by linarith [(B.subset i m).2, d.2]⟩).elim) (·.2)
    rw [z ⟨by linarith, by linarith⟩, z ⟨by linarith, by linarith⟩]
  obtain ⟨i, k⟩ := not_forall.1 (mt mem_iInter.2 n)
  rw [B.markAt_eq (i := i) (by_contra fun n => k (mem_cthickening_of_dist_le _ _ _ _ n d)),
    B.markAt_eq (i := i) (by_contra fun n => k (self_subset_cthickening _ n))]

variable (B) in
def marking (r : Onto Z Y) (ζ : Z) : L.SubspaceFlag := B.markAt (r ζ)⁻¹

theorem pos_marking {r : Onto Z Y} {ζ} (n : B.marking r ζ ≠ 0) : -Z.pos ζ ∈ Ioo B.a B.b :=
  (B.markAt_cases (r ζ)⁻¹).elim (fun ⟨i, m, _⟩ => by simpa only [mem_preimage, Y.pos_inv, r.pos_hom] using B.subset i m) fun h => (n h.2).elim

variable (B) in
theorem marked (r : Onto Z Y) : Marked (B.marking r) :=
  ⟨⟨((B.markAt.comp _ r.measurePreserving.1.inv).map Sq.mk).stronglyMeasurable, _, fun _ => B.norm_markAt _⟩,
    |B.a| + |B.b|, fun _ n => by have := pos_marking n; grind⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {C : Motives.Curve D Y}

namespace Fits
variable (h : B.Fits C)

structure Beyond (Q ξ ε u : ℝ) : Prop where
  four_le : 4 ≤ Q
  length : B.b - B.a + 1 ≤ Q
  short : ε ≤ Q⁻¹ ^ 2 / 4
  thin : u ∈ Ioc 0 (Q⁻¹ ^ 10)
  cost : (h.back one_pos).cost ≤ Q⁻¹ ^ 10 * u * exp ξ
  good (p : Nat.Primes) : ξ - B.b ≤ log p → p ∈ C.good
  weight : ∀ x ≥ ξ, |(B.load x ε).degree - (B.b - B.a)| ≤ Q⁻¹ ^ 2

variable {h}

theorem Near.group (near : h.Near w Q⁻¹ θ τ X) (far : h.Beyond Q ξ ε u) {I : Type} [Fintype I] {U : I → Set Y} {z : I → Y} {x : ℝ} (high : ξ ≤ x)
    (o : ∀ g, IsOpen (U g)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (pos : ∀ g, insert (z g) (U g) ⊆ Y.pos ⁻¹' Icc x (x + ε))
    (small : ∀ g, ∀ y ∈ U g, dist y (z g) ≤ ρ) (energy : ∑ g, C.energy (constIndicatorProfile 1 (U g)) ≤ .ofReal (Q * exp ξ))
    (bad : ∀ g, weights D {ω | z g * (C.frob ω)⁻¹ ∈ B.bad ε ρ} ≤ .ofReal (Q⁻¹ ^ 2)) (many : Q⁻¹ ^ 6 * u ≤ ∑ g, mass (constIndicatorProfile u (U g))) :
    ∑ g, w * exc X (C.K w (constIndicatorProfile u (U g)) ⊔ B.avg C x ε (z g) τ) ≤ θ * ∑ g, mass (constIndicatorProfile u (U g)) := by
  have ⟨Q4, u0, u1⟩ := And.intro far.four_le far.thin
  have Q0 : 0 < Q := by linarith
  have q : Q⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have q1 : Q⁻¹ ≤ 1 := q.trans (by norm_num)
  have le g y : constIndicatorProfile u (U g) y ≤ Q⁻¹ ^ 2 / Q := (indicator_le_self' (fun _ _ => u0.le) y).trans <|
    u1.trans ((pow_le_pow_of_le_one (by positivity) q1 (by norm_num : 3 ≤ 10)).trans_eq (by ring))
  have fin g := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top energy) g (Finset.mem_univ _)
  have op {c} (p : 0 ≤ c) g := Local.isOpenProfile_constIndicatorProfile_Icc p (o g) ((subset_insert ..).trans (pos g))
  have e g : C.energy (constIndicatorProfile u (U g)) = _ := slab_eq_smul_slab_one u (U g) ▸ C.energy_const_smul (op zero_le_one g) u0
  have P : C.IsLocalizedTestProfile x (Q⁻¹ ^ 2 / 4) fun g => constIndicatorProfile u (U g) := by
    refine ⟨⟨op u0.le, fun g => e g ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin g),
      fun a b => d.eq (not_disjoint_iff.2 ⟨_, (slab_pos_iff_mem u0).1 a, (slab_pos_iff_mem u0).1 b⟩)⟩, by grw [q1, one_pow], lt_of_lt_of_le (by positivity) many,
      fun p => Icc_subset_Icc_right (by grw [far.short]) (pos _ (.inr ((slab_pos_iff_mem u0).1 p))), fun g y => (le g y).trans (by gcongr), ?_⟩
    simp only [e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg u)]
    grw [← Finset.mul_sum, ← ENNReal.toReal_sum fun g _ => fin g, ENNReal.toReal_le_of_le_ofReal (by positivity) energy, ← many, ← high]
    calc _ ≤ Q⁻¹ ^ 10 * u * (Q * exp ξ) := by rw [sq]; gcongr
      _ = Q⁻¹ ^ 2 / Q * (Q⁻¹ ^ 6 * u) * exp ξ := by field_simp
      _ ≤ _ := by gcongr
  refine near I _ z x ε (h.sees one_pos (by positivity) (P.widen (by linarith [sq_nonneg Q⁻¹]) (by grw [q]; norm_num)) (fun g => pos g (.inl rfl))
    (fun g y p => small g y ((slab_pos_iff_mem u0).1 p)) (fun p l => far.good p (by linarith)) (far.weight x high) (fun g y => ?_) bad) P ?_
  · exact (mul_le_mul (le g y) far.length (by linarith [B.one_le]) (by positivity)).trans_eq (by field_simp)
  · grw [far.cost, ← many, high]; apply le_of_eq; ring

theorem Near.band_average_bound (near : h.Near w Q⁻¹ θ τ X) (far : h.Beyond Q ξ ε u) (n : 0 < w) (θ0 : 0 ≤ θ) {I : Type} [Fintype I] {U : I → Set Y} {z : I → Y}
    {x : I → ℝ} {S : Finset ℝ} (card : S.card ≤ Q ^ 5) (mem : ∀ g, x g ∈ S) (high : ∀ x ∈ S, ξ ≤ x) (o : ∀ g, IsOpen (U g))
    (d : Pairwise fun i j => Disjoint (U i) (U j)) (pos : ∀ g, insert (z g) (U g) ⊆ Y.pos ⁻¹' Icc (x g) (x g + ε))
    (small : ∀ g, ∀ y ∈ U g, dist y (z g) ≤ ρ) (energy : ∑ g, C.energy (constIndicatorProfile 1 (U g)) ≤ .ofReal (Q * exp ξ)) (one : ∑ g, volume.real (U g) = 1) :
    ∑ g, w * exc X (C.K w (constIndicatorProfile u (U g)) ⊔ B.avg C (x g) ε (z g) τ) ≤
      (θ + Q⁻¹ + Q ^ 2 * ∑ g, volume.real (U g) * (weights D).real {ω | z g * (C.frob ω)⁻¹ ∈ B.bad ε ρ}) * u := by
  classical
  have ⟨Q4, u0, u1⟩ := And.intro far.four_le far.thin
  have Q0 : 0 < Q := by linarith
  have op g := Local.isOpenProfile_constIndicatorProfile_Icc u0.le (o g) ((subset_insert ..).trans (pos g))
  have m0 g := Rules.mass_nonneg (op g).profile
  have total (s : Finset I) : ∑ g ∈ s, mass (constIndicatorProfile u (U g)) ≤ u :=
    (Finset.sum_le_univ_sum_of_nonneg m0).trans (by simp [mass_slab' _ (o _), ← Finset.sum_mul, one])
  have crude g N : w * exc X (C.K w (constIndicatorProfile u (U g)) ⊔ N) ≤ mass (constIndicatorProfile u (U g)) := by
    have : u < w := u1.trans_lt ((pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by norm_num)).trans_le (mod_cast n))
    grw [Values.exc_le_one_sub_rk X le_sup_left, C.rk_K (op g) (by simpa using (total {g}).trans_lt this), sub_sub_cancel, mul_div_cancel₀ _ (by positivity)]
  let good g := weights D {ω | z g * (C.frob ω)⁻¹ ∈ B.bad ε ρ} ≤ .ofReal (Q⁻¹ ^ 2)
  rw [← Finset.sum_filter_add_sum_filter_not _ good, add_mul]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_fiberwise_of_maps_to fun g _ => mem g]
    refine (Finset.sum_le_sum (g := fun a => θ * ∑ g ∈ {g | good g} with x g = a, mass (constIndicatorProfile u (U g)) + Q⁻¹ ^ 6 * u) fun a m => ?_).trans ?_
    · generalize e : Finset.filter (x · = a) {g | good g} = s
      have k {g} (m : g ∈ s) : good g ∧ x g = a := by simpa [← e] using m
      rcases le_total (∑ g ∈ s, mass (constIndicatorProfile u (U g))) (Q⁻¹ ^ 6 * u) with l | l
      · exact le_add_of_nonneg_of_le (mul_nonneg θ0 (Finset.sum_nonneg fun g _ => m0 g)) ((Finset.sum_le_sum fun g _ => crude g _).trans l)
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [Finset.sum_congr rfl fun g m => by rw [(k m).2]]; simp only [← s.sum_coe_sort] at l ⊢
      exact near.group far (I := s) (U := (U ·)) (z := (z ·)) (high a m) (o ·) (fun _ _ n => d (Subtype.coe_ne_coe.2 n)) (fun g => (k g.2).2 ▸ pos g) (small ·)
        ((s.sum_coe_sort fun g => C.energy (constIndicatorProfile 1 (U g))).trans_le ((Finset.sum_le_sum_of_subset s.subset_univ).trans energy)) (fun g => (k g.2).1) l
    grw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to fun g _ => mem g, total, Finset.sum_const, nsmul_eq_mul, card]
    apply le_of_eq; field_simp
  rw [Finset.mul_sum, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun g m => ?_) (Finset.sum_le_univ_sum_of_nonneg fun g => by positivity)
  have : Q⁻¹ ^ 2 ≤ (weights D).real {ω | z g * (C.frob ω)⁻¹ ∈ B.bad ε ρ} := (ENNReal.ofReal_le_iff_le_toReal (weights_ne_top (b := Y.pos (z g) - B.a + ε)
    fun ω k => by have := k.1.1; rw [Y.pos_mul, Y.pos_inv, C.pos_frob] at this; linarith)).1 (le_of_not_ge (Finset.mem_filter.1 m).2)
  grw [crude, ← this, mass_slab' _ (o g)]; apply le_of_eq; field_simp

variable (h) {T : SlidingFunctions.Frobenius D Z} {r : Onto Z Y} (frob : ∀ ω, C.frob ω = r (T.θ ω))
include h frob

theorem avg_eq {z : Z} (m : Z.pos z ∈ Icc ξ (ξ + ε)) : B.μ⁻¹ • B.avg C ξ ε (r z) = T.avg (B.marking r) (Z.pos z - ξ - log B.μ) z := by
  have μ0 := B.μ_pos
  have e ω : B.marking r (T.θ ω * z⁻¹) = B.markAt (r z * (C.frob ω)⁻¹) := by simp [marking, frob]
  rw [T.avg_eq (B.marked r) _ z (B.load_nonneg ξ ε) fun ω n => (B.load_apply ..).trans (ite_eq_left (by
    have := pos_marking n; rw [T.pos_θ_mul_inv] at this; constructor <;> linarith [m.1, m.2, this.1, this.2])),
    show Z.pos z - (Z.pos z - ξ - log B.μ) = ξ + log B.μ by ring, exp_add, exp_log μ0]
  have := congrArg ((exp ξ * B.μ)⁻¹ • ·) <| average_congr (h.isAvg ξ ε (r z)) (s' := exp ξ * B.μ)
    ⟨B.load_nonneg ξ ε, by positivity, (h.isAvg ξ ε (r z)).3⟩ fun p => .of_forall fun v => by simp [mul_assoc]
  rw [Flag.smul_smul _ (by positivity) (by positivity), Flag.smul_smul _ (by positivity) (by positivity), inv_mul_cancel₀ (by positivity)] at this
  simpa [e, avg] using this

theorem exists_cylinder {I : Type} [Fintype I] {U : I → Set Y} {k v : ℝ} {Q : ℕ} {m : Z → L.SubspaceFlag} {W} (on : ∀ i, (B.mark i).In (On W ·)) (n : 0 < w) (θ0 : 0 ≤ θ)
    (c : IsCells C.energy ξ (ξ + 1) k U) (far : h.Beyond Q (ξ - 1) (3 / Q ^ 5) u) (fine : exp (-k) ≤ 1 / Q ^ 5) (cheap : k ^ 4 * exp 2 ≤ Q)
    (vol : volume.real (B.bad (2 * (3 / Q ^ 5)) (2 * exp (-k))) ≤ v) (mk : Marked m) :
    ∃ F : I → L.SubspaceFlag, (∀ g, (F g).In (On W ·) ∧ (F g).mean = 0 ∧ (F g).LawSupportedIn (Icc (-(B.β * (B.b - B.a + 1))) (B.β * (B.b - B.a + 1)))) ∧
      (∃ d : Z → ℝ, IntegrableOn d (SlidingFunctions.unitBand Z ξ) ∧ (∀ g z, r z ∈ U g → d2 (F g) (T.avg m (-log B.μ) z) ≤ d z) ∧
        ∫ z in SlidingFunctions.unitBand Z ξ, d z ≤ 4 * (2 * B.β * v + ∫ ζ, d2 (B.marking r ζ) (m ζ)) + 2 * (3 / Q ^ 5) * (B.β * (4 * Q))) ∧
      ∀ τ X, h.Near w (Q : ℝ)⁻¹ θ (τ * B.μ) X → ∑ g, w * exc X (C.K w (constIndicatorProfile u (U g)) ⊔ F g τ) ≤ (θ + (Q : ℝ)⁻¹ + Q ^ 2 * (4 * v)) * u := by
  have ⟨μ0, β0, Q4⟩ := And.intro B.μ_pos (And.intro B.β_pos far.four_le)
  have Q0 : (0 : ℝ) < Q := by linarith
  have Q5 : (1 : ℝ) ≤ Q ^ 5 := one_le_pow₀ (by linarith)
  have ρε : exp (-k) ≤ 3 / Q ^ 5 := fine.trans (by gcongr; norm_num)
  let S := (Finset.range (Q ^ 5)).image fun i : ℕ => ξ + (i - 1) / Q ^ 5
  have high : ∀ x ∈ S, ξ - 1 ≤ x := Finset.forall_mem_image.2 fun i _ => by
    rw [sub_eq_add_neg, add_le_add_iff_left, le_div_iff₀ (by positivity)]; linarith [i.cast_nonneg (α := ℝ)]
  have pick g : ∃ z, ∃ x ∈ S, (∀ y ∈ U g, dist y (r z) ≤ exp (-k)) ∧ insert (r z) (U g) ⊆ Y.pos ⁻¹' Icc x (x + 3 / Q ^ 5) := by
    obtain ⟨y, a, b⟩ : ∃ y, Y.pos y ∈ Ico ξ (ξ + 1) ∧ ∀ x ∈ U g, dist x y ≤ exp (-k) := (U g).eq_empty_or_nonempty.elim
      (fun e => ⟨Y.real ξ, by simp [e, Y.pos_real]⟩) fun ⟨y, m⟩ => ⟨y, Ioo_subset_Ico_self (c.subset g m), fun x k => c.small g x k y m⟩
    obtain ⟨z, rfl⟩ := r.surjective y
    have p : 0 ≤ (Y.pos (r z) - ξ) * Q ^ 5 := mul_nonneg (sub_nonneg.2 a.1) (by positivity)
    refine ⟨z, _, Finset.mem_image_of_mem _ (Finset.mem_range.2 ((Nat.floor_lt p).2 (by push_cast; nlinarith [a.2]))), b, fun x m => ?_⟩
    have d := abs_le.1 ((Y.abs_pos_sub_le x (r z)).trans ((m.elim (fun e => by simp [e, exp_nonneg]) (b x)).trans fine))
    have f1 := (div_le_iff₀ (by positivity)).2 (Nat.floor_le p)
    have f2 := (lt_div_iff₀ (by positivity)).2 (Nat.lt_floor_add_one ((Y.pos (r z) - ξ) * Q ^ 5))
    simp only [div_eq_mul_inv] at d f1 f2 ⊢; constructor <;> linarith
  choose z x mem small pos using pick
  have pz g : Z.pos (z g) ∈ Icc (x g) (x g + 3 / Q ^ 5) := r.pos_hom _ ▸ pos g (.inl rfl)
  set A := B.bad (2 * (3 / Q ^ 5)) (2 * exp (-k))
  have cA := r.isProperMap.isCompact_preimage (B.isCompact_bad (2 * (3 / Q ^ 5)) (2 * exp (-k))).inv
  let f : Z → ℝ := (r ⁻¹' A⁻¹).indicator 1
  have f0 ζ : 0 ≤ f ζ := indicator_nonneg (fun _ _ => zero_le_one) _
  have conf : Confined f := ⟨⟨measurable_one.indicator cA.measurableSet, 1, fun ζ => by simp only [f, indicator]; split_ifs <;> simp⟩,
    (cA.exists_bound_of_continuousOn Z.continuous_pos.continuousOn).imp fun _ k ζ n => k ζ (mem_of_indicator_ne_zero n)⟩
  have int : ∫ ζ, f ζ ≤ v := by
    rwa [integral_indicator_one cA.measurableSet, Measure.real, r.measurePreserving.measure_preimage (B.isCompact_bad ..).inv.nullMeasurableSet,
      Measure.measure_inv]
  have val y ω : f (T.θ ω * y⁻¹) = A.indicator 1 (r y * (C.frob ω)⁻¹) := indicator_eq_indicator (by simp [frob]) rfl
  refine ⟨fun g => B.μ⁻¹ • B.avg C (x g) (3 / Q ^ 5) (r (z g)), fun g => ⟨(h.on_avg on _ _ _).smul (isLat_class _) _, ?_, ?_⟩, ?_, fun τ X near => ?_⟩
  · simp [mean_smul _ (inv_pos.2 μ0).le, avg, mean_average (h.isAvg ..), (B.markAt_lawSupportedIn_and_mean_zero _).2]
  · have l : (B.load (x g) (3 / Q ^ 5)).degree ≤ B.b - B.a + 1 := by
      linarith [(abs_le.1 (far.weight _ (high _ (mem g)))).2, pow_le_one₀ (n := 2) (inv_pos.2 Q0).le (inv_le_one_of_one_le₀ (by linarith))]
    dsimp only; rw [Flag.smul_eq _ (inv_pos.2 μ0).le]
    refine (h.avg_levels_mem_Icc ..).comp _ measurableSet_Icc fun t m => ?_
    rw [degree_load] at m; rw [mem_Icc, le_inv_mul_iff₀ μ0, inv_mul_le_iff₀ μ0]
    constructor <;> linarith [m.1, m.2, mul_le_mul_of_nonneg_left l (mul_pos μ0 β0).le]
  · have c₁ := conf.mul_left (g := fun _ => 2 * B.β) (by fun_prop); have c₂ := (B.marked r).d2 mk
    have c₃ := c₁.add c₂
    have i := (T.bddReal_total c₃ measurable_id').integrable (μ := volume.restrict (SlidingFunctions.unitBand Z ξ))
    refine ⟨_, i.add (integrable_const (2 * (3 / Q ^ 5) * (B.β * (4 * Q)))), fun g y m => ?_, ?_⟩
    swap
    · rw [integral_add' i (integrable_const _), integral_const, probReal_univ, one_smul, add_le_add_iff_right]
      refine (T.mean_total_le c₃.integrable_volume c₃.measurable (fun ζ => add_nonneg (mul_nonneg (by positivity) (f0 ζ)) (d2_nonneg ..)) ξ).trans ?_
      grw [integral_add c₁.integrable_volume c₂.integrable_volume, integral_const_mul, int]
    dsimp only; rw [h.avg_eq frob (pz g)]
    refine (T.d2_avg_move (B.marked r) mk ..).trans (add_le_add (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) (T.integrable_total c₃ y)
      (.of_forall fun ω => (d2_triangle _ (B.marking r (T.θ ω * y⁻¹)) _).trans (add_le_add_left ?_ _))) ?_)
    · simp only [val, marking, map_mul, map_inv, mul_inv_rev, inv_inv, ← frob]
      by_cases b : r y * (C.frob ω)⁻¹ ∈ A
      · grw [d2_triangle _ 0, d2_comm 0, d2_zero, d2_zero, norm_markAt, norm_markAt, indicator_of_mem b]; simp [two_mul]
      · simp [markAt_near b (y' := r (z g) * (C.frob ω)⁻¹) (by rw [dist_mul_right]; linarith [small g _ m, exp_pos (-k)]) (by linarith), b]
    have py : Z.pos y ∈ Icc (x g) (x g + 3 / Q ^ 5) := r.pos_hom y ▸ pos g (.inr m)
    dsimp only; gcongr
    · exact T.total_nonneg (fun _ => Flag.norm_nonneg _) _
    · rw [abs_le]; constructor <;> linarith [py.1, py.2]
    refine (T.total_le_weights (B := B.β) (a := -B.b) (b := -B.a) (fun _ => (abs_of_nonneg (Flag.norm_nonneg _)).trans_le (B.norm_markAt _)) (fun ζ n => by
      have := pos_marking (B := B) (mt Flag.norm_eq_zero.2 n); constructor <;> linarith [this.1, this.2]) _).trans ?_
    gcongr; exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((weights_Icc_le ..).trans (ENNReal.ofReal_le_ofReal (by linarith [far.length])))
  simp only [Flag.smul_apply _ (inv_pos.2 μ0), div_inv_eq_mul]
  refine (near.band_average_bound far n θ0 (S := S) (mod_cast show S.card ≤ _ from Finset.card_image_le.trans_eq (Finset.card_range _)) mem high c.isOpen c.disjoint pos small
    (c.energy_le.trans (ENNReal.ofReal_le_ofReal (by grw [← cheap, mul_assoc, ← exp_add]; ring_nf; rfl)))
    ((sum_volume (by linarith) c.isOpen c.disjoint c.subset c.full).trans (by ring))).trans ?_
  have i := (T.bddReal_total conf measurable_id).integrable (μ := volume.restrict (SlidingFunctions.unitBand Z ξ))
  have sub g : r ⁻¹' U g ⊆ SlidingFunctions.unitBand Z ξ := fun y m => Ioo_subset_Ico_self (r.pos_hom y ▸ c.subset g m)
  have meas g := (c.isOpen g).measurableSet.preimage r.measurePreserving.1
  have := far.thin.1
  gcongr
  calc _ ≤ ∑ g, ∫ y in r ⁻¹' U g, T.total f y := Finset.sum_le_sum fun g _ => by
        rw [mul_comm, ← r.measurePreserving.measureReal_preimage (c.isOpen g).nullMeasurableSet]
        refine setIntegral_ge_of_const_le_real (meas g) (measure_ne_top_of_subset (sub g) (by simp)) (fun y m => ?_) (IntegrableOn.mono_set i (sub g))
        rw [← integral_indicator_one (s := {ω | r (z g) * (C.frob ω)⁻¹ ∈ _}) ((B.isCompact_bad ..).measurableSet.preimage (C.measurable_frob.inv.const_mul _))]
        refine integral_mono_of_nonneg (.of_forall (indicator_nonneg fun _ _ => zero_le_one)) (T.integrable_total conf y)
          (.of_forall (indicator_le' (fun ω b => ?_) fun _ _ => f0 _))
        rw [val, indicator_of_mem (bad_of_near b (by rw [dist_mul_right]; exact small g _ m) ρε)]; rfl
    _ ≤ ∫ y in SlidingFunctions.unitBand Z ξ, T.total f y := by
        rw [← integral_iUnion_fintype (f := T.total f) meas (fun _ _ n => (c.disjoint n).preimage r) fun g => IntegrableOn.mono_set i (sub g)]
        exact setIntegral_mono_set i (.of_forall (T.total_nonneg f0)) (.of_forall (iUnion_subset sub))
    _ ≤ _ := by grw [T.mean_total_le conf.integrable_volume conf.measurable f0, int]

end Fits
end FiniteCoverTheory.Converse.Global.Board
