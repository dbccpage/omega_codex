import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.TriangularFlag
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.PeriodBound

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks Grand.Limit FormsAsCovers.Graph MeasureTheory Filter Topology Set
open Bars (Whole HasBars Std slack triangularExceptionalSet bumpMass)
open scoped Matrix
variable {n : ℕ} {c : Chain n} {s ε δ : ℝ} {x v : Fin n → 𝔸} {k : Fin n} {β : Test (Fin n) ℝ} {K O : Set (Fin n → 𝔸)}

theorem isCompact_of_le (R : ℝ) (cl : IsClosed K) (h : ∀ x ∈ K, Integral x ∧ ∀ j, |(x j).1| ≤ R) : IsCompact K :=
  (isCompact_univ_pi fun _ : Fin n => (isCompact_Icc (a := -R) (b := R)).prod isCompact_Zhat).of_isClosed_subset cl fun x m j _ => ⟨abs_le.1 ((h x m).2 j), (h x m).1 j⟩

theorem isClosed_integral : IsClosed {x : Fin n → 𝔸 | Integral x} := by simp only [integral_iff]; exact isCompact_lattice.isClosed.preimage continuous_finite

theorem isClosed_all {ι : Sort*} {Q : ι → (Fin n → 𝔸) → Prop} (h : ∀ i, IsClosed {x | Q i x}) : IsClosed {x | ∀ i, Q i x} := ofPred_forall Q ▸ isClosed_iInter h

def bad (k : Fin n) : Set (Fin n → 𝔸) :=
  {x | Integral x ∧ (∀ j, |(x j).1| ≤ if j < k then (2 * n + 1 : ℝ) else 3 / 4) ∧ ∃ j : Ici k, 4⁻¹ ≤ |(x j).1| ∨ (x j).2 ∉ multiples 2}

theorem le_of_bad (m : x ∈ bad k) (j) : |(x j).1| ≤ 2 * n + 1 := (m.2.1 j).trans (by split_ifs <;> linarith [n.cast_nonneg (α := ℝ)])

theorem isCompact_bad (k : Fin n) : IsCompact (bad k) := isCompact_of_le _ (isClosed_integral.and <| (isClosed_all fun _ => isClosed_le (by fun_prop) continuous_const).and <| by
  rw [ofPred_exists]
  exact isClosed_iUnion_of_finite fun j => IsClosed.union (s₁ := {x : Fin n → 𝔸 | 4⁻¹ ≤ |(x j).1|}) (isClosed_le continuous_const (by fun_prop))
    ((isOpen_multiples two_ne_zero).isClosed_compl.preimage (f := fun x : Fin n → 𝔸 => (x j).2) (by fun_prop))) fun _ m => ⟨m.1, le_of_bad m⟩

theorem triangularExceptionalSet_subset : triangularExceptionalSet n k ⊆ bad k := fun _ ⟨a, b, j, l, d⟩ => ⟨integral_iff.2 a, (b · |>.le), ⟨j, l⟩, d.imp_left le_of_lt⟩

theorem not_isBall (g : Gap c.fwd.1) (t) : ¬IsBall c.fwd.1 (g.ρ t) := fun h =>
  (scale_le h two_ne_zero).not_gt ((g.scale_eq (k := (2 : ℕ)) (by simp) t).symm ▸ g.mono (by simp [Real.log_pos]))

theorem isBall_of_clean {t : Fin n → Fin n → 𝔸} {y : Fin n → ℝ} (w : Whole c) (z : c.z = 0) (le : ε ≤ slack n)
    (h : ∀ i < k, Std ε 2 i (t i) ∧ t i ∈ c.fwd.stab (y i) ∧ ∀ a ≤ y i, IsBall c.fwd.1 a)
    (clean : ∀ v ∈ bad k, v ∉ c.fwd.stab s) : IsBall c.fwd.1 s := by
  obtain b | ⟨g, dim, r, rfl⟩ := w.fwd s
  · exact b
  obtain ⟨a, dis⟩ : ∃ a, Disjoint (Bars.points c (g.ρ a)) (bad k) := by
    by_contra! no
    choose u p q using fun a => not_disjoint_iff.1 (no a)
    obtain ⟨v, m, lim⟩ := (isCompact_bad k).exists_mapClusterPt (f := atBot) (u := u) (tendsto_principal.2 (.of_forall q))
    refine clean v m (g.mem_stab ((g.haar.isClosed.preimage continuous_pair).closure_subset (a := (0, v)) ?_) r)
    refine (mem_closure_iff_nhds_basis (Metric.nhds_basis_closedBall.prod_nhds (basis_sets _))).2 fun ⟨δ, O⟩ ⟨zδ, o⟩ => ?_
    obtain ⟨N, mN, half⟩ := exists_nhds_zero_half ((continuous_add_const v).tendsto' 0 v (zero_add v) o)
    obtain ⟨L, -, near⟩ := Bars.exists_graph_point mN
    obtain ⟨a, x, y⟩ := ((lim.frequently ((continuous_sub_right v).tendsto' v 0 (sub_self v) mN)).and_eventually
      ((Real.tendsto_exp_atBot.const_mul L).eventually_le_const ((mul_zero L).trans_lt zδ))).exists
    obtain ⟨e, m, l, k⟩ := near dim (p a)
    exact ⟨(arg e, pt e), by simpa [pair_arg (g.waste_eq m)], by simpa using l.trans y, by simpa using half _ k _ x⟩
  obtain ⟨C, zC, grow⟩ := Bars.exists_gap_le n
  have pos (r) : 0 < bumpMass c (c.fwd.scale 2 (g.ρ r)) - bumpMass c (g.ρ r) :=
    sub_pos.2 (Bars.strictMono_reparam c ((g.scale_eq two_ne_zero r).symm ▸ g.mono (by simp [Real.log_pos])))
  have e (r) : Bars.period c 2 (g.ρ r) = _ := abs_of_pos (pos r)
  obtain ⟨r, l, small⟩ : ∃ r ≤ a, Bars.period c 2 (g.ρ r) < Bars.period c 2 (g.ρ a) / C := ((eventually_le_atBot a).and <| by
    have p := div_pos ((e a).symm ▸ pos a) zC
    obtain lim | ⟨b, lim⟩ := tendsto_atBot_of_monotone g.mono.monotone
    · refine (((c.tendsto_upto_atBot (φ := shrink 2 (Bars.standardBump n) - Bars.standardBump n) (by simp [shrink_apply])).comp lim).eventually_lt_const p).mono fun r => lt_of_le_of_lt ?_
      have := c.anomaly_nat two_ne_zero
      rw [z, Nat.cast_ofNat] at this
      simp only [e, Function.comp, map_sub, c.upto_shrink two_ne_zero, Bars.isPositiveDefiniteBump_box_one.zero, Bars.bumpMass]; linarith [c.fibreWeight_nonneg 2]
    replace lim := ((Bars.continuous_bumpMass c).tendsto b).comp lim
    refine (((lim.comp (tendsto_atBot_add_const_right _ (Real.log (2 : ℚ)) tendsto_id)).sub lim).eventually_lt_const ((sub_self _).trans_lt p)).mono fun r => lt_of_eq_of_lt ?_
    rw [e, g.scale_eq two_ne_zero]; rfl).exists
  exact ((lt_div_iff₀' zC).1 small).not_ge (grow dim (fun i l => (h i l).1.mono le dvd_rfl)
    (fun i l => Bars.points_of_stab (c.stab_mono (le_of_not_ge (mt ((h i l).2.2 _) (not_isBall g r))) (h i l).2.1)) l (dis.mono_right triangularExceptionalSet_subset)) |>.elim

theorem eventually_near (z : 0 < δ) (R : ℝ) : ∀ᶠ A : Matrix (Fin n) (Fin n) ℝ in 𝓝 0, ∀ u : Fin n → ℝ, (∀ j, |u j| ≤ R) → ∀ j, |(A *ᵥ u) j| < δ :=
  ((isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -R) (b := R)).eventually_forall_of_forall_eventually (P := fun A u => ∀ j : Fin n, |(A *ᵥ u) j| < δ) fun u _ =>
    eventually_all.2 fun j => (((continuous_apply j).comp (continuous_fst.matrix_mulVec continuous_snd)).abs.tendsto _).eventually_lt_const (by simpa)).mono
      fun _ h u l => h u fun j _ => abs_le.1 (l j)

theorem eventually_moves (z : 0 < δ) (R : ℝ) : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, ∀ x : Fin n → 𝔸, (∀ j, |(x j).1| ≤ R) → ∀ j, |(((up g).1 *ᵥ x) j).1 - (x j).1| < δ :=
  (((Units.continuous_val.sub continuous_const).tendsto' 1 0 (sub_self 1)).eventually (eventually_near z R)).mono fun g h x l j => by
    simpa [up_mulVec, Matrix.sub_mulVec] using h _ l j

theorem eventually_inv {Q : GL (Fin n) ℝ → Prop} (h : ∀ᶠ g in 𝓝 1, Q g) : ∀ᶠ g in 𝓝 1, Q g⁻¹ := (continuous_inv.tendsto' 1 1 inv_one).eventually h

variable (n) in
def brick (R : ℝ) : Set (Fin n → 𝔸) := {x | Integral x ∧ ∀ j, |(x j).1| ≤ R}

theorem isCompact_brick (R) : IsCompact (brick n R) :=
  isCompact_of_le R (isClosed_integral.and (isClosed_all fun _ => isClosed_le (by fun_prop) continuous_const)) fun _ => id

theorem cube_le (x) : cube n x ≤ 1 := cube_apply x ▸ Finset.prod_le_one₀ (fun i _ => by unfold lift; split_ifs; exacts [isEvenBump_chi.nonneg _, le_rfl]) fun i _ => by
  unfold lift; split_ifs; exacts [(sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _), zero_le_one]

theorem of_cube (z : cube n x ≠ 0) : Integral x ∧ ∀ j, |(x j).1| < 1 := by
  simp only [cube_apply, Finset.prod_ne_zero_iff, lift_ne_zero, Finset.mem_univ, true_imp_iff] at z
  exact ⟨(z · |>.1), (isEvenBump_chi.lt <| z · |>.2)⟩

theorem exists_compare (p : ∀ x, 0 ≤ β x) (z : β 0 = 1) : ∃ C > 0, ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, ∀ (c : Chain n) {a b}, a ≤ b →
    (((up g)⁻¹ • c).fwd.green a b).real (brick n 1) ≤ C * (c.upto b β - c.upto a β) := by
  obtain ⟨A, zA, one⟩ := Bars.exists_real_le' (isCompact_brick (n := n) 2)
  obtain ⟨B, zB, two⟩ := Bars.exists_le_integral p (z ▸ one_pos)
  refine ⟨A / B, by positivity, (eventually_moves one_pos 1).mono fun g h c a b l => ?_⟩
  grw [c.upto_sub l, ← two c l, ← mul_assoc, div_mul_cancel₀ _ zB.ne', ← one c l]
  erw [← c.carries_smul (up g)⁻¹ a b, map_measureReal_apply (continuous_mulVec _).measurable (isCompact_brick 1).measurableSet]
  refine measureReal_mono (fun x m => ?_) (isCompact_brick 2).measure_ne_top
  rw [← (mulEquiv (up g)).apply_symm_apply x]
  exact ⟨integral_up.2 m.1, fun j => by have := h _ m.2 j; have := m.2 j; change |(((up g).1 *ᵥ (up g)⁻¹.1 *ᵥ x) j).1| ≤ 2; grind only [abs_lt, abs_le]⟩

variable {P : Type} [Divisors P] {c : P → Chain n}

theorem HasUnits.exists_least (h : HasUnits c) (β : Test (Fin n) ℝ) (k : IsCompact K) (ne : K.Nonempty) :
    ∃ T, IsDivisor T ∧ ∀ p, IsGLB ((fun v => (c p).G (β - Test.translate v β)) '' K) (T p) := by
  obtain ⟨l, C, zC, size⟩ := h.size
  have cont : SizeContinuousOn (fun v p => -(c p).G (β - Test.translate v β)) K := fun v m ε z => by
    obtain ⟨N, a, b⟩ := (β.hasLevel.eventually.and (eventually_subset_lattice (k.image continuous_finite))).exists
    have L (u) (m : u ∈ K) := Test.level_translate_dvd a.dvd (b _ ⟨u, m, rfl⟩)
    have : Test.Steady (Test.translate · β) (𝓝[K] v) N := ⟨a.1, eventually_nhdsWithin_of_forall L, fun j =>
      (k.bddAbove_image (f := fun u => (1 + ‖real u‖) ^ j * β.seminorm j) (Continuous.continuousOn (by fun_prop))).imp fun _ b =>
        eventually_nhdsWithin_of_forall fun u m => (β.seminorm_translate_le u j).trans (b ⟨u, m, rfl⟩)⟩
    have := this.tendsto (ψ := Test.translate v β) (fun x => (β.continuous.comp (continuous_sub_left x)).continuousWithinAt) l
    filter_upwards [((this.const_mul ((N : ℝ) ^ l)).const_mul C).eventually_le_const (u := ε) (by simpa), self_mem_nhdsWithin] with u s mu
    exact ((size (Test.translate u β - Test.translate v β)).mono (by grw [Test.gauge_le (Test.level_sub_dvd (L u mu) (L v m)) a.1 le_rfl, s])).congr (by simp)
  refine ⟨_, (IsConvex.sSup (fun _ _ => .of_unit (neg_mem (h.1 _))) cont k).isDivisor.neg, fun p => ?_⟩
  simpa only [← image_neg_eq_neg, image_image, neg_neg, Pi.neg_apply] using (isLUB_csSup (ne.image _) (cont.bddAbove k p)).neg

theorem HasUnits.exists_patch [NeZero n] (h : HasUnits c) {V} (m : V ∈ 𝓝 (1 : GL (Fin n) ℝ)) : ∃ A, IsDivisor A ∧
    (∀ p, Whole (c p) → (c p).z = 0 → 0 < A p → (c p).mirror.z = 0 ∧ ∃ g ∈ V, IsLower g ∧ Tri (c p) g) ∧
    ∀ᶠ g in 𝓝 1, ∀ p ρ, Tri (c p) g → Bar ((up g)⁻¹ • c p) ρ → ρ ≤ A p := by
  obtain ⟨ε, zε, le, std⟩ := exists_standard m
  obtain ⟨δ, zδ, δε, δ1⟩ : ∃ δ > 0, δ ≤ ε / 2 ∧ δ ≤ 10⁻¹ := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨β, H⟩ := Bars.exists_isPositiveDefiniteBump (U := {x : Fin n → 𝔸 | ∀ j, |(x j).1| < δ ∧ (x j).2 ∈ multiples 2}) (eventually_all.2 fun j =>
    (((continuous_apply j).fst.abs.tendsto _).eventually_lt_const (by simpa)).and ((continuous_apply j).snd.tendsto _ ((isOpen_multiples two_ne_zero).mem_nhds (zero_mem _))))
  obtain ⟨C, zC, compare⟩ := exists_compare H.nonneg H.zero
  let good (i : Fin n) := {x : Fin n → 𝔸 | Integral x ∧ (∀ j < i, |(x j).1| ≤ 3 / 4) ∧ ∀ j ≥ i, |(x j).1 - if j = i then 1 else 0| ≤ δ ∧ ((x j).2 - if j = i then 1 else 0) ∈ multiples 2}
  choose Y dY hY using fun i => h.exists_least (K := good i) β (isCompact_of_le 2 (isClosed_integral.and <|
    (isClosed_all fun _ => isClosed_all fun _ => isClosed_le (by fun_prop) continuous_const).and <| isClosed_all fun j => isClosed_all fun _ =>
      (isClosed_le (by fun_prop) continuous_const).and (isCompact_multiples.isClosed.preimage ((continuous_apply j).snd.sub continuous_const)))
    fun x m => ⟨m.1, fun j => by have := m.2.1 j; have := (m.2.2 j · |>.1); grind only [abs_le]⟩)
    ⟨_, (isVec_single i).int, fun j l => by simp [l.ne]; positivity, fun j _ => by by_cases e : j = i <;> simp [e, zδ.le]⟩
  choose X dX hX using fun k => h.exists_least β (isCompact_bad k) ⟨fun _ => (2⁻¹, 0), fun _ => zero_mem _,
    fun j => by split_ifs <;> norm_num; linarith [n.cast_nonneg (α := ℝ)], ⟨k, self_mem_Ici⟩, .inl (by norm_num)⟩
  refine ⟨fun p => C * Finset.univ.inf' Finset.univ_nonempty fun k => (Finset.Iic k).inf' Finset.nonempty_Iic fun i => X k p - Y i p,
    .const_mul (.inf' _ fun k => .inf' _ fun i => (dX k).sub (dY i)) C, ?_⟩
  have upper {c : Chain n} {s v} (m : v ∈ c.fwd.stab s) (z : β (-v) = 0) : c.G (β - Test.translate v β) ≤ c.upto s β := by
    rw [G_eq_upto (s := s) (integral_sub_translate ..) fun b => by rw [green_sub, integral_translate_of_map (m s b le_rfl), sub_self], map_sub,
      c.upto_of_zero (φ := Test.translate v β) (by simpa)]
    exact sub_le_self _ (integral_nonneg fun _ => H.nonneg _)
  have lower {c : Chain n} {s v} (b : IsBall c.fwd.1 s) (z : ∀ x ∈ c.fwd.stab s, β (x - v) = 0) : c.upto s β ≤ c.G (β - Test.translate v β) :=
    (upto_eq b (by simp +contextual [z])).trans_le (upto_le_G (s := s) (integral_sub_translate ..) fun _ => translate_le H.even H.definite v)
  refine ⟨fun p w z pos => ?_, ?_⟩
  · dsimp only at pos
    generalize e : ((Finset.univ : Finset (Fin n)).inf' _ _ : ℝ) = A at pos
    replace pos := pos_of_mul_pos_right pos zC.le
    have gap := e.ge
    simp only [Finset.le_inf'_iff, Finset.mem_univ, Finset.mem_Iic, true_imp_iff] at gap
    have mono := strictMono_upto (c := c p) H.nonneg H.zero
    choose y hy using fun k => surjective_upto (c := c p) H.nonneg H.zero (partialSups (Y · p) k + A / 3)
    choose d hd using fun k => surjective_upto (c := c p) H.nonneg H.zero (partialSups (Y · p) k + A / 2)
    dsimp only at hy hd
    have my : Monotone y := fun i j l => mono.le_iff_le.1 (by simpa only [hy, add_le_add_iff_right] using (partialSups (Y · p)).monotone l)
    have lt (i) : y i < d i := mono.lt_iff_lt.1 (by linarith [hy i, hd i])
    have clean (k) (v) (m : v ∈ bad k) : v ∉ (c p).fwd.stab (d k) := fun s => by
      linarith [hd k, (hX k p).1 ⟨v, m, rfl⟩, partialSups_le (Y · p) k (X k p - A) fun i l => by linarith [gap k i l], upper s (by_contra fun z => by
        obtain ⟨j, a⟩ := m.2.2
        have := H.mem (H.even v ▸ z) j
        linarith [a.resolve_right (not_not.2 this.2)])]
    let t (i) := Classical.epsilon fun x => Std ε 2 i x ∧ x ∈ (c p).fwd.stab (y i)
    have key (i) : Std ε 2 i (t i) ∧ t i ∈ (c p).fwd.stab (y i) ∧ Disjoint (Bars.points (c p) (d i)) (triangularExceptionalSet n i) ∧ ∀ a ≤ y i, IsBall (c p).fwd.1 a := by
      induction i using WellFoundedLT.induction with | _ i ih
      have B (a) (l : a ≤ d i) := isBall_of_clean w z le (fun j l => (ih j l).imp_right (.imp_right And.right)) fun v m s => clean i v m (stab_mono _ l s)
      refine and_assoc.1 ⟨Classical.epsilon_spec (p := fun x => Std ε 2 i x ∧ x ∈ (c p).fwd.stab (y i)) ?_,
        disjoint_left.2 fun v a b => clean i v (triangularExceptionalSet_subset b) (w.mem_stab (B _ le_rfl) a), fun a l => B a (l.trans (lt i).le)⟩
      obtain ⟨_, ⟨v, g, rfl⟩, l⟩ := (isGLB_lt_iff (hY i p)).1 (by linarith [hy i, le_partialSups (Y · p) i] : Y i p < (c p).upto (y i) β)
      obtain ⟨x, m, ne⟩ := not_forall₂.1 (mt (lower (B _ (lt i).le)) l.not_ge)
      have near := H.mem ne
      simp only [mem_ofPred, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, abs_lt] at near
      refine ⟨x, ⟨integral_iff.1 fun j => by simpa using add_mem (int_of_even (near j).2) (g.1 j), fun j l => ?_, fun j l => ?_,
        fun j l => by simpa using add_mem (near j).2 (g.2.2 j l).2⟩, m⟩ <;> rw [real_apply, abs_lt] <;> constructor
      all_goals first | linarith [(near j).1, abs_le.1 (g.2.1 j l)] | linarith [(near j).1, abs_le.1 (g.2.2 j l).1]
    exact (std ⟨(key · |>.1), my, lt, (Bars.points_of_stab <| key · |>.2.1), (key · |>.2.2.1)⟩ w z).imp_right (.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  filter_upwards [compare, eventually_moves zδ 1, eventually_inv (eventually_moves zδ (2 * n + 2))] with g compare fwd bwd p ρ T bar
  simp only [← div_le_iff₀' zC, Finset.le_inf'_iff, Finset.mem_Iic]
  intro k _ i ik
  obtain ⟨a, b, ab, B, A, le⟩ := bar k
  have one : ρ / C ≤ (c p).upto b β - (c p).upto a β := (div_le_iff₀' zC).2 <| le.trans <| (upto_sub _ ab _).trans_le <|
    (Bars.integral_le_real (Radii.integrates _ a b) (isCompact_brick 1) cube_le fun x z => (of_cube z).imp_right (fun h j => (h j).le)).trans (compare _ ab)
  refine one.trans (sub_le_sub ((hX k p).2 (forall_mem_image.2 fun v mv => lower (by simpa using isBall_smul (T.ball b) (up g)) fun x m => by_contra fun z => ?_)) ?_)
  · have near := H.mem z
    simp only [mem_ofPred, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub] at near
    have move := bwd x fun j => by have := le_of_bad mv j; have := (near j).1; grind only [abs_le, abs_lt]
    have int : Integral ((up g⁻¹).1 *ᵥ x) := integral_up.2 fun j => by simpa using add_mem (int_of_even (near j).2) (mv.1 j)
    obtain ⟨j, odd⟩ := mv.2.2
    have z := mem_null.1 (A.small (x := (up g⁻¹).1 *ᵥ x) (map_inv up g ▸ ((c p).carries_smul _).mem_stab m) int (fun j l => by
      have := (mv.2.1 j).trans_eq (ite_eq_right (not_lt.2 l)); have := (near j).1; have := move j; grind only [abs_le, abs_lt]) j j.2)
    have := move j; have := (near j).1; have := z.1
    have := odd.resolve_right (not_not.2 (by simpa [up_mulVec, -map_inv] using sub_mem z.2 (near j).2))
    grind only [le_abs, abs_lt]
  obtain ⟨t, m, v, lo⟩ := (B.mono (l := i + 1) le_rfl).reduced
  have move := fwd t fun j => (lt_or_ge j i).elim (by linarith [lo j ·]) fun l => by rw [v.real l]; split_ifs <;> simp
  refine ((hY i p).1 ⟨(up g).1 *ᵥ t, ⟨integral_up.2 v.int, fun j l => ?_, fun j l => ⟨v.real l ▸ (move j).le, ?_⟩⟩, rfl⟩).trans
    (upper (mem_stab_moved.1 m) (by_contra fun z => ?_))
  · have := move j; have := lo j l; grind only [abs_le, abs_lt]
  · simpa [up_mulVec, Pi.single_apply, apply_ite Prod.snd] using (mem_null.1 (v.sub_mem (isVec_single i) l)).2
  · have := (H.mem (H.even _ ▸ z) i).1; have := move i; have := v.real le_rfl; grind only [abs_lt]

end FormsAsCovers.Boundary.Lower
