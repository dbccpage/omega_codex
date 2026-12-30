import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ClassFormula
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.GreenSeries
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.FlatBound

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Tests Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size Jet jet poly poly_mem)
open FormsAsCovers.Infinity.True hiding Fit HasNormsOnClassAndDivisor Pulls
open FormsAsCovers.Infinity.True.Single
open MvPolynomial (X)
open Real (exp exp_pos)
open Newton (tw)
variable {P ι : Type} {Y : Space P} {m q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V W D E G : P → ℝ} {π : Patches P} {y₀ η a b c d K R : ℝ} {Ω Ω' : Set P}
  {ζ ξ : ℕ → Tests.Poly P} {A : ι → Norm.Atlas (m + 2) F.toFibre} {ω : ι → Point (m + 2) → Jet (m + 2)} {g : F.coords}

variable (F Z τ W a b Ω ζ) in
structure HasDecayingNorms : Prop where
  mem (j) : ζ j ∈ F.polys
  le (N : ℕ) : ∀ ε > 0, ∀ᶠ j in atTop, ∀ U k, IsFinite F τ U → Level F W k U → (∀ᶠ p in U, p ∈ Ω) → ‖(long N F Z).cls (F.near F.z U) (ζ j)‖ ≤ a / (N + 1) + b + ε

theorem le_level {U} {l k : ℕ} (level : Level F W k U) (h : ∀ᶠ p in U, l * F.z p < W p) : l ≤ k :=
  let ⟨p, a, b⟩ := (h.and level).exists; Nat.le_of_lt_succ (mod_cast lt_of_mul_lt_mul_right (a := F.z p) (a.trans_le b.2) (F.nonneg p))

theorem exists_decay (q : ℕ) : ∃ C > 0, ∀ l : ℕ, exp (-l / 2) * (l + 2) ^ q ≤ C * exp (-l / 4) := by
  obtain ⟨C, pC, h⟩ := exists_exp_le (q * 2)
  refine ⟨C + 1, by positivity, fun l => ?_⟩
  have := (h l).trans (div_le_self pC.le (by linarith [l.cast_nonneg (α := ℝ)]))
  rw [show exp (-l / 2) = exp (-l / 4) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf] at this ⊢
  rw [pow_mul, ← mul_pow] at this
  grw [← show exp (-l / 4) * (l + 2) ^ q ≤ C + 1 by nlinarith]; linarith

theorem exists_faded {Φ} (s : Sound q F Z τ V W (E ⊔ 0) π K) (pt : Pointwise m F Z τ V W π Φ) (steps : Steps F Z W (E ⊔ 0) π ζ) {ε} (pε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ N : ℕ, ∀ᶠ j in atTop, ∀ U, ∀ k ≥ l₀, Level F W k U → F.cls (F.near F.z U) (X (E ⊔ 0)) = 0 →
    ‖(long N F Z).cls (F.near F.z U) (ζ j)‖ ≤ ε / (N + 1) := by
  obtain ⟨B, pB, steps⟩ := steps
  obtain ⟨l₀, first⟩ := (eventually_inv (show 0 < ε / (2 * B) by positivity)).exists
  refine ⟨l₀, fun N => ?_⟩
  obtain ⟨δ, pδ, eδ⟩ : ∃ δ > 0, ε / (N + 1) = δ + (δ + δ) := ⟨ε / (N + 1) / 3, by positivity, by ring⟩
  obtain ⟨I, tail⟩ := (s.tidy.summable.mul_right (F.R * fee F)).vanishing (Iic_mem_nhds pδ)
  obtain ⟨S, pS, total⟩ := s.exists_sum 0
  filter_upwards [eventually_ge_atTop N, eventually_inv (div_pos pδ pB),
    eventually_forall_ge_atTop.2 ((eventually_inv (show 0 < δ / (S + 1) by positivity)).and (I.eventually_all.2 fun i _ => s.based_decay pt i 1))]
    with j big small cycles U k le level on
  obtain ⟨l, late, ξ, mem, e, -, step⟩ := steps j
  have upto : π.upto (E ⊔ 0) (2 * l + 5) ∈ F.polys := sum_mem fun i _ => F.polys.smul_mem (s.tidy.bounded_cycle i).mem _
  rw [pow_one] at first small; rw [e]
  obtain top | deep := le_or_gt k l
  · obtain ⟨Q, -, -, rest⟩ := step.rest N U top level
    rw [map_sub, map_mul, cls_long (Setup.X_mem s.tame) (zero_mem _) (on.trans (map_zero _).symm), map_zero, zero_mul, sub_zero] at rest
    grw [rest, div_eq_mul_one_div B, ← show l₀ ≤ k from le, first, show (1 / (l + 2) : ℝ) ≤ 1 / (N + 1) by gcongr; exacts [big.trans late, one_le_two]]
    exact le_of_eq (by field_simp; ring)
  obtain ⟨inv, cycles⟩ := cycles k (by omega)
  rw [map_add, eδ]
  refine norm_add_le_of_le ((step.far N U (level.mono fun p h => h.1.trans_le' (by have : 0 ≤ F.z p := F.nonneg p; gcongr))).trans
    (by grw [div_eq_mul_one_div B, ← show j ≤ l from late, small, mul_div_cancel₀ _ pB.ne'])) ((norm_long upto).trans ?_)
  simp only [Patches.upto, map_sum, map_smul]
  rw [← sum_inter_add_sum_sdiff _ I]
  refine norm_add_le_of_le ((norm_sum_le_of_le (n := fun i => |π.c i| * (i + 2) ^ 0 * (δ / (S + 1))) _ fun i m => ?_).trans ?_)
    ((norm_sum_le_of_le _ fun i _ => ?_).trans (tail _ sdiff_disjoint))
  · have := (cycles i (mem_inter.1 m).2 U level).choose_spec.2
    simp only [map_sub, map_sum, map_mul (F.cls _), on, zero_mul, sum_const_zero, sub_zero] at this
    grw [norm_smul, this, inv]; simp
  · grw [← sum_mul, (total _).trans (lt_add_one S).le, mul_div_cancel₀ _ (by positivity)]
  · grw [norm_smul, (s.tidy.bounded_cycle i).cls, Real.norm_eq_abs]; apply le_of_eq; ring

theorem eventually_multiple {Φ} (s : Sound q F Z τ V W D π K) (pt : Pointwise m F Z τ V W π Φ) (i r : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ U, Level F W l U → ∃ c : ℝ, |c| ≤ 1 ∧ ‖F.cls (F.near F.z U) (π.cycle D i - c • (X D * π.Θ i))‖ ≤ 1 / (l + 2) ^ r := by
  obtain ⟨B, -, green⟩ := pt.green (2 * q + r)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B, eventually_gt_atTop i] with l late lt U level
  obtain off | inV := (s.inside_or U).symm
  · exact ⟨0, by simp, by rw [zero_smul, sub_zero, s.cycle_zero off (s.tidy.tame_patch i), norm_zero]; positivity⟩
  obtain ⟨G, green⟩ := green (l + 1) 1 one_pos
  obtain ⟨t, one, tight, -⟩ := (green l l.lt_succ_self U level inV).1.close late
  obtain ⟨g, eq, base, dom⟩ := s.cutoff l
  have near : F.z * g.1 =ᶠ[F.near F.z U] D := eq ▸ s.tidy.trim_eq (level.mono fun _ => And.right)
  refine ⟨t i, one i, ?_⟩
  refine (congrArg _ ?_).trans_le ((tight i lt (R := (l + 2) ^ q * (l + 2) ^ q) (sized_mono base.1 (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [l.cast_nonneg (α := ℝ)]))))
    (eq ▸ s.tidy.trim_nonneg l) (eq.trans_le (inf_le_left.trans s.tidy.le)) ((dom i).mono (by gcongr))).trans
      (le_of_eq (by field_simp; ring)))
  simp only [map_sub, Patches.cycle, map_mul (F.cls _), map_smul, ← co_apply, Near.Arch.cls_congr near g.2.one s.tame,
    Near.Arch.cls_congr (EventuallyEq.rfl.mul (near.inf .rfl)) (MvPolynomial.X_mem_supported.1 (dom i).mem) (s.tidy.tame_patch i)]

variable (F Z τ V W D ζ a) in
def DecaysFlat (l : ℕ) : Prop := ∀ N : ℕ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ U k, IsFinite F τ U → Level F W k U → (∀ᶠ p in U, F.z p ≤ V p ∧ l * F.z p < W p) →
  F.cls (F.near F.z U) (X D) = 0 → ‖(long N F Z).cls (F.near F.z U) (ζ j)‖ ≤ a / (N + 1) + 0 + ε

variable [Fintype ι] (h : Charted Z τ V W y₀ η A) {f : ι → _} (shape : ∀ k, ∃ e, IsShape y₀ (A k) (f k) (ω k) e)
include h shape

theorem exists_frozen (q : ℕ) : ∃ B > 0, ∀ {k x l} {U : Ultrafilter P}, (A k).Converges U x → x ∈ (A k).Ω → Level F W l U → (∀ᶠ p in U, 0 < V p) → ∃ y, Same (A k).Γ x y ∧
    ∀ {g R G w ε} {θ : Jet (m + 2)}, OnBase Z g (R * (l + 2) ^ q) → (A k).Presents y G w → (A k).JetLE y (m + 1) (θ - jet w y) ε → θ.2 = (ω k y).2 ∨ θ.2 = -(ω k y).2 →
      HasScaleNormBound F Z U (poly (m := m + 1) g G - X (F.z * g.1) * frozen U G) (B * R * exp (-l / 4)) (B * R * (l + 2) ^ q * ε) := by
  choose e shape using shape
  obtain ⟨a, pa, low⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun k => (h.slender k).exists_low (h.fit k) h.one)).exists
  obtain ⟨C, pC, rest⟩ := exists_rest (n := m + 2) m F Z
  obtain ⟨r, top⟩ := (eventually_all.2 fun k => eventually_ge_atTop (e k)).exists
  obtain ⟨E, pE, decay⟩ := exists_decay (a * r + q)
  refine ⟨C * (E + 1), by positivity, fun {k x l U} conv mem level on => ?_⟩
  have one : (1 : ℝ) ≤ l + 2 := by linarith [l.cast_nonneg (α := ℝ)]
  obtain ⟨t, beside, small, -, low⟩ := low k conv mem level on
  obtain ⟨y, same, -, good, -⟩ := (shape k).good beside (le_trans (by simp) (le_self_pow₀ one pa)) low
  obtain ⟨u, factor, short⟩ := good.factor
  replace beside := beside.same (h.fit k) same
  refine ⟨y, same, fun {g R G w ε θ} base present near sign N => ?_⟩
  have pt := beside.pos; have := near.1.nonneg; have pR : 0 < R := pos_of_mul_pos_left base.pos (by positivity)
  replace rest {v c} := rest (converges_same conv same) beside.mem level.pos base (pow_pos pt 7) (pow_le_one₀ pt.le beside.one) beside.det_le.1 beside.det_le.2
    (by simpa only [← pow_mul] using h.narrow k y beside.mem beside.det t pt beside.eq) (a := v) (c := c) present near
  refine (sign.elim (fun e => rest (e.trans factor) short N) fun e => rest (v := -u) (by simp [e, factor]) (short · |>.neg) N).trans ?_
  grw [pow_le_of_le_one pt.le beside.one (by simp : 7 ≠ 0), small, pow_le_pow_right₀ (one_le_pow₀ one) (top k), mul_add]
  refine add_le_add (le_of_eq_of_le (b := C * R * (exp (-l / 2) * (l + 2) ^ (a * r + q)) / (N + 1)) (by ring) ?_) ?_
  · grw [decay, ← (lt_add_one E).le]; apply le_of_eq; ring
  · grw [← pE.le]; simp [mul_assoc]

theorem hasDecayingNorms_flat {Φ} (s : Sound q F Z τ V W (E ⊔ 0) π K) (pt : Pointwise m F Z τ V W π Φ) (steps : Steps F Z W (E ⊔ 0) π ζ) (computes : Computes m A τ V W (E ⊔ 0) ω ζ)
    (mem : ∀ j, ζ j ∈ F.polys) : ∃ B > 0, ∀ l : ℕ, DecaysFlat F Z τ V W (E ⊔ 0) (B * exp (-l / 4)) ζ l := by
  obtain ⟨B, pB, rest⟩ := exists_frozen h shape q
  refine ⟨B, pB, fun l N ε pε => ?_⟩
  obtain ⟨L, deep⟩ := exists_faded s pt steps (mul_pos pB (exp_pos (-l / 4)))
  filter_upwards [deep N, computes L (ε / (B * (L + 2) ^ q)) (by positivity)] with j deep computes U k fin level on flat
  obtain far | lt := le_or_gt L k
  · exact (deep U k far level flat).trans (by simp [pε.le])
  have lk : l ≤ k := le_level level (on.mono fun _ => And.right)
  replace computes := computes U fin ((on.and level).mono fun p h => ⟨h.1.1, h.2.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))⟩)
  by_cases! e : ∃ i, ∃ x ∈ (A i).Ω, (A i).Converges U x
  swap
  · grw [norm_long (mem j), computes.1 (⟨level.pos, e ·⟩), norm_zero]; positivity
  obtain ⟨i, x, in', conv⟩ := e
  obtain ⟨y, same, rest⟩ := rest conv in' level ((on.and level.pos).mono fun p h => h.2.trans_le h.1.1)
  obtain ⟨G, w, present, near, eq⟩ := computes.2 i y (mem_same (h.fit i) in' same) (converges_same conv same)
  obtain ⟨d, ed, base, -⟩ := s.cutoff k
  have here : F.z * d.1 =ᶠ[F.near F.z U] E ⊔ 0 := ed ▸ s.tidy.trim_eq (level.mono fun _ => And.right)
  refine ((rest (R := 1) (by rwa [one_mul]) present near (.inl rfl)).congr (sub_mem (poly_mem d G) (mul_mem (X_mem d.2.one) frozen_mem)) (mem j) ?_ N).trans ?_
  · rw [map_sub, map_mul, Near.Arch.cls_congr here d.2.one s.tame, flat, zero_mul, sub_zero, eq d here]
  grw [show -(k : ℝ) ≤ -l by gcongr, lt.le]; apply le_of_eq; field_simp; ring

omit h shape in
theorem hasDecayingNorms_tail {Good : Norm.Term F (m + 1) → Prop} (s : Sound q F Z τ V W D π K) (built : IsBuilt Good Z W D π ζ) {ε} (pε : 0 < ε) :
    ∀ᶠ I in atTop, ∃ l : ℕ, HasDecayingNorms F Z τ W 0 ε {p | l * F.z p < W p} (ζ · - π.upto D I) := by
  obtain ⟨B, pB, built⟩ := built
  obtain ⟨J, tail⟩ := (s.tidy.summable.mul_right (F.R * fee F)).vanishing (Iic_mem_nhds (half_pos pε))
  have upto I : π.upto D I ∈ F.polys := sum_mem fun i _ => F.polys.smul_mem (s.tidy.bounded_cycle i).mem _
  filter_upwards [tendsto_finset_range.eventually_ge_atTop J] with I big
  obtain ⟨L, l₁, l₂, l₃⟩ := ((eventually_ge_atTop I).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop B).and
    (((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_div_atTop B).eventually_le_const (half_pos pε)))).exists
  refine ⟨L, fun j => let ⟨_, _, _, m, e, _⟩ := built j; sub_mem (e ▸ add_mem m (upto _)) (upto I), fun N δ pδ => (eventually_ge_atTop L).mono fun j late U k _ level on => ?_⟩
  have Lk : L ≤ k := le_level level on
  obtain ⟨i, le, small⟩ : ∃ i ≥ I, ‖(long N F Z).cls (F.near F.z U) (ζ j - π.upto D i)‖ ≤ B / (L + 2) := by
    obtain ⟨l, jl, ξ, m, e, -, -, step, patchy⟩ := built j
    rw [e]
    obtain top | deep := le_or_gt k l
    · exact ⟨k, by omega, by grw [patchy N k top (l₂.trans (mod_cast Lk)) U level, Lk]⟩
    exact ⟨2 * l + 5, by omega, by grw [add_sub_cancel_right, step.far N U (level.mono fun p h => h.1.trans_le' (by have : 0 ≤ F.z p := F.nonneg p; gcongr)), late.trans jl]⟩
  have rest : ‖F.cls (F.near F.z U) (π.upto D i - π.upto D I)‖ ≤ ε / 2 := by
    rw [Patches.upto, Patches.upto, ← sum_sdiff_eq_sub (range_mono le), map_sum]
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans (tail _ (sdiff_disjoint.mono_right big))
    grw [map_smul, norm_smul, (s.tidy.bounded_cycle i).cls, Real.norm_eq_abs]; apply le_of_eq; ring
  grw [← sub_add_sub_cancel _ (π.upto D i), map_add, norm_add_le, small, norm_long (sub_mem (upto _) (upto _)), rest, zero_div]; linarith

omit h shape in
theorem exists_multiple {Good : Norm.Term F (m + 1) → Prop} {Φ} (s : Sound q F Z τ V W D π K) (pt : Pointwise m F Z τ V W π Φ) (built : IsBuilt Good Z W D π ζ) :
    ∃ S ≥ 0, ∀ ε > 0, ∃ L, ∀ N, ∀ᶠ j in atTop, ∀ U, ∀ k ≥ L, IsFinite F τ U → Level F W k U → ∃ Q ∈ F.polys, ‖F.cls (F.near F.z U) Q‖ ≤ S ∧
      ‖(long N F Z).cls (F.near F.z U) (ζ j - X D * Q)‖ ≤ ε := by
  obtain ⟨S, pS, total⟩ := s.exists_sum q
  obtain ⟨T, pT, sum⟩ := s.exists_sum 0
  refine ⟨S, pS, fun ε pε => ?_⟩
  have third : 0 < ε / 3 := by positivity
  obtain ⟨I, l, tail⟩ := (hasDecayingNorms_tail s built third).exists
  obtain ⟨L, deep⟩ := eventually_atTop.1 (((eventually_ge_atTop l).and (eventually_inv (show 0 < ε / 3 / (T + 1) by positivity))).and
    ((range I).eventually_all.2 fun i _ => s.based_decay pt i 1))
  refine ⟨L, fun N => (tail.2 N _ third).mono fun j tail U k le fin level => ?_⟩
  obtain ⟨⟨lk, inv⟩, based⟩ := deep k le
  choose! Q bound rest using fun i m => based i m U level
  have mem : ∑ i ∈ range I, π.c i • Q i () ∈ F.polys := sum_mem fun i m => F.polys.smul_mem (bound i m ()).1 _
  refine ⟨_, mem, by rw [map_sum]; exact (norm_sum_le_of_le _ fun i m => by grw [map_smul, norm_smul, (bound i m ()).2]; rfl).trans (total _), ?_⟩
  have : ‖F.cls (F.near F.z U) (π.upto D I - X D * ∑ i ∈ range I, π.c i • Q i ())‖ ≤ ε / 3 := by
    rw [Patches.upto, mul_sum, ← sum_sub_distrib, map_sum]
    refine (norm_sum_le_of_le (n := fun i => |π.c i| * (i + 2) ^ 0 * (ε / 3 / (T + 1))) _ fun i m => ?_).trans
      (by grw [← sum_mul, (sum _).trans (lt_add_one T).le, mul_div_cancel₀ _ (by positivity)])
    have := rest i m
    rw [Fintype.sum_unique] at this
    grw [mul_smul_comm, ← smul_sub, map_smul, norm_smul, this, inv]; simp
  grw [← sub_add_sub_cancel _ (π.upto D I), map_add, norm_add_le, tail U k fin level (level.mono fun p h => h.1.trans_le' (by have : 0 ≤ F.z p := F.nonneg p; gcongr)),
    norm_long (sub_mem (show π.upto D I ∈ F.polys from sum_mem fun i _ => F.polys.smul_mem (s.tidy.bounded_cycle i).mem _) (mul_mem (X_mem s.tame) mem)), this, zero_div]
  linarith

end FormsAsCovers.Summit.Exact
