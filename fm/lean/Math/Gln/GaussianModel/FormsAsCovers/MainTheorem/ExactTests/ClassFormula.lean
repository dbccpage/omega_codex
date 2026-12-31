import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PointsToComplexes

namespace FormsAsCovers.Infinity.True
open Tests Space Sheaves Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)
open Grand.Limit (Divisors IsConvex)
open Capelli (Mat)
variable {P : Type} {Y : Space P} {m l q : ℕ} {F : Setup Y} {Good : Term F (m + 1) → Prop} {Z : Y.Convex} {τ V W D : P → ℝ} {π : Patches P} {y₀ η K : ℝ}

variable (Good) in
def Enough {n} (A : Norm.Atlas n F.toFibre) : Prop := ∀ w, A.Piece (m + 1) w → ∃ G : List _, (∀ a ∈ G, Good a ∧ A.Vanishes a.f) ∧ ∀ x, A.Presents x G w

variable (Good Z V W π) in
def HasGreenApproximation (Φ : Ultrafilter P → ℝ → List (Term F (m + 1)) → Prop) : Prop := ∀ q : ℕ, ∃ B > 0, ∀ L : ℕ, ∀ ε > 0, ∃ G : List _, (∀ a ∈ G, Good a) ∧
  ∀ l < L, ∀ U, Level F W l U → (∀ᶠ p in U, F.z p ≤ 2 * V p) → IsGreen Z W π q B ε l U G ∧ Φ U ε G

def Freezes {ι : Type} {n} (A : ι → Norm.Atlas n F.toFibre) (ω : ι → Point n → Jet n) (U : Ultrafilter P) (ε : ℝ) (G : List (Term F (m + 1))) : Prop :=
  Follows A ω U ε G ∧ ((∀ k, (A k).Escapes F.z U) → frozen U G = 0) ∧
    ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → ∃ v, HasForm (A k) x (m + 1) (frozen U G) v ∧ Size ((A k).short x) (2 * (m + 1)) ((ω k x).1 - v) ε

variable (V W D π l) in
def IsFrozen (Φ : Ultrafilter P → ℝ → List (Term F (m + 1)) → Prop) (ζ : Tests.Poly P) : Prop := ∃ (g : F.coords) (G : List _), F.z * g.1 = trim F.z W D l ∧
  ζ = poly g G - π.upto (F.z * g.1) (2 * l + 5) + π.upto D (2 * l + 5) ∧ ∀ k < 2 * l + 5, ∀ U, Level F W k U → (∀ᶠ p in U, F.z p ≤ 2 * V p) → Φ U (1 / (l + 2)) G

variable (Good W D π l) in
def IsTrimmed (ξ : Tests.Poly P) : Prop :=
  ∃ (g : F.coords) (G : List _), F.z * g.1 = trim F.z W D l ∧ (∀ a ∈ G, Good a) ∧ ξ = poly g G - π.upto (F.z * g.1) (2 * l + 5)

variable (F Z W D π l) in
def IsNearlySumOfPatches (B : ℝ) (ζ : Tests.Poly P) : Prop := ∀ N, ∀ k ≤ l, B ≤ k → ∀ U, Level F W k U → ‖(long N F Z).cls (F.near F.z U) (ζ - π.upto D k)‖ ≤ B / (k + 2)

variable (Good Z W D π) in
def IsBuilt (ζ : ℕ → Tests.Poly P) : Prop := ∃ B > 0, ∀ j, ∃ l ≥ j, ∃ ξ ∈ F.polys,
  ζ j = ξ + π.upto D (2 * l + 5) ∧ IsTrimmed l Good W D π ξ ∧ ξ ∈ shallow Y F.z W (2 * l + 4) ∧ IsStep F Z W D π B l ξ ∧ IsNearlySumOfPatches l F Z W D π B (ξ + π.upto D (2 * l + 5))

section
variable {ι : Type} [Fintype ι] [Divisors P] (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (one : y₀ ≤ 1) (dV : V ∈ Y.Div) (rapid : Rapid q F π)
include hY one dV rapid

set_option maxHeartbeats 400000 in
theorem Enough.eventually_green {A : Norm.Atlas (m + 2) F.toFibre} {f ω b C} (enough : Enough Good A) (h : IsSlender A.At F.z τ V W y₀ η) (fit : Fit A y₀) (narrow : IsNarrow A Z.1)
    (shape : IsShape y₀ A f ω b) (real : ∀ x ∈ A.Ω, HasForm A x (m + 1) 0 (Complex.I • thomForm x))
    (covers : ∀ x ∈ A.points V, ∃ h : ℕ → Mat _ → ℝ, HasSum (fun i => π.c i * h i x.1) (f x.1).re ∧ ∀ i, Covers A V W π C x i (h i)) (k : ℕ) :
    ∀ᶠ B in atTop, ∀ L : ℕ, ∀ ε > 0, ∃ G : List (Term F (m + 1)), (∀ a ∈ G, Good a ∧ A.Vanishes a.f) ∧
      ∀ l < L, ∀ U, Level F W l U → (∀ᶠ p in U, F.z p ≤ 2 * V p) → ∀ x ∈ A.Ω, A.Converges U x →
        (∃ w, A.Presents x G w ∧ A.JetLE x (m + 1) (ω x - jet w x) ε) ∧ IsGreen Z W π k B ε l U G := by
  obtain ⟨a, low, pa⟩ := ((h.exists_low fit one).and (eventually_ne_atTop 0)).exists
  obtain ⟨l₀, late⟩ := eventually_atTop.1 ((eventually_tight hY h fit one shape dV rapid.tube real rapid.summable covers k).and (eventually_exp (a * b + k) one_pos))
  obtain ⟨E, pE, rest⟩ := exists_rest (n := m + 2) m F Z
  obtain ⟨S, pS, total⟩ := rapid.exists_sum q
  have := rate_pos (F := F)
  have two (l : ℕ) : (2 : ℝ) ≤ (l + 2) ^ a := le_trans (by simp) (le_self_pow₀ (by linarith [l.cast_nonneg (α := ℝ)]) pa)
  have pow (l k : ℕ) : (1 : ℝ) ≤ (l + 2) ^ k := one_le_pow₀ (by linarith [l.cast_nonneg (α := ℝ)])
  filter_upwards [eventually_ge_atTop (l₀ : ℝ), eventually_ge_atTop (rate F ^ (m + 1) + 1 + S), eventually_ge_atTop ((((l₀ + 2 : ℝ) ^ a) ^ b + 1) * rate F ^ (m + 1)),
    eventually_ge_atTop (E * (l₀ + 2) ^ (a * b + k))] with B b₀ b₁ b₂ b₃ L ε pε
  have lim := shape.limit (Z := V ⊓ ((L + 1 : ℝ) • F.z - W)) (pow (L + 1) a) fun x i => by
    obtain ⟨U, conv, on⟩ := exists_converges i
    obtain ⟨l, -, lt, level⟩ := exists_level (F := F) (W := W) (l := 0) (L := L + 1) (on.mono fun p q =>
      ⟨by simpa using (lt_min_iff.1 q).1.trans_le (h.le p), by simpa using (lt_min_iff.1 q).2.le⟩)
    obtain ⟨t, beside, -, small, low⟩ := low conv i.1 level (on.mono fun p q => (lt_min_iff.1 q).1)
    exact ⟨⟨t, beside⟩, small, low.trans' (by gcongr)⟩
  obtain ⟨w, piece, close⟩ := lim (min ε 1 / (L + 2) ^ k) (by positivity)
  obtain ⟨G, vanish, present⟩ := enough _ piece
  refine ⟨G, vanish, fun l lt U level on x mem conv => ?_⟩
  have inV : ∀ᶠ p in U, 0 < V p := (on.and level.pos).mono fun _ h => by linarith
  replace close (y) (i : y ∈ A.Ω) (conv : A.Converges U y) := (close y (conv.mem_points i ((inV.and level).mono fun p h => lt_min h.1 (by
    have : (l + 1 : ℝ) ≤ L := mod_cast lt
    dsimp; nlinarith)))).congr rfl (d := min ε 1 / (l + 2) ^ k) (by gcongr)
  have approx : Approx U A ω (frozen U G) (1 / (l + 2) ^ k) := fun y i conv =>
    ⟨_, hasForm_frozen conv i level.pos (present y), (close y i conv).val.of_le (by grw [min_le_right])⟩
  obtain ⟨t, beside, small, -, low⟩ := low conv mem level inV
  obtain ⟨y, same, -, good, -⟩ := shape.good beside (two l) low
  have conv' := converges_same conv same
  replace beside := beside.same fit same
  have pt := beside.pos
  refine ⟨⟨w, present x, (close x mem conv).congr rfl (by grw [min_le_left, ← pow, div_one])⟩, ?_, fun {g R} N base => ?_, fun le => ((late l (mod_cast b₀.trans le)).1 conv mem level on).imp fun s => .imp_right <| .imp_right fun h =>
    (h approx).trans (by grw [← b₁, ← show 0 ≤ S from pS]; apply le_of_eq; ring)⟩
  · obtain le | le := le_total l l₀
    · obtain ⟨v, form, size⟩ := approx y beside.mem conv'
      exact (form.norm_le conv' beside.mem level.pos (sub_sub_cancel (ω y).1 v ▸ good.value.sub size)).trans (by grw [← b₂, ← pow l k, div_one, le])
    obtain ⟨s, ls, -, h⟩ := (late l le).1 conv mem level on
    have := norm_add_le_of_le (h approx) ((norm_sum_le_of_le (f := fun i => F.cls (F.near F.z U) ((π.c i * s i) • π.Θ i)) (range l) fun i _ => by
      grw [map_smul, norm_smul, (rapid.bounded i).cls, Real.norm_eq_abs, abs_mul, ls, mul_one]).trans (total _))
    rw [← map_sum, ← map_add, sub_add_cancel] at this
    grw [this, ← pow l k, ← b₁]; simp
  obtain ⟨v, factor, size⟩ := good.factor
  have := base.pos
  have decay : t ^ 7 * ((l + 2) ^ a) ^ b ≤ (l₀ + 2) ^ (a * b + k) / (l + 2) ^ k := by
    grw [le_div_iff₀ (by positivity), pow_le_of_le_one pt.le beside.one (by simp), mul_assoc, ← pow_mul, ← pow_add]
    obtain le | le := le_total l l₀
    · grw [beside.one, le, one_mul]
    · grw [small, mul_comm, (late l le).2, ← pow]
  refine (rest conv' beside.mem level.pos base (pow_pos pt 7) (pow_le_one₀ pt.le beside.one) beside.det_le.1 beside.det_le.2
    (by simpa only [← pow_mul] using narrow y beside.mem beside.det t pt beside.eq) (present y) (close y beside.mem conv') factor size N).trans ?_
  grw [decay, min_le_left, ← b₃]; nth_grw 1 [le_mul_of_one_le_left pε.le (pow l₀ (a * b + k))]; apply le_of_eq; ring

theorem IsFibreComponentAtlas.greens {A : ι → Norm.Atlas (m + 2) F.toFibre} {f} {ω : ι → _} (tubed : IsFibreComponentAtlas A τ V W π f) (enough : ∀ j, Enough Good (A j)) (h : ∀ j, IsSlender (A j).At F.z τ V W y₀ η) (fit : ∀ j, Fit (A j) y₀)
    (narrow : ∀ j, IsNarrow (A j) Z.1) (shape : ∀ j, ∃ b, IsShape y₀ (A j) (f j) (ω j) b)
    (real : ∀ j, ∀ x ∈ (A j).Ω, HasForm (A j) x (m + 1) 0 (Complex.I • thomForm x)) : HasGreenApproximation Good Z V W π (Freezes A ω) := by
  intro k
  · obtain ⟨C, covers⟩ := tubed.covers
    choose b shape using shape
    obtain ⟨B, pB, all⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j =>
      (enough j).eventually_green hY one dV rapid (h j) (fit j) (narrow j) (shape j) (real j) (covers j) k)).exists
    refine ⟨B, pB, fun L ε pε => ?_⟩
    choose G vanish green using (all · L ε pε)
    have sum (φ : Term F (m + 1) → Tests.Poly P) : ((univ.toList.flatMap G).map φ).sum = ∑ j, ((G j).map φ).sum := by
      simp [List.flatMap_def, List.sum_flatten]
    refine ⟨univ.toList.flatMap G, fun a i => let ⟨j, _, i⟩ := List.mem_flatMap.1 i; (vanish j a i).1, fun l lt U level on => ?_⟩
    have off (j) (h : ∀ x ∈ (A j).Ω, ¬(A j).Converges U x) := dead level.pos fun a i => (vanish j a i).2 U ⟨level.pos, h⟩
    by_cases! e : ∃ j, ∃ x ∈ (A j).Ω, (A j).Converges U x
    · obtain ⟨j, x, mem, conv⟩ := e
      have only (i y) (m : y ∈ (A i).Ω) (c : (A i).Converges U y) : i = j :=
        let ⟨_, ⟨_, u, a⟩, _, v, b⟩ := ((c _ ((A i).isOpen.mem_nhds m)).and (conv _ ((A j).isOpen.mem_nhds mem))).exists; tubed.apart a b u v
      replace off (i) (ne : i ≠ j) := off i fun y m c => ne (only i y m c)
      have same (g) : F.cls (F.near F.z U) (poly g (univ.toList.flatMap G)) = F.cls (F.near F.z U) (poly g (G j)) := by
        rw [poly, sum, map_sum]; exact Fintype.sum_eq_single j fun i ne => (off i ne).2 g
      have ice : frozen U (univ.toList.flatMap G) = frozen U (G j) := (sum _).trans (Fintype.sum_eq_single j fun i ne => (off i ne).1)
      refine ⟨(green j l lt U level on x mem conv).2.congr ice same, ⟨fun e => ((e j).2 x mem conv).elim, fun i y m c => ?_⟩, fun e => ((e j).2 x mem conv).elim, fun i y m c => ?_⟩
      all_goals obtain rfl := only i y m c; obtain ⟨w, a, b⟩ := (green i l lt U level on y m c).1
      exacts [⟨G i, w, a, b, same⟩, ⟨_, ice ▸ hasForm_frozen c m level.pos a, b.1⟩]
    have zero (g) : F.cls (F.near F.z U) (poly g (univ.toList.flatMap G)) = 0 := by rw [poly, sum, map_sum]; exact sum_eq_zero fun j _ => (off j (e j)).2 g
    exact ⟨IsGreen.congr (G := []) ⟨by simpa [frozen] using pB.le, fun N b => by have := b.pos; simp [frozen, poly]; positivity,
      fun _ => ⟨0, by simp, fun i _ => tight_off (tubed.escape i U ⟨level.pos, l + 2, level.mono fun p h => by push_cast; linarith⟩ on
        fun j => ⟨(on.and level.pos).mono fun _ h => by linarith, e j⟩) (by positivity), by simp [frozen]; positivity⟩⟩
      ((sum _).trans (sum_eq_zero fun j _ => (off j (e j)).1)) fun g => (zero g).trans (map_zero _).symm, ⟨fun _ => zero, fun j x i c => (e j x i c).elim⟩,
      fun _ => (sum _).trans (sum_eq_zero fun j _ => (off j (e j)).1), fun j x i c => (e j x i c).elim⟩

end

set_option maxHeartbeats 800000 in
theorem Sound.exists_trimmed {Φ} (s : Sound q F Z τ V W D π K) (greens : HasGreenApproximation Good Z V W π Φ) : ∃ B > 0, ∀ᶠ l : ℕ in atTop, ∃ ζ ∈ F.polys,
    (IsTrimmed l Good W D π ζ ∧ IsFrozen l V W D π Φ (ζ + π.upto D (2 * l + 5))) ∧
    IsNearlySumOfPatches l F Z W D π B (ζ + π.upto D (2 * l + 5)) ∧
    (((∀ i, (π.Θ i).IsHomogeneous (m + 1)) → ζ.IsHomogeneous (1 + (m + 1))) ∧ ζ ∈ vertical F.z) ∧
    IsStep F Z W D π B l ζ ∧ IsShallow F V W D Φ l (ζ + π.upto D (2 * l + 5)) ∧ ∀ N : ℕ,
    IsCorrection (long N F Z) τ W D Empty.elim π K B (B * (1 / (N + 1) + 1 / (l + 2))) l (2 * l + 5) ζ := by
  obtain ⟨B, pB, green⟩ := greens (2 * q + 1)
  obtain ⟨S, pS, total⟩ := s.exists_sum (3 * q + 1)
  have one (l : ℕ) : (1 : ℝ) ≤ l + 2 := by linarith [l.cast_nonneg (α := ℝ)]
  have total' (k) (le : k ≤ 3 * q + 1) (I : Finset ℕ) : ∑ i ∈ I, |π.c i| * (i + 2) ^ k ≤ S := (total I).trans' (by gcongr; exact one _)
  have := local_to_sheaf_const_pos F; have := F.one_le; have dz := s.band.dz; have dW := s.band.dW
  obtain ⟨C, pC, C₁, C₂⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (B + 2 + S + S)).and (eventually_ge_atTop (2 * B + (F.R * fee F * B + S + S))))).exists
  refine ⟨C, pC, (tendsto_natCast_atTop_atTop.eventually_ge_atTop B).mono fun l late => ?_⟩
  obtain ⟨G, good, green⟩ := green (2 * l + 5) (1 / (l + 2)) (by positivity)
  obtain ⟨g, eq, base, dom⟩ := s.cutoff l
  have pos : 0 ≤ F.z * g.1 := eq ▸ s.tidy.trim_nonneg l
  have below : F.z * g.1 ≤ D := eq.trans_le inf_le_left
  have le := below.trans s.tidy.le
  have tame (i) : π.w i * (F.z * g.1 ⊓ π.e i) ∈ F.Tame := MvPolynomial.X_mem_supported.1 (dom i).mem
  have mem : π.upto (F.z * g.1) (2 * l + 5) ∈ F.polys := sum_mem fun i _ => F.polys.smul_mem (mul_mem (dom i).mem (s.bounded i).mem) _
  have null {L} (e : F.z * g.1 =ᶠ[L] 0) : F.cls L (poly g G) = 0 := by rw [poly_congr (h := 0) (by simpa), cls_poly]; simp
  have cases (U : Ultrafilter P) {j : ℕ} (on : ∀ᶠ p in U, j * F.z p < W p) :
      F.z * g.1 =ᶠ[F.near F.z U] 0 ∨ ∃ k ≥ j, (k ≤ 2 * l + 5 ∧ Level F W k U) ∧ IsGreen Z W π (2 * q + 1) B (1 / (l + 2)) k U G := by
    obtain off | inV := (s.inside_or U).symm
    · exact .inl (off.mono fun p e => le_antisymm ((below p).trans e.le) (pos p))
    obtain top | deep := U.em fun p => W p ≤ (2 * l + 5 : ℕ) * F.z p
    · exact .inr ((exists_level (on.and top)).imp fun k h => ⟨h.1, ⟨h.2.1.le, h.2.2⟩, (green k h.2.1 U h.2.2 inV).1⟩)
    exact .inl ((near_of (E := W - (2 * l + 4 : ℝ) • F.z) (by divisor) (deep.mono fun p h => by push_cast at h; dsimp; linarith)).mono fun p h =>
      eq ▸ s.tidy.trim_zero fun _ => (sub_pos.1 h).le)
  have same {L} (near : F.z * g.1 =ᶠ[L] D) : F.cls L (poly g G - π.upto (F.z * g.1) (2 * l + 5) + π.upto D (2 * l + 5)) = F.cls L (poly g G) := by
    have this (i) := Near.Arch.cls_congr (EventuallyEq.rfl.mul (near.inf .rfl)) (tame i) (s.tidy.tame_patch i)
    simp only [map_add, map_sub, Patches.upto, Patches.cycle, map_sum, map_smul, map_mul (F.cls _), this, sub_add_cancel]
  have far (N) (U : Ultrafilter P) (deep : ∀ᶠ p in U, l * F.z p < W p) : ‖(long N F Z).cls (F.near F.z U) (poly g G - π.upto (F.z * g.1) (2 * l + 5))‖ ≤ C / (l + 2) := by
    obtain off | ⟨k, lk, ⟨short, -⟩, h⟩ := cases U deep
    · refine (norm_long (sub_mem (poly_mem _ _) mem)).trans ?_
      simp only [map_sub, null off, Patches.upto, map_sum, map_smul, s.cycle_zero off (tame _), smul_zero, sum_const_zero, sub_self, norm_zero]; positivity
    obtain ⟨t, -, tight, close⟩ := h.close (late.trans (mod_cast lk))
    have a := norm_mul_le_of_le ((bounded_X base.one base.pos).cls (F.near F.z U)) close
    have b := norm_sum_le_of_le (n := fun i => |π.c i| * (i + 2) ^ 0 / (k + 2)) (range k) (f := fun i => π.c i • (F.cls (F.near F.z U) (π.cycle (F.z * g.1) i) -
        t i • (F.co (F.near F.z U) g * F.cls (F.near F.z U) (π.Θ i)))) fun i lt => by
      grw [norm_smul, tight i (mem_range.1 lt) (R := (k + 2) ^ q * (k + 2) ^ q) (sized_mono base.1 (by grw [show l ≤ k from lk]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one k))))
        pos le ((dom i).mono (by gcongr; exact (mem_range.1 lt).le)), Real.norm_eq_abs]
      exact le_of_eq (by field_simp; ring)
    have c := norm_sum_le_of_le (n := fun i => |π.c i| * (i + 2) ^ (3 * q + 1) / (k + 2)) (Ico k (2 * l + 5))
        (f := fun i => π.c i • F.cls (F.near F.z U) (π.cycle (F.z * g.1) i)) fun i lt => by
      grw [norm_smul, Patches.cycle, ((dom i).mul (s.bounded i)).cls, show l ≤ k from lk, (mem_Ico.1 lt).1, Real.norm_eq_abs]
      exact le_of_eq (by field_simp; ring)
    grw [← sum_div, total' 0 (by omega)] at b; grw [← sum_div, total] at c
    have := norm_add_le_of_le (h.rest N base) ((norm_long (sub_mem (mul_mem (X_mem g.2.one) (frozen_mem (U := U) (G := G))) mem)).trans
      ((congrArg _ (by
        simp only [Patches.upto, ← sum_range_add_sum_Ico _ short, map_sub, map_add, map_mul (F.cls _), map_sum, map_smul, co_apply, mul_sub, mul_sum, mul_smul_comm, smul_sub,
          sum_sub_distrib, mul_smul]; abel)).trans_le (norm_sub_le_of_le (norm_sub_le_of_le a b) c)))
    rw [← map_add, sub_add_sub_cancel] at this
    refine this.trans (le_trans (b := C / (k + 2)) ?_ (by gcongr))
    grw [div_le_one_of_le₀ (one l) (by positivity), div_le_one_of_le₀ (a := 1) (b := (N + 1 : ℝ)) (by simp) (by positivity), show l ≤ k from lk, ← C₂,
      pow_le_pow_right₀ (one k) (by omega : q ≤ 2 * q)]
    exact le_of_eq (by field_simp; ring)
  have rest (N U) {k} (lk : k ≤ l) (level : Level F W k U) : ∃ Q ∈ F.polys, ‖F.cls (F.near F.z U) Q‖ ≤ C ∧ ‖(long N F Z).cls (F.near F.z U)
      (poly g G - π.upto (F.z * g.1) (2 * l + 5) + π.upto D (2 * l + 5) - X D * Q)‖ ≤ C / (k + 2) * (1 / (N + 1) + 1 / (l + 2)) := by
    have near : F.z * g.1 =ᶠ[F.near F.z U] D := eq ▸ s.tidy.trim_eq (level.mono fun p h => by have : 0 ≤ F.z p := F.nonneg p; grw [h.2, lk])
    have mem' := add_mem (sub_mem (poly_mem g G) mem) (show π.upto D (2 * l + 5) ∈ _ from sum_mem fun i _ => F.polys.smul_mem (s.tidy.bounded_cycle i).mem _)
    obtain off | inV := (s.inside_or U).symm
    · refine ⟨0, zero_mem _, by simpa using pC.le, ?_⟩
      grw [mul_zero, sub_zero, norm_long mem', same near, null (near.trans off), norm_zero]; positivity
    have h := (green k (by omega) U level inV).1
    obtain ⟨d, ed, base, -⟩ := s.cutoff k
    have near' : F.z * d.1 =ᶠ[F.near F.z U] D := ed ▸ s.tidy.trim_eq (level.mono fun _ => And.right)
    refine ⟨_, frozen_mem, h.bound.trans (by linarith), (congrArg _ (cls_long (sub_mem mem' (mul_mem (X_mem s.tame) frozen_mem))
      (sub_mem (poly_mem d G) (mul_mem (X_mem d.2.one) frozen_mem)) ?_)).trans_le ((h.rest N base).trans ?_)⟩
    · rw [map_sub, same near, map_sub, map_mul, map_mul, poly_congr (near.trans near'.symm), Near.Arch.cls_congr near' d.2.one s.tame]
    gcongr ?_ * _
    grw [← pow_le_pow_right₀ (one k) (by omega : q + 1 ≤ 2 * q + 1), ← show B ≤ C by linarith]; exact le_of_eq (by field_simp; ring)
  have patchy : IsNearlySumOfPatches l F Z W D π C (poly g G - π.upto (F.z * g.1) (2 * l + 5) + π.upto D (2 * l + 5)) := fun N k lk big U level => by
    have near : F.z * g.1 =ᶠ[F.near F.z U] D := eq ▸ s.tidy.trim_eq (level.mono fun p h => by have : 0 ≤ F.z p := F.nonneg p; grw [h.2, lk])
    have upto I : π.upto D I ∈ F.polys := sum_mem fun i _ => F.polys.smul_mem (s.tidy.bounded_cycle i).mem _
    have mem' := sub_mem (add_mem (sub_mem (poly_mem g G) mem) (upto (2 * l + 5))) (upto k)
    obtain off | inV := (s.inside_or U).symm
    · grw [norm_long mem', map_sub, same near]
      simp only [null (near.trans off), Patches.upto, map_sum, map_smul, s.cycle_zero off (s.tidy.tame_patch _), smul_zero, sum_const_zero, sub_self, norm_zero]; positivity
    obtain ⟨t, -, tight, close⟩ := (green k (by omega) U level inV).1.close (by linarith)
    obtain ⟨d, ed, base, dom⟩ := s.cutoff k
    have near' : F.z * d.1 =ᶠ[F.near F.z U] D := ed ▸ s.tidy.trim_eq (level.mono fun _ => And.right)
    have a := norm_mul_le_of_le ((bounded_X base.one base.pos).cls (F.near F.z U)) close
    have b := norm_sum_le_of_le (n := fun i => |π.c i| * (i + 2) ^ 0 / (k + 2)) (range k) (f := fun i => π.c i • (F.cls (F.near F.z U) (π.cycle (F.z * d.1) i) -
        t i • (F.co (F.near F.z U) d * F.cls (F.near F.z U) (π.Θ i)))) fun i lt => by
      grw [norm_smul, tight i (mem_range.1 lt) (R := (k + 2) ^ q * (k + 2) ^ q) (sized_mono base.1 (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one k))))
        (ed ▸ s.tidy.trim_nonneg k) (ed.trans_le (inf_le_left.trans s.tidy.le)) ((dom i).mono (by gcongr; exact (mem_range.1 lt).le)), Real.norm_eq_abs]
      exact le_of_eq (by field_simp; ring)
    grw [← sum_div, total' 0 (by omega)] at b
    have cycle i : F.cls (F.near F.z U) (π.cycle (F.z * d.1) i) = F.cls (F.near F.z U) (π.cycle D i) := by
      simp only [Patches.cycle, map_mul (F.cls _), Near.Arch.cls_congr (EventuallyEq.rfl.mul (near'.inf .rfl)) (MvPolynomial.X_mem_supported.1 (dom i).mem) (s.tidy.tame_patch i)]
    rw [cls_long mem' (sub_mem (poly_mem d G) (upto k)) (by rw [map_sub, same near, map_sub, poly_congr (near.trans near'.symm)]),
      ← sub_add_sub_cancel _ (X (F.z * d.1) * frozen U G), map_add]
    refine (norm_add_le_of_le ((green k (by omega) U level inV).1.rest N base)
      ((norm_long (sub_mem (mul_mem (X_mem d.2.one) frozen_mem) (upto k))).trans ((congrArg _ ?_).trans_le (norm_sub_le_of_le a b)))).trans ?_
    · simp only [Patches.upto, map_sub, map_mul (F.cls _), map_sum, map_smul, co_apply, mul_sub, mul_sum, mul_smul_comm, smul_sub, sum_sub_distrib, mul_smul, cycle]; abel
    grw [div_le_one_of_le₀ (one l) (by positivity), div_le_one_of_le₀ (a := 1) (b := (N + 1 : ℝ)) (by simp) (by positivity), ← show 2 * B + (F.R * fee F * B + S) ≤ C by linarith, pow_le_pow_right₀ (one k) (by omega : q ≤ 2 * q)]
    exact le_of_eq (by field_simp; ring)
  refine ⟨poly g G - π.upto (F.z * g.1) (2 * l + 5), sub_mem (poly_mem _ _) mem, ⟨⟨g, G, eq, good, rfl⟩, g, G, eq, rfl, fun k lt U a b => (green k lt U a b).2⟩,
    patchy, plain_correction g G s.tube _, ⟨far, rest⟩, fun k le U level on =>
    have near : F.z * g.1 =ᶠ[F.near F.z U] D := eq ▸ s.tidy.trim_eq (level.mono fun p h => by have : 0 ≤ F.z p := F.nonneg p; grw [h.2, le])
    ⟨G, (green k (by omega) U level on).2, fun d e => (same near).trans (poly_congr (near.trans e.symm) G)⟩, fun N => ⟨polys_long (sub_mem (poly_mem _ _) mem), sub_mem
    (list_sum_mem (List.forall_mem_map.2 fun b _ => Ideal.mul_mem_right _ _ (X_mem_shallow (tame_div (g * b.f).2.one) fun p h => ?_)))
    (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ (X_mem_shallow (tame_div (tame i)) fun p h => ?_))), ?_, fun U fin deep => ?_, fun U fin top => ?_⟩⟩
  · rw [Subalgebra.coe_mul, ← mul_assoc, eq]; simp [s.tidy.trim_zero h]
  · rw [eq]; simp [s.tidy.trim_zero h, show 0 ≤ π.e i p from s.tube i p]
  · have a : Sloped F K (W ⊔ 0) (poly g G) (B + 2) := by
      rw [poly, ← Fin.sum_univ_fun_getElem]
      refine sloped_of_frozen pos le (by divisor) _ (fun _ => prod_mem fun _ _ => X_mem (Subtype.prop _)) pB.le fun U on => ?_
      rw [Fin.sum_univ_fun_getElem G fun a => value U a.f • ∏ i, (X (a.u i).1 : Tests.Poly P)]
      obtain off | ⟨k, -, -, h⟩ := cases U (j := 0) (on.mono fun p q => by simpa using (mul_pos q.1 q.2).trans_le (le p))
      · obtain ⟨p, a, b⟩ := (on.and (le_near (on.mono fun _ => And.left) off)).exists
        exact ((mul_pos a.1 a.2).ne' b).elim
      exact h.bound
    have := (a.add ((s.sloped pos le tame (total' q (by omega) (range (2 * l + 5)))).smul (-1))).add
      (s.sloped s.nonneg s.tidy.le s.tidy.tame_patch (total' q (by omega) (range (2 * l + 5))))
    rw [neg_one_smul, ← sub_eq_add_neg] at this
    exact theories_long (this.mono (b := C) (by simpa))
  · exact (far N U (deep.mono fun _ => sub_pos.1)).trans (by grw [← le_add_of_nonneg_left (b := 1 / (N + 1 : ℝ)) (by positivity), mul_one_div])
  obtain ⟨k, -, lt, level⟩ := exists_level (F := F) (W := W) (l := 0) (L := l + 1) (top.mono fun p q => ⟨by simpa using (lt_min_iff.1 q).2, by simpa using (lt_min_iff.1 q).1.le⟩)
  obtain ⟨Q, mQ, bound, le⟩ := rest N U (Nat.le_of_lt_succ lt) level
  exact ⟨fun _ => Q, fun _ => ⟨polys_long mQ, (norm_long mQ).trans bound⟩, by rw [Fintype.sum_unique]; exact le.trans (by grw [div_le_self pC.le (one k)])⟩

theorem Sound.exists_built {ι n} {Good : Term (wider F) (m + 1) → Prop} {A : ι → Norm.Atlas n F.toFibre} {ω} (s : Sound q (wider F) Z τ V W D π K) (pt : Pointwise m (wider F) Z τ V W π (Follows A ω))
    (greens : HasGreenApproximation Good Z V W π (Freezes A ω)) :
    ∃ c > (0 : ℝ), ∃ B ζ, IsBuilt Good Z W D π ζ ∧ (Steps (wider F) Z W D π ζ ∧ IsPlain (m + 1) D π F.z ζ ∧
      ∀ j, ∃ l ≥ j, IsFrozen l V W D π (Freezes (m := m) (F := wider F) A ω) (ζ j)) ∧ Computes (F := wider F) m A τ V W D ω ζ ∧ IsNear F τ W D (fun _ : Unit => c • Z.1) π K B ζ := by
  obtain ⟨B, pB, x⟩ := s.exists_trimmed greens
  choose l late ζ mem trimmed patchy plain step top x using fun j => ((eventually_ge_atTop j).and x).exists
  have := local_to_sheaf_const_pos (wider F)
  have upto := s.tidy.deep_upto (b := fun i => (i + 2) ^ (q + q) * (|K| * (2 * fee (wider F) + 2))) (fun _ => by positivity)
    (by simpa only [mul_assoc] using (s.summable (q + q)).mul_right (|K| * (2 * fee (wider F) + 2)))
  generalize e : (∑' i, |π.c i| * _) + 1 = S at upto
  have pS : 0 ≤ S := e ▸ add_nonneg (tsum_nonneg fun _ => by positivity) zero_le_one
  have all (N) := eventually_inf_principal.1 <| (eventually_countable_forall.2 fun j => (x j N).isTest (s.tidy_long N) s.band s.div.1 pB.le (by positivity) pS).and
    (theories_long (upto.and (eventually_countable_forall.2 (s.deepNorm pt))))
  refine ⟨2 * B + 1, by positivity, K * ((2 ^ F.C) ^ 2 * (((2 ^ F.C) ^ 2 + 1) * (K * (Fintype.card (Option Empty) * (fee F * (B + 1)) + 2)) + S) + B * slopeBoundConstant₂ F),
    fun j => ζ j + π.upto D (2 * l j + 5), ⟨B, pB, fun j => ⟨l j, late j, _, mem j, rfl, (trimmed j).1, (x j 0).null, step j, patchy j⟩⟩, ⟨⟨B, pB, fun j => ⟨l j, late j, _, mem j, rfl, (x j 0).null, step j⟩⟩,
      fun j => ⟨fun h => ((plain j).1 h).add (isHomogeneous_upto h _ _), 2 * l j + 5, by have := late j; omega, by simpa using (plain j).2⟩, fun j => ⟨l j, late j, (trimmed j).2⟩⟩,
    fun L ε pε => ?_, fun j => add_mem (mem j) (sum_mem fun i _ => F.polys.smul_mem (s.tidy.bounded_cycle i).mem _),
    fun j => ⟨2 * l j + 5, by have := late j; omega, 2 * l j + 4, by simpa using (x j 0).null⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop L, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pε] with j le small U fin on
    obtain ⟨k, -, lt, level⟩ := exists_level (F := wider F) (W := W) (l := 0) ((on.and fin.1).mono fun p h => ⟨by simpa using (h.2.trans_le h.1.1).trans_le (s.depth.1 p), h.1.2⟩)
    obtain ⟨G, ⟨form, -⟩, eq⟩ := top j k (by have := late j; omega) U level ((on.and fin.1).mono fun p h => by linarith)
    obtain ⟨d, ed, -⟩ := s.cutoff k
    refine ⟨fun e => (eq d (ed ▸ s.tidy.trim_eq (level.mono fun _ => And.right))).trans (form.1 e d), fun i x mem conv => ?_⟩
    obtain ⟨G, w, present, close, e⟩ := form.2 i x mem conv
    exact ⟨G, w, present, close.congr rfl (by grw [← small, ← late j, ← one_le_two]), fun d h => (eq d h).trans (e d)⟩
  filter_upwards [F.rich (eventually_countable_forall.2 all), F.fits, F.rich (eventually_nef Z.2)] with T all fits nef t h
  have pt := h.pos
  have low := (div_lt_iff₀ pt).1 (Nat.lt_floor_add_one (2 * B / t))
  have up : ⌊2 * B / t⌋₊ + 1 ≤ (2 * B + 1) / t := by grw [Nat.floor_le (by positivity), add_div, ← (one_le_div pt).2 h.le_one]
  generalize ⌊2 * B / t⌋₊ = N at low up
  obtain ⟨test, upto, deep⟩ := all N ⟨fits.dim, by
    convert add_mem (add_mem fits.nef (T.Nef.smul_mem (inv_pos.2 pt).le (h.base ()).2)) (T.Nef.smul_mem (sub_nonneg.2 up) nef) using 1
    ext; simp; field_simp; ring, fits.thick⟩
  filter_upwards [eventually_ge_atTop N, (tendsto_atTop_mono late tendsto_id).eventually (upto t pt (deep · t ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, nofun⟩))] with j le upto
  refine test j t ?_ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, nofun⟩ (upto _)
  grw [ge_iff_le, ← late j, ← le, ← one_le_two]; field_simp; linarith

end FormsAsCovers.Infinity.True
