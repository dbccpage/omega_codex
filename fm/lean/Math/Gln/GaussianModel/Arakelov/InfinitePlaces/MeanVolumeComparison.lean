import Gln.GaussianModel.Arakelov.InfinitePlaces.TwistedMultiplier

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology GaussianVarieties Setting Ground MulOpposite GaussianFoundations.Laurent
open QuaternionForms (VField 𝒪 Rk Len)
open Arakelov.Current (Grid half)
open Arakelov.Current.Infinite (Sheaf)
open Arakelov.Current.Infinite.Sheaf (Divides Fan Loose mean)
open RamanujanBound (copyAlong)
open Fintype (card)
variable [Ground] [Plain] [Theta.Multipliers R] [Current.Divisible τ] [Algebra Qbar ℂ] {E T J κ α ω : Type} [VField E] [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] [Fintype ω]
  {S : Blocks} [Nonempty S.ι] [Fact (∀ i, S.moving i)] {𝔓 : Current.Infinite τ germs E} (𝕊 : PlaceSymmetryFamily 𝔓 J) (Q : Grid T S.locus τ) [Q.Fits] {X : RamanujanBound.Variety Qbar} [Embedded X S] {ε δ : ℝ}

theorem tendsto_rk {ι : Type} (f : ι → S.Mark × (α → F)) {a} (pos : ∀ i, 0 < a i) :
    Tendsto (fun s : Finset ι => Rk ((𝔓.sheaf Q (.range fun w : s => f w)).obj (a, 0)) ((𝔓.sheaf Q (.range f)).obj (a, 0))) atTop (𝓝 0) := by
  classical
  refine (ENNReal.tendsto_toReal_iff (fun _ => Sheaf.rk_ne_top _ le_rfl _) (by simp)).1 ((tendsto_sub_nhds_zero_iff.2
    ((germs.tendsto_dim_part (.range f) (a ·)).comp (tendsto_finset_image_atTop_atTop (Set.leftInverse_rangeSplitting f)))).congr fun s => ?_)
  rw [Function.comp, ← 𝔓.rank_sheaf Q _ pos, ← 𝔓.rank_sheaf Q _ pos, show Problem.part _ _ = .range fun w : s => f w by ext; simp [Problem.part, Set.rangeFactorization, -Finset.mem_image, Set.image_image],
    (Sheaf.Hom.incl (Current.Infinite.sheaf_anti (show Set.range (fun w : s => f w) ⊆ _ from Set.range_comp_subset_range Subtype.val f))).rank_eq Function.injective_id]; simp

theorem Towers.map {A : GaussianFoundations.Site ↪ GaussianFoundations.Site} {t : κ → R} (h : Towers (.range A) t) (e) : Towers (.range (A.trans e)) (copyAlong e <| t ·) :=
  have k {x : R} : Lies (.range A) x → Lies (.range (A.trans e)) (copyAlong e x) := fun ⟨T, l, c, fix⟩ => have ⟨g, k⟩ := GaussianFoundations.Site.exists_extend c e.injective.injOn
    RamanujanBound.copyAlong_eq ⟨T, le_rfl, c, fix⟩ k ▸ (lies_smul ⟨T, le_rfl, c, fix⟩ g).mono (Set.image_subset_iff.2 fun s m => (l m).imp (by simp +contextual [k s m]))
  ⟨(k <| h.1 ·), fun H => have ⟨_, all, l, s⟩ := h.2 H; ⟨_, all.map (copyAlong e), (k <| l ·), fun a => by simp [← map_mul, ← map_sum, (s a).1, GaussianCohomology.Neumann.norm_map]; simpa using (s a).2⟩⟩

def ShiftedFormFamily.Sharp (𝒦 : ShiftedFormFamily κ X) (ε : ℝ) : Prop := ∀ j, S.locus.IsBase ((𝒦.n : ℕ) • .unit) (𝒦.n * ε) fun k => conjugate X (𝕊.gal j) (𝒦.g (𝒦.b k))

variable {𝕊} in
theorem ShiftedFormFamily.Sharp.divides {𝒦 : ShiftedFormFamily κ X} (h : 𝒦.Sharp 𝕊 ε) (pos : 0 < ε) (j) {μ} (p : 0 < μ) :
    Divides (fun k => 𝒦.form 𝕊 j (𝒦.b k) (μ / (𝒦.q * 𝒦.n))) ((𝕊.q j * (μ / 𝒦.q) : ℚ) • .unit) ((𝕊.q j * (μ / 𝒦.q) : ℚ) * ((card S.Var + 4) * ε)) :=
  (show (𝕊.q j * (μ / (𝒦.q * 𝒦.n)) : ℚ≥0) * 𝒦.n = (𝕊.q j * (μ / 𝒦.q) : ℚ) by simp; field_simp) ▸ divides_root (h j) pos 𝒦.n.pos (by positivity) .unit (fun _ => one_pos) Sheaf.ray_mem _

theorem faithful {H : 𝔓.Host S.locus} {z} {t : ℚ} (h : Divides z (t • .unit) ε) {v} (k : ∀ j, H.space.form (z j) v = 0) : v = 0 := by
  obtain ⟨n, l⟩ := exists_nat_ge ((card S.Var + 2) * t)
  replace k (f : S.locus.tame τ) (m : f.1 ∈ (S.locus.singles τ).deg (n • .unit)) : H.space.form f v = 0 := by
    obtain ⟨g, m, e⟩ := h.out (B := (n - t) • .unit) ((positive_unit (sub_nonneg.2 l)).cast (by module)) Sheaf.ray_mem (Graded.cast m (by module))
    simp only [mul_comm (g _)] at e; simp [H.space.form_sum e (z · |>.2) (m · |>.1), k]
  clear l
  induction n with
  | zero => simpa using k 1 (Graded.cast (Graded.one_mem _))
  | succ n ih => exact ih fun f m => H.space.faithful _ fun j => by simpa using k (⟨_, ((S.locus.frame τ).mem j).1⟩ * f) (Graded.mul_mem ((S.locus.frame τ).mem j) m (succ_nsmul' ..).symm)

variable (κ X α) in
theorem ShiftedFormFamily.exists_closure (n) : ∃ (K : _) (w : _), Theta.IsLinear K ∧ ∀ {ω : Type} [Fintype ω] (𝒦 : ShiftedFormFamily κ X) (mark : ω → _) (row : ω → α → F) (o) {ε}, 0 < ε → 𝒦.Sharp 𝕊 ε →
    Nonempty (Closure (𝒦.rep α 𝕊 Q) (𝒦.whole 𝕊 Q mark row) K w n o) := by
  obtain ⟨K, w, lin, h⟩ := Arch.exists_closure R (card S.Var) n
  refine ⟨K, w, lin, fun {ω} _ 𝒦 mark row o ε pos base => h _ _ o (fun {d f} i a v m j t => ?_) fun v z => funext fun j => faithful (H := 𝔓.host α Q) (base.divides pos j one_pos) fun k => funext fun x => ?_⟩
  · specialize m j t
    by_cases p : 0 < a <;> simp [p] at m; swap; simp [funext (rep_apply _ _ _ _ v j), m, ← Pi.zero_def]
    refine roots_induction (P := fun d f => 𝒦.rep α 𝕊 Q (op f) v j ∈ ⨆ _ : 0 < a + d, (twin 𝕊 Q mark row j).obj (fun _ => 𝕊.q j * ((a + d) / 𝒦.q), 0)) (by simp)
      (fun x => by simpa [p, funext (rep_apply _ _ _ _ v j), hom_const] using! fixed_siteEmbedding_sheaf Q _ (op (copyAlong evens x)) _ _ m) (by simp +contextual [add_mem]) (fun d f k μ m => ?_) i
    rw [op_mul, map_mul, Module.End.mul_apply, funext (rep_apply _ _ _ _ _ j), hom_root]; generalize 𝒦.rep α 𝕊 Q (op f) v j = x at m
    obtain rfl | q := eq_zero_or_pos μ; simpa
    by_cases p : 0 < a + d <;> simp [p] at m; swap; simp [m, ← Pi.zero_def]
    simp only [unop_op, mono_mul]
    exact Submodule.mem_iSup_of_mem (add_assoc a .. ▸ by positivity) ((twin ..).cast ((twin ..).stable.mem ((base.divides pos j q).mem k) _ _ (fixed_siteEmbedding_sheaf Q _ _ _ _ m)) (by ext <;> simp; ring))
  have := congrFun₂ (z k) j x
  erw [rep_apply, hom_root, mono_mul, (𝔓.space _).comm] at this
  exact ((𝒦.t _).isUnit.op.map (𝔓.consts disjointEmbedding)).smul_eq_zero.1 this

variable [𝕊.Even] [Nontrivial X.A] {q : ℕ+} {r : J → ℕ+} (ratio : ∀ j, q = 𝕊.q j * r j) {bar : J → ℂ →+* ℂ}
  (bars : ∀ j, (bar j = .id ℂ ∨ bar j = starRingEnd ℂ) ∧ (bar j).comp (algebraMap Qbar ℂ) = 𝕊.num j) (p : S.locus.Probe) (ball : ∀ j k, (0, fun x => p.u k (bar j ∘ x)) ∈ S.locus.ball 1)

set_option maxHeartbeats 600000 in
include bars in
theorem exists_isBase_conjugate [DecidableEq p.κ] (s : ℝ) (q) {K} (lin : Theta.IsLinear K) : ∃ K', Theta.IsLinear K' ∧ ∀ C : Chart Q.Λ X, ∀ ε > 0,
    ∃ 𝒦 : ShiftedFormFamily (Option (Option p.κ × Fin (card S.Var + 1))) X, 𝒦.twist K = K' ∧ 𝒦.q = q ∧ 𝒦.Sharp 𝕊 ε ∧ (∀ k, IsUnit (C.hom (𝒦.g k))) ∧
    (∀ᶠ n : ℕ in atTop, Towers (.range (odds.trans disjointEmbedding)) fun k => (𝒦.shift k (.ofAdd (n.factorial : ℚ≥0)⁻¹)).1) ∧ (𝒦.g none = algebraMap Qbar _ 2⁻¹ ∧ 𝒦.m none = 0) ∧
      ∀ k, ∃ m > 0, (∀ i, 𝒦.m (some (some k, i)) = m) ∧
        ∀ j, S.locus.IsBase (m • ((1, fun x => p.u k (bar j ∘ x) - s) : MetrisedLineBundle _ _)) (m * ε) fun i => conjugate X (𝕊.gal j) (𝒦.g (some (some k, i))) := by
  obtain ⟨t, lies, towers⟩ := exists_shifts (Option (Option p.κ × Fin (card S.Var + 1)) ⊕ Fin (card S.Var + 1)) odds
  let 𝒦 : ShiftedFormFamily (Option (Option p.κ × Fin (card S.Var + 1))) X := ⟨0, 1, t, lies, (some ⟨none, ·⟩), 1, 1, fun _ => rfl, by simp⟩
  refine ⟨_, 𝒦.isLinear_twist lin, fun C ε pos => ?_⟩
  choose m n g eq forms base using fun k : Option p.κ => C.exists_base (D := (1, k.elim 0 (p.u · · - s)))
    (k.rec Locus.Positive.unit fun k => ((p.ball k).1.add (.const (-s))).cast (by ext <;> simp [sub_eq_add_neg])) rfl one_pos pos
  obtain rfl : n = m := funext (by simpa using (eq · |>.2))
  replace base (k j) := isBase_conjugate (bars j).1 (bars j).2 (base k) (forms k · |>.1) (by ext; simp)
  have power (k) (μ : ℚ≥0) : t (.ofAdd (Pi.single k μ) ^ (q * n none : ℕ)) = t (.ofAdd (Pi.single k (q * n none * μ))) := by rw [← ofAdd_nsmul, ← Pi.single_smul]; simp
  have n0 := (eq none).1
  refine ⟨⟨(·.elim (algebraMap Qbar _ 2⁻¹) g.uncurry), (·.elim 0 (n ·.1)), t.comp (powMonoidHom (q * n none)), fun _ => lies _, (some ⟨none, ·⟩), ⟨_, (eq none).1⟩, q, fun _ => rfl, Option.forall.2
    ⟨Set.mem_of_eq_of_mem (by simp [Jets.mon, Algebra.smul_def]) (Submodule.smul_mem _ 2⁻¹ (Transfer.mon_mem 0 fun _ => 0)), fun _ => (forms ..).1⟩⟩, ?_, rfl, base none,
    Option.forall.2 ⟨((Ne.isUnit (by simp)).map _).map _, fun _ => (forms ..).2⟩, (eventually_ge_atTop (q * n none : ℕ)).mono fun N l => ?_, ⟨rfl, rfl⟩, fun k => ⟨_, (eq k).1, fun _ => rfl, base k⟩⟩
  · exact ShiftedFormFamily.twist_congr _ _ _ (funext fun _ => (power ..).trans (congrArg (t <| ShiftedFormFamily.step _ ·) (by simp [𝒦]; field_simp)))
  obtain ⟨c, e⟩ := Nat.dvd_factorial (by positivity) l
  have := (towers c (pos_of_mul_pos_right (e ▸ N.factorial_pos) (by simp))).map disjointEmbedding
  rw [show (c : ℚ≥0)⁻¹ = q * n none * (N.factorial : ℚ≥0)⁻¹ by rw [e]; push_cast; field_simp] at this
  simp only [← power] at this; exact this

variable {mk : S.Mark → J → S.Mark} (carry : ∀ m j, Carries (X := X) (𝕊.gal j) (𝕊.q j) m (mk m j)) (nil : mk (fun _ => []) = fun _ _ => []) {W : Problem S F α} {V : J → Problem S F α}
  (eq : ∀ j, V j = .range fun w : W => (mk w.1.1 j, 𝕊.act j ∘ w.1.2)) (cycle : ∀ j, germs.IsCycle (V j)) {P : J → S.locus.Probe}
  (sums : ∀ j v, (P j).sum v = ∑ k, p.c k * v (0, fun x => (r j : ℝ)⁻¹ * p.u k (bar j ∘ x))) (zero : ∑ k, p.c k = 0)

theorem eventually_good {W : Problem S F α} (h : germs.IsCycle W) (r : ℕ+) (c : ℚ) : ∀ᶠ o : ℤ in atTop, ∀ a : S.ι → ℚ, (∀ i, o / r - c ≤ a i) → (𝔓.sheaf Q W).Good a ∧ ∀ i, 0 < a i :=
  have ⟨b, g, p⟩ := ((𝔓.eventually_good h 0).and (eventually_gt_atTop 0)).exists
  ((tendsto_intCast_atTop_atTop.atTop_div_const (r := (r : ℚ)) (by simp)).eventually_ge_atTop (b + c)).mono fun _ l a k =>
    ⟨(g Q).mono fun i => by simp; linarith [k i], fun i => by qify at p; linarith [k i]⟩

set_option maxHeartbeats 1600000 in
include ratio bars ball carry nil eq cycle sums zero in
theorem exists_mix : ∃ K : Heart.Bundle R (card S.Var), Theta.IsLinear K ∧ ∀ᶠ o : ℤ in atTop, ∀ j k,
    letI x (j) := Current.mix K 1 (fun k : ℤ => mean (P j) (𝔓.sheaf Q (V j)) (k • (r j : ℚ)⁻¹ • 1)) o / 𝕊.q j ^ (card Q.Λ + 1); x j = x k := by
  classical
  obtain rfl := funext eq
  obtain ⟨N, hull, big, wide⟩ := ((eventually_all.2 (Sheaf.eventually_hull S.locus 𝔓 <| r ·)).and ((eventually_ge_atTop (2 * card S.Var + 3)).and (eventually_ge_atTop ((𝔓.test S.locus).n + card S.Var + 1)))).exists
  obtain ⟨n, window⟩ := (eventually_all.2 fun j => eventually_ge_atTop (r j * (N + card S.Var))).exists
  obtain ⟨K, w, lin, closure⟩ := ShiftedFormFamily.exists_closure (Option (Option p.κ × Fin (card S.Var + 1))) α 𝕊 Q X n
  obtain ⟨s, below⟩ := (eventually_all.2 fun j => eventually_all.2 fun k => Locus.eventually_below ⟨1, ball j k⟩ (zero_mem _) rfl).exists
  obtain ⟨K', lin', kit⟩ := exists_isBase_conjugate (X := X) 𝕊 Q bars p s q lin
  obtain ⟨M, theta, exact⟩ := ((Sheaf.eventually_loose 𝔓 S.locus lin').and (Current.Infinite.Space.eventually_exact (Y := S.locus) (G := MetrisedLineBundle S.Var S.ι) 𝔓 K' 0)).exists
  choose C lip using fun j => Sheaf.exists_lipschitz ((𝔓.host α Q).pi (K.cx.V 1)) (P j)
  refine ⟨K, lin, (eventually_all.2 fun j => eventually_good (𝔓 := 𝔓) Q (cycle j) (r j) (N + (M + |K.tw 1| + |K.tw 2 - (card S.Var + 1) * w| : ℤ))).mono fun o good j k => ?_⟩
  have u (j) : (0 : ℚ) < (r j : ℚ)⁻¹ ∧ (r j : ℚ)⁻¹ ≤ 1 := ⟨by simp, Nat.cast_inv_le_one _⟩
  have near (j) {k c : ℤ} (h : |k| ≤ N) (e : |c| ≤ M ∨ c = K.tw 1 ∨ c = K.tw 2 - (card S.Var + 1) * w) := good j (k + (o / r j : ℚ) • 1 + c • (r j : ℚ)⁻¹ • 1) fun _ => by
    have l : |c| ≤ M + |K.tw 1| + |K.tw 2 - (card S.Var + 1) * w| := by generalize K.tw 1 = x, K.tw 2 - _ = y at e; clear * - e; grind
    have := (abs_nonneg c).trans l; generalize (M + _ + _ : ℤ) = B at l this; rw [abs_le] at h l; qify at h l this; simp; nlinarith [u j]
  have add (j) := (Sheaf.adds_mean (𝔓 := 𝔓) (P j)).shift (H := (𝔓.host α Q).pi (K.cx.V 1))
  suffices ∀ η > 0, ∃ l : J → ℝ, l j / 𝕊.q j ^ (card Q.Λ + 1) = l k / 𝕊.q k ^ (card Q.Λ + 1) ∧ ∀ j, |Current.mix K 1 (fun k : ℤ =>
      mean (P j) (𝔓.sheaf Q (.range fun w : W => (mk w.1.1 j, 𝕊.act j ∘ w.1.2))) (k • (r j : ℚ)⁻¹ • 1)) o - l j| ≤ (C j + 1 + ∑ k, |p.c k|) * η by
    choose l e le using fun n : ℕ => this _ (Nat.one_div_pos_of_nat (n := n))
    have lim (j) := (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (abs_sub_comm ..).trans_le (le n j))
      (by simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C j + 1 + ∑ k, |p.c k|)))).div_const (𝕊.q j ^ (card Q.Λ + 1) : ℝ)
    exact tendsto_nhds_unique ((lim j).congr e) (lim k)
  intro η η0
  obtain ⟨η', pos, tiny⟩ := ENNReal.exists_pos_mul_lt (a := card (K.cx.V 1)) (by simp) (ENNReal.ofReal_pos.2 η0).ne'
  obtain ⟨ω, dense⟩ := (eventually_all.2 fun j => (Set.finite_Icc (-N : ℤ) N).eventually_all.2 fun k l => (tendsto_rk (𝔓 := 𝔓) Q (fun w : W => (mk w.1.1 j, 𝕊.act j ∘ w.1.2))
    (near j (c := K.tw 1) (abs_le.2 l) (.inr (.inl rfl))).2).eventually_le_const pos).exists
  let mark (w : ω) := mk w.1.1.1; let row (w : ω) := w.1.1.2
  obtain ⟨χ, sees⟩ : ∃ χ : Chart Q.Λ X, ∀ m ∈ insert (fun _ => []) (ω.image (·.1.1)), χ.Sees m := by
    let := ‹Embedded X S›.standard; have := Current.base X ‹Q.Fits›.moving; rw [← ‹Q.Fits›.card] at this
    obtain ⟨B, basis, -⟩ := Digit.exists_monomial_basis (d := card Q.Λ) X
    exact exists_chart 𝔓.real ‹Q.Fits›.moving ‹Q.Fits›.card B basis _
  let top (j) := (Sheaf.pi fun _ : K.cx.V 1 => (twin 𝕊 Q mark row j).shift (K.tw 1 • (r j : ℚ)⁻¹ • 1)).shift ((o / r j : ℚ) • 1)
  obtain ⟨ε, (ε0 : 0 < ε), small⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => GaussianVarieties.Transfer.Setup.small η0 ((N + 1) * (2 * (top j).rank 0)))|>.and
    (eventually_all.2 fun j => hull j (top j) (P j) η η0) |>.mono fun _ => and_assoc.1).exists
  obtain ⟨𝒦, rfl, rfl, sharp, units, towers, two, bases⟩ := kit χ (ε / (card S.Var + 4)) (by positivity)
  have cancel : (card S.Var + 4) * (ε / (card S.Var + 4)) = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨𝒞⟩ := closure 𝒦 mark row o (by positivity) sharp
  have rate (j) : (𝕊.q j * ((1 : ℚ≥0) / 𝒦.q) : ℚ) = (r j : ℚ)⁻¹ := by simp [ratio j]; field_simp
  have loose (j) := Divides.loose (H := 𝔓.host α Q) (rate j ▸ sharp.divides (by positivity) j one_pos :) (by positivity) (u j).1.le (u j).2
  choose 𝒩 obj using fun j => cancel ▸ ShiftedFormFamily.exists_fan 𝒞 (ratio j) (loose j) (window j) (by positivity) (sharp j)
  choose m m0 deg base using bases
  let z (j k i) := 𝒦.form 𝕊 j (some (some k, i)) (1 / (𝒦.q * m k))
  have scale {f} (h : (0, f) ∈ S.locus.ball 1) (j) : (0, fun x => (r j : ℝ)⁻¹ * f x) ∈ S.locus.ball 1 :=
    Locus.ball_mono ⟨(h.1.smul (u j).1.le).cast (by ext <;> simp [Rat.smul_def]), (h.2.smul (u j).1.le).cast (by ext <;> simp [Rat.smul_def])⟩ (u j).2
  have ball' (j k) := scale (f := fun x => p.u k (bar j ∘ x) - s) ⟨((ball j k).1.add (.const (-s))).cast (by ext <;> simp; ring), ((ball j k).2.add (.const s)).cast (by ext <;> simp; ring)⟩ j
  have vol (j k) := (𝒩 j).volume_near (z := z j k) ε0.le big ⟨⟨1, ball' j k⟩, zero_mem _, rfl, fun v => mul_nonpos_of_nonneg_of_nonpos (by simp) (by simpa using (below j k).1.le v)⟩ ((ball' j k).2.cast (by simp)) <| by
    have := m0 k
    have e : (𝕊.q j * (1 / (𝒦.q * m k)) : ℚ≥0) * m k = (r j : ℚ)⁻¹ := by simp [ratio j]; field_simp
    have d : (r j : ℚ)⁻¹ • ((1, fun x => p.u k (bar j ∘ x) - s) : MetrisedLineBundle S.Var S.ι) = (r j : ℚ)⁻¹ • MetrisedLineBundle.unit + (0, fun x => (r j : ℝ)⁻¹ * (p.u k (bar j ∘ x) - s)) := by ext <;> simp [Rat.smul_def]
    have := divides_root (μ := 𝕊.q j * (1 / (𝒦.q * m k))) (base k j) (by positivity) this (by positivity) (((ball j k).1.add (.const (-s))).cast (by ext <;> simp; ring)) (fun _ => one_pos)
    rw [e, d, cancel] at this
    exact (this (add_mem Sheaf.ray_mem ⟨1, ball' j k⟩) _).mono (mul_le_of_le_one_left ε0.le (mod_cast (u j).2))
  let L (j k) := Len ((𝒩 j).obj 0) ((𝒩 j).lower (z j k))
  have same (c) : 𝕊.q k ^ (card Q.Λ + 1) * L j c = 𝕊.q j ^ (card Q.Λ + 1) * L k c := by
    have lower (j) : ⨆ i, ((ShiftedFormFamily.part 𝒞 j (o - 1)).map (ShiftedFormFamily.flat E T α _).toLinearMap).map ((LinearMap.mulLeft _ (𝒦.mono 𝕊 Q (some (some c, i)) (1 / (𝒦.q * m c)) j)).compLeft _) =
        ((𝒩 j).lower (z j c)).map (ShiftedFormFamily.flat E T α _).toLinearMap := by simp only [ShiftedFormFamily.map_mono]; simp [Fan.lower, obj, z, sub_eq_add_neg]
    have upper (j) : ShiftedFormFamily.part 𝒞 j o = (𝒩 j).obj 0 := by simp [obj]
    have marks : ∀ k ∈ insert (fun _ _ => []) (Set.range mark), ∃ m, χ.Sees m ∧ ∀ j, Carries (X := X) (𝕊.gal j) (𝕊.q j) m (k j) := Set.forall_mem_insert.2
      ⟨⟨_, sees _ (Finset.mem_insert_self ..), by simpa only [nil] using carry fun _ => []⟩, Set.forall_mem_range.2 fun w : ω => ⟨_, sees _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ w.2)), carry _⟩⟩
    have pos : (0 : ℚ) < o + K.tw 1 := pos_of_mul_pos_left (by simpa [add_mul, div_eq_mul_inv, mul_comm (K.tw 1 : ℚ)] using (near j (k := 0) (by simp) (.inr (.inl rfl))).2 (Classical.arbitrary _)) (u j).1.le
    have gen (i) : 𝒦.Gen 𝕊 Q ((o + K.tw 1) / 𝒦.q - (o - 1 + K.tw 1) / 𝒦.q) (𝒦.mono 𝕊 Q (some (some c, i)) (1 / (𝒦.q * m c))) := by
      rw [show (_ - _ : ℚ) = (1 / (𝒦.q * m c) : ℚ≥0) * 𝒦.m (some (some c, i)) by have := m0 c; simp [deg]; field_simp; ring]; exact .root _ trivial
    have := Definable.len_eq (A := .range (odds.trans disjointEmbedding)) χ (by rwa [Set.insert_idem]) (fun k => (Set.range_comp_subset_range odds _).trans (disjoint_range_siteEmbedding_half k).subset_compl_right)
      (fun k => ⟨𝒦.mem k, units k⟩) towers ((Set.finite_range mark).insert _) (div_pos pos (by simp)) two (ShiftedFormFamily.definable 𝒞 (a := o)) fun i => (ShiftedFormFamily.definable 𝒞 (a := o - 1)).map (gen i)
    simp only [lower, upper, Len.map_eq (ShiftedFormFamily.flat E T α _).injective, ← Submodule.map_sup, ← QuaternionForms.map_mulϖ] at this
    refine this (fun j => ⟨Submodule.map_le_iff_le_comap.2 ((sup_le (((𝒩 j).le 0).trans (by rw [zero_smul])) (vol j c).2.1).trans fun x m i _ => ?_), (vol j c).1.imp fun _ => Submodule.map_mono⟩) j k
    exact ((mem_twin 𝕊 Q mark row).1 ((twin ..).cast (m.1 i.1 trivial) (by ext <;> simp [ratio j, ShiftedFormFamily.twist]; field_simp))).1 i.2
  refine ⟨fun j => ∑ k, p.c k * -(L j k).toReal, ?_, fun j => ?_⟩
  · simp only [Finset.sum_div, mul_div_assoc, neg_div]; congr! 3 with c
    exact (div_eq_div_iff (by positivity) (by positivity)).2 (by simpa [mul_comm] using congrArg ENNReal.toReal (same c))
  obtain ⟨fine, val⟩ := theta (a := (o / r j : ℚ) • 1) (fixed_siteEmbedding_sheaf Q _) (disjoint_range_siteEmbedding_half 0) (loose j) (Sheaf.adds_mean (P j)) (good j _ fun _ => by
    qify at wide; simp [-Fintype.card_sigma]; linarith [abs_nonneg (K.tw 1 : ℚ), abs_nonneg (K.tw 2 - (card S.Var + 1) * w : ℚ), (card S.Var).cast_nonneg (α := ℚ)]).1
  have le : (𝔓.sheaf Q (.range fun w : W => (mk w.1.1 j, 𝕊.act j ∘ w.1.2))).obj ≤ (twin 𝕊 Q mark row j).obj := Current.Infinite.sheaf_anti (Set.range_subset_iff.2 fun w => ⟨w.1, rfl⟩)
  have a := lip j (S := (ShiftedFormFamily.theta K (loose j) _).shift ((o / r j : ℚ) • 1)) (S' := (𝒩 j).hull) η0.le (by exact fun _ x m => ⟨fun i t => le _ (m.1 i t), m.2⟩) (fun _ => (𝒩 j).span_le)
    (.shift (fine.mono (neg_add_eq_sub ..).ge)) fun k l => by
    replace l : |k| ≤ N := by omega
    refine ⟨(Rk.inf_inf ..).trans (add_le_of_le_of_nonpos ((Rk.pi ..).trans_le ((Finset.sum_le_card_nsmul _ _ η' fun _ _ => by simpa using! dense j k (abs_le.1 l)).trans
      (by simpa [mul_comm] using! tiny.le))) (Rk.self _).le), bot_unique ?_⟩
    have x := (exact (S := (𝔓.host α Q).space) (fixed_siteEmbedding_sheaf Q _) (fun k => (𝔓.sheaf Q _).stable.mem ((loose j).mem k)) (((o + r j * k) / r j : ℚ) • 1, 0)).2 fun c i => by
      convert (loose j).null (near j (c := c) l (.inl i)).1 _ le_rfl using 2; ext <;> simp; field_simp; ring
    have y := ShiftedFormFamily.rk_part 𝒞 (ratio j) (loose j) (a := o + r j * k) le (by qify at l; grw [add_sub_cancel_left, abs_mul, l, ← window j]; simp [-Fintype.card_sigma])
      (by have := (near j l (.inr (.inr rfl))).2 (Classical.arbitrary _); simp [-Fintype.card_sigma] at this; field_simp at this; linarith [show (0 : ℚ) ≤ card S.Var * w by positivity])
      (by convert (near j l (.inr (.inr rfl))).1; ext; simp; field_simp; ring)
    qify at l
    refine le_trans (le_of_eq (congrArg (Rk · _) ?_)) ((Rk.triangle ..).trans (add_nonpos x.le ((Rk.anti_right ?_).trans y.le)))
    · exact (congrFun (Sheaf.theta_obj ..) _).trans (congrArg _ (by ext <;> simp; field_simp; ring))
    exact fun _ m => (𝒩 j).hull.cast ((𝒩 j).le_hull ⟨k * r j, by simp⟩ (abs_le.1 l).1 (le_add_of_le_of_nonneg (abs_le.1 l).2 (by positivity)) ((obj j k).ge m))
  have b : |mean (P j) (𝒩 j).hull 0 - (P j).sum (Locus.volume (𝒩 j).hull.mod)| ≤ η := small.2 j { 𝒩 j with le := fun a => ((𝒩 j).le a).trans inf_le_left }
  have c : |(P j).sum (Locus.volume (𝒩 j).hull.mod) - ∑ k, p.c k * -(L j k).toReal| ≤ (∑ k, |p.c k|) * η := by
    have e (k) := (𝒩 j).hull.isLattice.volume_const ⟨1, ball' j k⟩ ((r j : ℝ)⁻¹ * s)
    simp only [MetrisedLineBundle.const, Prod.mk_add_mk, add_zero, Pi.add_def, ← mul_add, sub_add_cancel] at e
    simp only [sums, e, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, zero, zero_mul, add_zero]; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
    grw [← mul_sub, sub_neg_eq_add, abs_mul, (vol j k).2.2, ← small.1 j, mul_right_comm _ ε]; gcongr; exact Sheaf.rank_mono (fun _ => inf_le_left) _
  rw [add, zero_add, val, show Current.mix (𝒦.twist K) _ _ _ = Current.mix K 1 (fun k : ℤ => mean (P j) (𝔓.sheaf Q (.range fun w : W => (mk w.1.1 j, 𝕊.act j ∘ w.1.2))) (k • (r j : ℚ)⁻¹ • 1)) o from
    Finset.sum_congr rfl fun _ _ => congrArg (_ * mean _ _ ·) (by ext; simp [ShiftedFormFamily.twist]; ring)] at a
  rw [abs_le] at a b c ⊢; constructor <;> linarith

set_option maxHeartbeats 400000 in
include ratio bars ball carry nil eq cycle sums zero in
theorem reading_eq_of_twins (j k) : letI x (j) := 𝔓.reading X (germs.cl X (V j)) (.inl (P j)) / 𝕊.q j ^ (card Q.Λ + 1); x j = x k := by
  obtain ⟨K, lin, same⟩ := exists_mix 𝕊 Q ratio bars p ball carry nil eq cycle sums zero
  have recurs (j) : ∀ᶠ o : ℤ in atTop, Current.IsEventuallyPolynomial (card S.Var) (o - (card S.Var + 3)) fun k => mean (P j) (𝔓.sheaf Q (V j)) (k • (r j : ℚ)⁻¹ • 1) := by
    obtain ⟨m, pos, y, base⟩ := (Locus.Positive.unit (Y := S.locus)).exists_fin (by simp [funext_iff]) (card S.Var).le_succ one_pos
    have e : ((r j * m : ℚ≥0)⁻¹ : ℚ≥0) * m = (r j : ℚ)⁻¹ := by simp; field_simp
    have div := divides_root (μ := (r j * m)⁻¹) base one_pos pos (by positivity) .unit (fun _ => one_pos) Sheaf.ray_mem fun k =>
      ((small_root (base.sec k) _).mem (by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; exact Sheaf.ray_mem)).1
    simp only [e] at div
    have loose := Divides.loose (H := 𝔓.host α Q) div (by positivity) (by simp) (Nat.cast_inv_le_one _)
    obtain ⟨b, good⟩ := eventually_atTop.1 (eventually_good (𝔓 := 𝔓) Q (cycle j) (r j) (𝔓.test S.locus).n)
    exact (eventually_ge_atTop (b + (card S.Var + 3))).mono fun o l k i => have g := (good k (by omega) (k • (r j : ℚ)⁻¹ • 1 - (𝔓.test S.locus).n) (by simp [div_eq_inv_mul])).1
      by simpa only [add_smul, natCast_zsmul] using (Sheaf.adds_mean (P j)).koszul loose.1 loose.mem g (loose.null g)
  obtain ⟨o, same, recurs⟩ := ((eventually_forall_ge_atTop.2 same).and (eventually_all.2 recurs)).exists
  obtain ⟨c, undo⟩ := Current.exists_undoes lin o
  have val (j) : 𝔓.reading X (germs.cl X (V j)) (.inl (P j)) = ∑ i, c i * Current.mix K 1 (fun k : ℤ => mean (P j) (𝔓.sheaf Q (V j)) (k • (r j : ℚ)⁻¹ • 1)) (o + i) := by
    obtain ⟨f, z, h⟩ := undo.value lin (recurs j)
    have zero : (f.comp (Polynomial.C (r j : ℝ) * Polynomial.X)).eval 0 = f.eval 0 := by simp
    refine (𝔓.value_reads_sheaf_reading X Q (cycle j) (.inl (P j))).unique ⟨_, zero.trans z, ((tendsto_id.const_mul_atTop' (r := (r j : ℤ)) (by simp)).eventually h).mono fun k e => ?_⟩
    simp only [id, show (r j * k : ℤ) • (r j : ℚ)⁻¹ • (1 : S.ι → ℚ) = k by ext; simp; field_simp] at e
    simp only [Current.Infinite.reads, Sum.elim_inl]; rw [e]; simp
  simp only [val, Finset.sum_div, mul_div_assoc]; congr! 2; exact same _ (by simp) j k

end Arakelov.Arch
