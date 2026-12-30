import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FrameChange
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.CoverBases
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ToricVolumes

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology FormsAsCovers.Blur.True
open Seeds (Under HasFewFunctions)
open Toric (points)
open Submodule (span subset_span)
open scoped Pointwise Grand.Volume

variable {K F G E E' ι : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {d : ℕ}

theorem isUnit_of_fixed {a : F} (ne : a ≠ 0) (fix : ∀ γ : 𝔖, γ • a = a) : IsUnit a := by
  obtain ⟨b, e⟩ := OpField.regular a
  exact .of_mul_eq_one_right b (by simpa [mul_sub, ← mul_assoc, e, ne, sub_eq_zero] using (Apart.of_fixed (z := b * a - 1) fix).rank_mul)

theorem exists_vandermonde [Fintype ι] [DecidableEq ι] {z : ι → F} (fix : ∀ j (γ : 𝔖), γ • z j = z j) (inj : z.Injective) :
    ∃ (e : ι → ℕ) (c : ι → ι → F), ∀ k l, ∑ j, c k j * z l ^ e j = if k = l then 1 else 0 := by
  let e := Fintype.equivFin ι
  let w (j) : Subring.center F := ⟨z (e.symm j), Subring.mem_center_iff.2 fun _ => (Apart.of_fixed (fix _)).symm.commute⟩
  obtain ⟨u, inv⟩ : ∃ u, u * ((Matrix.vandermonde w).det : F) = 1 := IsUnit.exists_left_inv <| by
    rw [Matrix.det_vandermonde, Finset.prod_sigma']
    exact Finset.prod_induction _ (fun a : Subring.center F => IsUnit a.1) (fun _ _ => .mul) isUnit_one fun p m =>
      isUnit_of_fixed (sub_ne_zero.2 ((inj.comp e.symm.injective).ne (Finset.mem_Ioi.1 (Finset.mem_sigma.1 m).2).ne')) (by simp [w, smul_sub, fix])
  refine ⟨(e ·), fun k j => u * (Matrix.vandermonde w).adjugate (e j) (e k), fun k l => ?_⟩
  have := congr(u * ($((Matrix.vandermonde w).mul_adjugate) (e l) (e k)).1)
  simp only [Matrix.mul_apply, ← e.sum_comp, mul_comm (Matrix.vandermonde w _ _)] at this
  obtain rfl | ne := eq_or_ne k l
  · simpa [Finset.mul_sum, mul_assoc, w] using this.trans (by simpa using inv)
  · simpa [Finset.mul_sum, mul_assoc, w, ne, ne.symm] using this

theorem few_add_of_close {δ ε r s} {A B : Set F} (h : Close K δ r A B) : HasFewFunctions K ε s B → HasFewFunctions K (δ + ε) (r + s) A
  | ⟨z, y, n, l⟩ => by simpa only [Close, Submodule.span_empty, bot_sup_eq] using! h.trans (C := ∅) ⟨z, y, n, (Rk.anti_right le_sup_right).trans l⟩

theorem under_box {S N N' A B C : Set F} (fix : ∀ s ∈ S, ∀ γ : 𝔖, γ • s = s) (h : Under K 0 N N') :
    Under K 0 (tens (S * N) (tens A (tens B C))) (tens (tens N' (S * tens A B)) C) := by
  refine ((Under.assoc A B C).tens_left _).left ((Under.assoc _ _ _).left (Under.tens_right ((Under.of_subset (tens_subset.2 ?_)).left (h.tens_right _)) C))
  rintro _ ⟨s, m, b, k, rfl⟩ z i
  exact mem_tens.2 ⟨b, k, _, mul_mem_mul m i, by
    simp [show ev s = s from fix s m _, show od s = s from fix s m _, mul_assoc, (Apart.of_fixed (z := ev b) (fix s m)).commute.left_comm]⟩

theorem exists_section {α β : Type} [Countable β] {l : Filter α} [l.NeBot] {π : α → ℕ} (lim : Tendsto π l late) {p : β → α → Prop} (h : ∀ b, ∀ᶠ a in l, p b a) :
    ∃ j : ℕ → α, ∀ b, ∀ᶠ n in late, π (j n) = n ∧ p b (j n) := by
  classical
  have := l.nonempty_of_neBot
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat β
  let P (n m) := ∃ a, π a = n ∧ ∀ b, e b ≤ m → p b a
  choose! j k using fun n (h : P n (Nat.findGreatest (P n) n)) => h
  refine ⟨j, fun b => ?_⟩
  filter_upwards [show ∀ᶠ n in late, P n (e b) from (lim.frequently (((finite_Iic (e b)).preimage inj.injOn).eventually_all.2 (fun b _ => h b) |>.mono
    fun a h => ⟨a, rfl, h⟩).frequently).eventually, Nat.hyperfilter_le_atTop (eventually_ge_atTop (e b))] with n x y
  exact (k n (Nat.findGreatest_spec y x)).imp_right (· b (Nat.le_findGreatest y x))

variable {𝓒 : Volume.Counter K F late} {𝓜 : Volume.Monos E 𝓒} {Y : Numbers E d} {c : Covering 𝓜 Y} (σ : c.Sizes) {Q Q₁ : Val E → ℝ} {W : ℕ → Finset F}

theorem exists_box (q₁ : IsPolytope Q₁) (q : IsPolytope Q) (w : 𝓜.Below W (points Q)) : ∃ C > (0 : ℝ), ∀ θ > 0, ∃ δ > 0, ∀ R ⊆ points Q₁, R.Finite → ∀ N, σ.Narrow δ N →
    ∃ s : Finset E, s.Nonempty ∧ ∀ᶠ j in c.𝔏.toFilter, HasFewFunctions K θ (C * s.card * j.κ) (tens (c.x '' R * N) (tens (c.quots s j.n) (emb F c.G '' tens (W j.n) j.P))) := by
  classical
  obtain ⟨V, fill⟩ := c.fill (q₁.add q)
  obtain ⟨v, lt, pv⟩ := ((eventually_gt_atTop (Volume.vol Y (Q₁ + Q))).and (eventually_gt_atTop 0)).exists
  refine ⟨2 * (v + 1), by positivity, fun θ₀ p => ?_⟩
  obtain ⟨θ, pθ, le⟩ := exists_between (lt_min (half_pos p) one_pos)
  rw [lt_min_iff] at le
  obtain ⟨δ, pδ, small⟩ := σ.exists_small (q₁.add q) fill (half_pos pθ)
  refine ⟨δ, pδ, fun R sub fin N ⟨γ, t, ft, copy, tiny⟩ => ?_⟩
  obtain ⟨_, g, mem⟩ := exists_any_grid (fin.union (ft.image Prod.fst)).toFinset
  obtain ⟨a, mem⟩ := ((fin.union (ft.image Prod.fst)).eventually_all.2 fun φ m => g.mem (mem φ (Finite.mem_toFinset _ |>.2 m))).exists
  obtain ⟨J, two⟩ := ((g.tendsto (a + a) 0).eventually_le_const one_lt_two).exists
  rw [zero_add, div_le_iff₀ (g.card_pos _), add_assoc] at two
  have ne (J) := Finset.card_pos.1 (Nat.cast_pos.1 (g.card_pos J))
  have pos := g.card_pos (a + (a + J))
  refine ⟨g.box J, ne J, ?_⟩
  have graded : c.Graded (fun n => c.x '' R * c.std (g.box J) W n) (points (Q₁ + Q)) (g.box (a + J)) := ((c.graded_std (g.box J) w).x_mul fin).mono le_rfl
    (by rw [Toric.points_add q₁ q]; gcongr) ((add_subset_add_right fun _ m => mem _ (.inl m)).trans (g.add_subset a J))
  have inside (p) (m : p ∈ t) : {p.1} + (g.box (a + J) : Set E) ⊆ g.box (a + (a + J)) :=
    (add_subset_add_right (singleton_subset_iff.2 (mem _ (.inr ⟨p, m, rfl⟩)))).trans (g.add_subset a _)
  replace tiny := small (fun n => (fun p : E × F => ev (c.u p.1 n) * od p.2) '' t) (fun _ => ft.image _) tiny
  have first := c.ex_narrow (q₁.add q) fill ft graded inside (ne _) tiny
  have second := (c.ex_std_le (q₁.add q) fill (g.box (a + (a + J))) (Λ := (g.box (a + (a + J))).card * v / θ) (by positivity)).trans_lt
    ((mul_lt_mul_of_pos_left lt pos).trans_eq (div_mul_cancel₀ _ pθ.ne').symm)
  filter_upwards [(c.tendsto_ex _ _ _).eventually_lt_const (first.trans_lt (half_lt_self pθ)),
    (c.tendsto_ex _ _ _).eventually_lt_const (lt_of_mul_lt_mul_left second (by positivity))] with j x y
  simp only [Pi.bot_apply, bot_eq_empty, empty_tens] at y
  have b := (HasFewFunctions.of_excess (by positivity) y).of ((Under.move TestsBoundedBy.odd ((c.graded_std _ fill.1).finite j.n)).tens_right _)
  rw [one_tens] at x
  rw [image_tens]
  have under : Under K 0 N (od '' ((fun p => c.x p.1 * emb F c.G p.2) '' t)) :=
    (Under.of 1 γ⁻¹ fun b m => ⟨γ • b, subset_span (copy (mem_image_of_mem _ m)), by simp⟩).left (.under_move_image TestsBoundedBy.odd (ft.image _))
  replace under := under_box (S := c.x '' R) (A := c.quots (g.box J) j.n) (B := emb F c.G '' W j.n) (C := emb F c.G '' j.P) (forall_mem_image.2 fun φ _ γ => c.scalar γ φ) under
  replace x := Close.of_excess (by positivity) x
  replace b := few_add_of_close x b
  replace b := b.of under
  apply HasFewFunctions.weaken b (by linarith)
  rw [mul_assoc _ (_ / θ), div_mul_cancel₀ _ pθ.ne']
  generalize ((g.box (a + (a + J))).card : ℝ) = u, ((g.box J).card : ℝ) = u' at two pos
  grw [le.2, two]; linarith

theorem scalars_injective (c : Covering 𝓜 Y) : Function.Injective c.x := fun a b e => by_contra fun ne => by
  classical
  have := c.free {a, b} 1 0
  simp only [Finset.coe_pair, image_pair, e, Pi.one_apply, pair_eq_singleton, norm_zero, ENNReal.ofReal_zero, mul_zero, add_zero] at this
  simpa [ne] using this.trans (Rk_span_le_norm (a := 1) (by simp))

variable [Consts c.G G] [Algebra ℚ K] {x : c.G →ₒ G} {P : Set G} (same : ∀ a, x (emb K c.G a) = emb c.G G (emb K c.G a))
  (powers : ∀ j : ℕ, ∃ (φ : G →ₒ G) (ψ : c.G →ₒ c.G), (∀ a, φ (x a) = x (ψ a)) ∧ (∀ a, φ (emb c.G G a) = emb c.G G a) ∧ (∀ g ∈ P, φ g = g) ∧
    (∀ a, ψ (emb F c.G a) = emb F c.G a) ∧ ∀ k, ψ (c.x k) = c.x k ^ (j + 1))

include same powers in
theorem cost_exists_frame_change_under_of_tens_quots {s : Finset E} {A : Set F} {M n ε} (ne : s.Nonempty) (a : A.Finite) (f : M.Finite) (h : Under K ε (tens (c.quots s n) (emb F c.G '' A)) M) :
    ∃ M', FrameBoundedByCost x P (s.card : ℝ)⁻¹ M M' ∧ Under K ε (emb F c.G '' A) M' := by
  classical
  obtain ⟨M₁, cost, y, small, sub⟩ := cost_exists_frame_change_approx_span (x := x) (P := P) f h
  have := ne.to_subtype
  obtain ⟨U, -, units, -⟩ := Hall.exists_units (R := K) (ι := s) countable_empty
  obtain ⟨e, v, inv⟩ := exists_vandermonde (z := fun k : s => c.x k) (fun _ _ => c.scalar ..) ((scalars_injective c).comp Subtype.val_injective)
  choose φ ψ left right fix old new using fun j => powers (e j)
  refine ⟨_, by simpa only [mul_one, Fintype.card_coe] using cost.trans (cost_frame_change_column same cost.1 left right (fun g m j => fix j g m) units this.some),
    (Under.under_move_image TestsBoundedBy.odd (a.image _)).left ((under_column (s := fun k : s => c.x k) (u := fun k => ev (emb F c.G (c.u (-k) n))) (c := fun k j => v k j * c.x (-k)) units _
      (by simp [← c.tower, old]) (fun k l => ?_) (fun k => (((𝓜.inv (c.mono _)).elim fun _ h => IsUnit.of_mul_eq_one _ (congrFun h.2.1 n)).map _).map _) ((a.image _).image od) (by simp [old])
      (forall_mem_image.2 fun b m k => ?_)).weaken small)⟩
  · simp only [new, pow_succ, mul_assoc, (c.commute_x (-k) _).eq]
    simp only [← mul_assoc, ← Finset.sum_mul, inv]
    split_ifs <;> simp [← c.x.map_add_eq_mul, *]
  · simpa only [map_mul, c.ev_x, mul_assoc] using sub _ (mul_mem_tens ⟨k, k.2, rfl⟩ m)

variable [NeZero d] {X : Tower K c.G late Unit d}

theorem exists_net {Y' : Numbers E' d} {H : Polar Unit d Y'} {z} (toric : X.IsToric H z) (scalars : ∀ a, ∀ u ∈ X.scalars a, ∀ v ∈ X.scalars a, ∃ φ, u * c.x φ = v) :
    ∃ Q, IsPolytope Q ∧ ∃ u > 0, ∀ t e : ℚ, 0 < e → 1 ≤ t - e → ∃ R ⊆ points Q, R.Finite ∧ ∃ θ, ∀ᶠ i in late,
      (θ * ·) '' (c.x '' R * X.pad (fun _ => e) i) ⊆ X.pad (fun _ => t) i ∧ 3 / 4 ≤ excess K (X.κ i * u) ((θ * ·) '' (c.x '' R * X.pad (fun _ => e) i)) ∅ := by
  have one : Pos (1 : Unit → ℚ) := fun _ => one_pos
  have body (n) (e : ℚ) : H.body n (fun _ => e) = (e : ℝ) • H.body n 1 := by simp [Polar.body]
  obtain ⟨k, big⟩ := ((H.tendsto one).eventually_const_lt (mul_pos H.v_pos (one.monomial d))).exists
  have p := H.isPolytope one.le k
  have nonneg := H.body_nonneg one.le k
  obtain ⟨f, eq⟩ : ∃ f : E' →+ E, ∀ φ ∈ points (H.body k 1), c.x (f φ) = z φ := by
    obtain ⟨θ, mem⟩ := toric.origin one.le
    have zero : θ ∈ X.scalars 1 := by simpa using mem k 0 fun G => (map_zero G).trans_le (nonneg G)
    choose! g eq using fun φ m => (scalars 1 _ zero _ (mem k φ m)).imp fun _ => (X.scalar zero).isUnit.mul_left_cancel
    obtain ⟨b, sub, gen, ind⟩ := exists_linearIndependent ℚ (points (H.body k 1))
    obtain ⟨f, ext⟩ := ((Module.Basis.span ind).constr ℚ (g ·.1)).exists_extend
    refine ⟨f, fun φ m => ?_⟩
    obtain ⟨N, ne, e⟩ : ∃ N : ℕ, N ≠ 0 ∧ c.x (N • f φ) = z (N • φ) := by
      refine Submodule.span_induction (p := fun φ _ => ∃ N : ℕ, N ≠ 0 ∧ c.x (N • f φ) = z (N • φ)) (fun φ m => ⟨1, one_ne_zero, ?_⟩) ⟨1, by simp⟩
        (fun a b _ _ ⟨N, x, e⟩ ⟨M, y, k⟩ => ⟨N * M, mul_ne_zero x y, ?_⟩) (fun q a _ ⟨N, x, e⟩ => ⟨N * q.den, mul_ne_zero x q.den_nz, ?_⟩) (gen.ge (subset_span m))
      · have := congr($ext (Module.Basis.span ind ⟨φ, m⟩))
        rw [Module.Basis.constr_basis] at this
        simpa [← eq φ (sub m)] using congrArg c.x this
      · simp only [AddChar.map_nsmul_eq_pow] at e k
        simp only [map_add, smul_add, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
        rw [pow_mul, e, pow_mul' _ N, k, ← pow_mul, ← pow_mul']
      · simp only [map_smul, mul_smul, ← smul_assoc q.den, nsmul_eq_mul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul, smul_comm N, AddChar.map_zsmul_eq_zpow]
        induction q.num using Int.negInduction with
        | nat n => simp only [natCast_zsmul, AddChar.map_nsmul_eq_pow _ n, e]
        | neg ih n => exact left_inv_eq_right_inv (a := c.x ((n : ℤ) • N • f a)) (by simp [← AddChar.map_add_eq_mul]) (by rw [ih]; simp [← AddChar.map_add_eq_mul])
    rw [z.map_nsmul_eq_pow, ← eq φ m, ← c.x.map_nsmul_eq_pow, (scalars_injective c).eq_iff, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at e
    exact (congrArg c.x (smul_right_injective E (Nat.cast_ne_zero.2 ne) e)).trans (eq φ m)
  refine ⟨_, p.comp f, _, half_pos big, fun t e pos le => ?_⟩
  obtain ⟨m, lt⟩ := exists_pow_lt_of_lt_one pos one_half_lt_one
  have small : (0 : ℚ) ≤ (1 / 2) ^ m := by positivity
  have z' := smul_nonneg (Rat.cast_nonneg (K := ℝ) |>.2 small) nonneg
  obtain ⟨C, fin, tiles⟩ := exists_tiles (p.ratCast_smul small) z' m
  rw [smul_smul, ← Rat.cast_mul, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, Rat.cast_one, one_smul] at tiles
  have sub := tiles.le.trans' (subset_add_left C fun G => (map_zero G).trans_le (z' G))
  lift C to Finset E' using fin
  obtain ⟨θ, mem⟩ := toric.origin (a := fun _ => t - e) fun _ => zero_le_one.trans le
  replace mem (φ) (i : φ ∈ points (H.body k 1)) := mem k φ fun G => (i G).trans (by rw [body]; exact le_mul_of_one_le_left (nonneg G) (Rat.cast_one.ge.trans (Rat.cast_le.2 le)))
  refine ⟨f '' C, image_subset_iff.2 fun φ m G => sub m (G.comp f), toFinite _, θ, ?_⟩
  rw [image_image, image_congr fun φ m => eq φ (sub m)]
  filter_upwards [C.eventually_all.2 fun φ m => X.smul (t := fun _ => e) (fun _ => pos) (mem φ (sub m)), toric.lower (n := k) (t := fun _ => e) (c := 3 / 4) p
    (tiles.ge.trans (add_subset_add_left (Toric.points_mono ((smul_le_smul_of_nonneg_right (Rat.cast_le.2 lt.le) nonneg).trans (body k e).ge)))) (fun _ => pos) (half_pos big)
      (half_lt_self big) (by norm_num)] with i inside rich
  obtain ⟨τ, inv⟩ := (X.scalar (mem 0 fun G => (map_zero G).trans_le (nonneg G))).isUnit.exists_left_inv
  rw [z.map_zero_eq_one, mul_one] at inv
  exact ⟨image_subset_iff.2 (mul_subset_iff.2 (forall_mem_image.2 fun φ m a k => by simpa [mul_assoc, Pi.add_def] using inside φ m (mem_image_of_mem _ k))),
    rich.trans (le_of_eq_of_le (by simp only [image_image, ← mul_assoc, inv, one_mul, image_id', image_empty]) (excess_lmul τ ..))⟩

include same powers in
theorem exists_frame {Y' : Numbers E' d} {H : Polar Unit d Y'} {z} (toric : X.IsToric H z) (scalars : ∀ a, ∀ u ∈ X.scalars a, ∀ v ∈ X.scalars a, ∃ φ, u * c.x φ = v)
    (narrow : ∀ δ > 0, ∃ e ∈ Ioc (0 : ℚ) 1, ∀ᶠ i in late, ∃ θ N, σ.Narrow δ N ∧ X.pad (fun _ => e) i ⊆ (θ * ·) '' N) (q : IsPolytope Q) (w : 𝓜.Fills W (points Q))
    (big : 0 < Volume.vol Y Q) : ∃ C > 0, ∃ (B : ℕ → Finset F) (κ : ℕ → ℝ), (∀ n, 0 < κ n) ∧
      ∀ θ > (0 : ℚ), (∀ᶠ n in late, σ.Tiny θ (B n) ∧ 1 - θ ≤ excess K (κ n) (tens (W n : Set F) (B n)) ∅) ∧ ∀ t ≥ (2 : ℚ), ∀ᶠ i in late, ∀ᶠ n in late, ∃ l M,
        FrameBoundedByCost x P (C * κ n / X.κ i) (X.pad (fun _ => t) i ∪ (l * ·) '' X.pad (fun _ => t) i) M ∧ Under K θ (emb F c.G '' tens (W n) (B n)) M := by
  obtain ⟨Q₁, q₁, u, pu, net⟩ := exists_net toric scalars
  obtain ⟨C, pC, box⟩ := exists_box σ q₁ q w.1
  let Good (θ t : ℚ) (i) (j : Term F ℕ) := ∃ l M, FrameBoundedByCost x P (5 * C / (u * Volume.vol Y Q) * (j.κ * Volume.vol Y Q) / X.κ i)
    (X.pad (fun _ => t) i ∪ (l * ·) '' X.pad (fun _ => t) i) M ∧ Under K θ (emb F c.G '' tens (W j.n) j.P) M
  have main (θ t : ℚ) (p : 0 < θ) (le : 2 ≤ t) : ∀ᶠ i in late, ∀ᶠ j in c.𝔏.toFilter, Good θ t i j := by
    obtain ⟨δ, pδ, box⟩ := box (θ / 4) (by positivity)
    obtain ⟨e, m, narrow⟩ := narrow δ pδ
    obtain ⟨R, sub, fin, a, net⟩ := net t e m.1 (by linarith [m.2])
    filter_upwards [narrow, net] with i ⟨b, N, tiny, inside⟩ ⟨pad, rich⟩
    obtain ⟨s, ne, few⟩ := box R sub fin N tiny
    refine few.mono fun j few => ?_
    have := X.κ_pos i; have := j.pos
    have f := finite_tens (W j.n).finite_toSet j.P.finite_toSet
    obtain ⟨l, M, cost, under⟩ := cost_frame_change_ruzsa_covering (P := P) same (X.finite ..) (finite_tens (s.finite_toSet.image _) (f.image _)) pad (by positivity) (by positivity) (by positivity) rich
      (few.of (Under.tens_right (.of (a * b) 1 <| forall_mem_image.2 <| forall_mem_image2.2 <| forall_mem_image.2 fun φ m _ k => let ⟨_, k, e⟩ := inside k
        ⟨_, subset_span (mul_mem_mul (mem_image_of_mem c.x m) k), by simp [← e, mul_assoc, (c.commute_x φ b).left_comm]⟩) _))
    obtain ⟨M', cost', under⟩ := cost_exists_frame_change_under_of_tens_quots same powers ne f cost.1 under
    exact ⟨l, M', by convert cost.trans cost' using 1; field_simp, under.weaken (by linarith)⟩
  have rich (θ : ℚ) (p : 0 < θ) : ∀ᶠ j in c.𝔏.toFilter, σ.Tiny θ j.P ∧ 1 - θ ≤ excess K (j.κ * Volume.vol Y Q) (tens (W j.n : Set F) j.P) ∅ :=
    (σ.base (Φ := fun _ P => σ.Tiny θ P) fun _ _ h => h θ (mod_cast p)).and ((c.reads W big).eventually_const_le 
      (by rw [(mul_eq_left₀ big.ne').1 ((c.hasMult q w _ big).trans (min_self _))]; simpa))
  obtain ⟨j, h⟩ := exists_section c.tendsto fun b : ℚ × ℚ × ℕ => (eventually_imp_distrib_left.2 (rich b.1)).and
    (eventually_imp_distrib_left.2 fun h : ∀ᶠ j in c.𝔏.toFilter, Good b.1 b.2.1 b.2.2 j => h)
  refine ⟨5 * C / (u * Volume.vol Y Q), by positivity, (j · |>.P), fun n => (j n).κ * Volume.vol Y Q, fun n => by have := (j n).pos; positivity, fun θ p =>
    ⟨(h (θ, 0, 0)).mono fun n k => ?_, fun t le => (main θ t p le).mono fun i good => (h (θ, t, i)).mono fun n k => ?_⟩⟩
  · simpa only [k.1] using k.2.1 p
  · simpa only [Good, k.1] using k.2.2 good

end FormsAsCovers.Summit.Diagonal.Layers
