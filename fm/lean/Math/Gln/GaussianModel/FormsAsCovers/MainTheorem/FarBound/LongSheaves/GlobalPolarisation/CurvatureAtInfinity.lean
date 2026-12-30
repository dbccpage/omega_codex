import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.FiniteTest

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Scales
open Grand.Limit (Divisors IsConvex SizeLE)
open FormsAsCovers.Tests (Cox Filtration)
open FormsAsCovers.Tests.Space (mem_div)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars)

variable {P : Type} [Divisors P] {d j : ℕ} [NeZero d] {C F Φ U V z u : P → ℝ} {a c q w : ℝ}

variable (d) in
theorem eventually_size (div : C ∈ (whole P).Div) (mem : u ∈ (whole P).Div) (zero : ∀ p, 0 < C p → u p = 0) : ∀ᶠ H in polars P,
    ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h g : Deg H⦄ ⦃E : (F.axes H).Mod R⦄,
      IsAmple (F.rich H) h → g.1 = u → IsThickOnMajorant E → Lies C E → size (h + g) E = size h E := by
  filter_upwards [eventually_stage (d := d) (eventually_countable_forall.2 fun n : ℕ =>
    Tests.Space.eventually_twist div (nsmul_mem mem n) (zero_mem _) fun p l => by simp [zero p l])] with H all _ _ F R _ _ _ h g E am e thick on
  obtain ⟨S, same⟩ := all R am
  obtain ⟨M, out, -⟩ := S.exists_out thick
  rw [size_eq_sum, size_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := congrArg S.out (same n M (S.lies.2 (out ▸ on)))
  rw [S.twist, S.twist, out, ← e] at this
  obtain ⟨i⟩ := Quotient.exact this
  obtain ⟨j⟩ : Nonempty ((Cox.ob E).out ≅ E) := Quotient.exact (Quotient.out_eq (Cox.ob E))
  simpa only [Tests.Mods.row_tw, show (F.cox H).deg (n • g.1) = n • g from (F.cox H).deg_ord (n • g), map_zero, add_zero, smul_add] using
    (isSize_row (n • h)).iso (Functor.mapIso _ j.symm ≪≫ i ≪≫ Functor.mapIso _ j)

omit [Divisors P] in
theorem lies_of_smul {T : Tests.Sheaves P} {M} (n : ℕ) : T.LiesOn ((n + 1 : ℝ) • C) M → T.LiesOn C M
  | ⟨k, h⟩ => ⟨k * (n + 1), by convert h using 1; module⟩

theorem exists_depth {x z : ℝ} (x0 : 0 < x) (z0 : 0 ≤ z) (n : ℕ) : ∃ i ≤ n, x ≤ 2 * (n + 1) * (x - i * z) ∧ (i < n → x ≤ 2 * (n + 1) * ((i + 2) * z - x)) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp; linarith, nofun⟩
  | succ n ih =>
  obtain ⟨i, l, a, b⟩ := ih
  have n0 := n.cast_nonneg (α := ℝ)
  have more {y : ℝ} (l : x ≤ 2 * (n + 1) * y) : x ≤ 2 * (n + 1 + 1) * y := by linarith [pos_of_mul_pos_right (x0.trans_le l) (by positivity)]
  push_cast
  obtain l | rfl := l.lt_or_eq
  · exact ⟨i, by omega, more a, fun _ => more (b l)⟩
  obtain l | l := le_total x ((i + 3 / 2) * z)
  exacts [⟨i, by omega, more a, fun _ => by nlinarith⟩, ⟨i + 1, le_rfl, by push_cast; nlinarith, by simp⟩]

theorem exists_graded (cF : IsConvex F) (cΦ : IsConvex Φ) (cz : IsConvex z) (z0 : 0 ≤ z) (m : q ∈ Set.Ioo 0 1) :
    ∃ G ∈ Set.Icc Φ (F ⊔ Φ + (1 - q)⁻¹ • z), IsConvex G ∧ ∀ i : ℕ, IsConvex (G - ((1 - q) * q ^ i) • ((F + (i : ℝ) • z) ⊔ Φ)) := by
  obtain ⟨⟨a, α⟩, ⟨b, β⟩, c, γ⟩ := And.intro (Divisors.exists_le cF) (And.intro (Divisors.exists_le cΦ) (Divisors.exists_le cz))
  have q0 := m.1; have q1 := sub_pos.2 m.2
  have sum (a b : ℝ) : HasSum (fun i : ℕ => (1 - q) * q ^ i * (a + i * b)) (a + q * ((1 - q)⁻¹ * b)) := by
    convert ((hasSum_geometric_of_lt_one q0.le m.2).mul_left ((1 - q) * a)).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one (r := q) ((abs_of_pos q0).trans_lt m.2)).mul_left ((1 - q) * b)) using 1
    exacts [funext fun _ => by ring, by field_simp]
  let g (i : ℕ) := ((1 - q) * q ^ i) • ((F + (i : ℝ) • z) ⊔ Φ)
  have size (i : ℕ) : SizeLE (g i) ((1 - q) * q ^ i * (a + b + i * c)) := fun p => by
    change |_ * max (F p + i * z p) (Φ p)| ≤ _
    grw [abs_mul, abs_of_pos (by positivity), abs_max_le_max_abs_abs, max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_add_le, abs_mul, Nat.abs_cast, α p, β p, γ p]
    linarith
  have part (s : Set ℕ) : IsConvex fun p => ∑' i : s, g i p :=
    .tsum (fun i => (IsConvex.max (cF.add (cz.const_mul i.1.cast_nonneg)) cΦ).const_mul (by positivity)) (size ·.1) ((sum (a + b) c).summable.subtype s)
  have conv p : Summable (g · p) := ((sum _ _).summable.mul_right _).of_norm_bounded (size · p)
  refine ⟨fun p => ∑' i, g i p, ⟨fun p => ?_, fun p => ?_⟩, (part .univ).congr fun p => tsum_univ (g · p), fun i => (part {i}ᶜ).congr fun p => ?_⟩
  · simpa using hasSum_le (fun i => mul_le_mul_of_nonneg_left (by simp) (by positivity)) (sum (Φ p) 0) (conv p).hasSum
  · have : 0 ≤ z p := z0 p
    exact (hasSum_le (fun i => mul_le_mul_of_nonneg_left (max_le (by simp) (le_add_of_le_of_nonneg le_sup_right (by positivity))) (by positivity)) (conv p).hasSum
      (sum (F p ⊔ Φ p) (z p))).trans (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) m.2.le))
  rw [Pi.sub_apply, ← (conv p).tsum_subtype_add_tsum_subtype_compl {i}, tsum_singleton i (g · p), add_sub_cancel_left]

set_option maxHeartbeats 600000 in
theorem always_graded {t : ∀ H : (convex P).Convex, Test H} {G} {w : ℕ → ℝ} (concavity : IsConvex (-C)) (cF : IsConvex F) (cΦ : IsConvex Φ) (cz : IsConvex z) (cU : IsConvex U)
    (z0 : 0 ≤ z) (c0 : 0 ≤ c) (a0 : 0 ≤ a) (div : V ∈ (whole P).Div) (on : ∀ p, 0 < C p → C p ≤ V p ∧ ∀ i : ℕ, V p < (i + 2) * z p → Φ p ≤ F p + i * (c * z p))
    (w0 : 0 ≤ w) (lim : Tendsto w atTop (𝓝 0)) (each : ∀ i : ℕ, IsConvex (G - w i • ((F + (i : ℝ) • c • z) ⊔ Φ)))
    (bound : ∀ i : ℕ, ∀ᶠ H in polars P, Always d H (U + w i • F) {C ⊓ (V - (i : ℝ) • z)} fun _ χ m => |t H χ| ≤ a * m) :
    ∀ᶠ H in polars P, Always d H ((2 : ℝ) • (U + G)) {C} fun _ χ m => |t H χ| ≤ 4 ^ Cox.const d 0 * a * m := by
  have dz := mem_div (Y := whole P) cz; have dF := mem_div (Y := whole P) cF; have dΦ := mem_div (Y := whole P) cΦ; have dC := Exact.div_of_concave concavity
  let e (i : ℕ) := w i • (F + (i : ℝ) • c • z - (F + (i : ℝ) • c • z) ⊔ Φ)
  have de i : e i ∈ (whole P).Div := by unfold e; divisor
  let piece (n : ℕ) (i : Fin (n + 1)) := (n + 1 : ℝ) • if i < n then (V - (i : ℝ) • z) ⊓ ((i + 2 : ℝ) • z - V) else V - (i : ℝ) • z
  filter_upwards [Fibres.polars_mem dF, eventually_countable_forall.2 fun i : ℕ => (bound i).and <| (Fibres.polars_mem (de i)).and <|
    eventually_size d (C := C ⊓ ((i + 2 : ℝ) • z - V)) (by divisor) (de i) fun p l => by simp [e, (on p (lt_inf_iff.1 l).1).2 i (sub_pos.1 (lt_inf_iff.1 l).2)],
    eventually_countable_forall.2 fun n => eventually_pieces d (o := 0) .zero le_rfl concavity (G := piece n) (fun i => by unfold piece; split <;> divisor) fun p l => by
      obtain ⟨i, le, x, y⟩ := exists_depth (l.trans_le (on p l).1) (z0 p) n
      refine ⟨⟨i, by omega⟩, (on p l).1.trans ?_⟩
      unfold piece
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
      split_ifs with l
      exacts [min_rec' (_ ≤ _ * ·) x (y l), x]] with H mF all cut _ _ Γ R _ _ _ h E am big thick lies
  have half : IsAmple (Γ.rich H) ((2⁻¹ : ℝ) • h) := am.smul (by norm_num)
  obtain ⟨k, dom, k0⟩ := ((half.eventually ⟨F, mF⟩).and (eventually_gt_atTop 0)).exists
  obtain ⟨n, small⟩ := ((lim.mul_const (k : ℝ)).eventually_le_const (u := 1) (by simp)).exists
  refine cut n (t := fun E => t H E.obj.chi) am (by simpa using! am.nef) (fun _ _ _ e _ _ _ => test_ext _ e) a a0 (fun i E sits lies => ?_) E ⟨thick, off_zero, lies C rfl⟩
  have less {W} (l : ∀ p, piece n i p ≤ (n + 1) * W p) : Lies (C ⊓ W) E := lies_of_smul n <| lies.mono fun p q =>
    min_rec' (_ ≤ (n + 1 : ℝ) * ·) (inf_le_left.trans (le_mul_of_one_le_left (lt_inf_iff.1 q).1.le (le_add_of_nonneg_left n.cast_nonneg))) (inf_le_right.trans (l p))
  have deep : Lies (C ⊓ (V - (i : ℝ) • z)) E := less fun p => mul_le_mul_of_nonneg_left (by split; exacts [inf_le_left, le_rfl]) (by positivity)
  have top := (IsConvex.max (cF.add ((cz.const_mul c0).const_mul i.1.cast_nonneg)) cΦ).const_mul (w0 i)
  replace big := big.const_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  obtain ⟨bound, mem, same⟩ := all i
  obtain l | l := i.is_le.lt_or_eq
  swap
  · exact bound am ((((big.add ((each i).add top)).add (IsConvex.const_mul dom.2 (w0 n))).add (IsConvex.const_mul half.nef (sub_nonneg.2 small))).congr fun _ => by simp [l]; ring)
      sits.1 (Set.forall_mem_singleton.2 deep)
  have rest := (big.add (each i)).add (((cz.const_mul c0).const_mul i.1.cast_nonneg).const_mul (w0 i))
  rw [← same (g := ⟨_, mem⟩) am rfl sits.1 (less fun p => mul_le_mul_of_nonneg_left (by rw [ite_eq_left l]; exact inf_le_right) (by positivity))]
  exact bound (half.imp fun _ => .imp_right fun k => ((IsConvex.add k rest).add (cU.add (cF.const_mul (w0 i)))).congr fun _ => by simp [e]; ring)
    ((IsConvex.add half.nef rest).congr fun _ => by simp [e]; ring) sits.1 (Set.forall_mem_singleton.2 deep)

theorem always_product {ι : Type} {k : List ι} {θ : ι → ℕ → Tests.Poly P} (a0 : 0 < a) (each : ∀ x ∈ k, ∀ᶠ T in (whole P).rich, Exact.Fit (Exact.modelConstantsCost d) T → T.H - U ∈ T.Nef →
    (∃ A, ∀ᶠ j in atTop, FormsAsCovers.Near.NormOn T (fun _ => True) (θ x j) A) ∧ ∀ ε > 0, ∀ᶠ j in atTop, Exact.NormLocal T C (θ x j) a ε) (cU : IsConvex U) :
    ∀ᶠ H in polars P, Always d H U {C} fun _ χ m => |product d H k θ χ| ≤ (2 * a) ^ k.length * m := by
  filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 each)] with H all _ _ F R _ _ _ h E am u thick on
  obtain ⟨S, all⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
  replace all x m := all x m S.fit (S.above cU u)
  obtain ⟨A, A0, broad⟩ := ((eventually_gt_atTop (0 : ℝ)).and (k.finite_toSet.eventually_all.2 fun x m => (all x m).1.elim fun A l => (eventually_ge_atTop A).mono fun B le =>
    show ∀ᶠ j in atTop, FormsAsCovers.Near.NormOn S.T (fun _ => True) (θ x j) B from l.mono fun _ l _ _ t M q => by have := t.2; have := S.T.mass_nonneg M; grw [l t q, le])).exists
  rw [← mass, ← chi, ← S.chi, product, ← S.const]
  refine abs_prod_le S.div (fun n χ => S.T.IsTest (fun _ => True) (A ^ n) χ ∧ S.T.IsTest (S.T.LiesOn C) ((2 * a) ^ n) χ) (by simpa using ⟨S.test _, S.test _⟩)
    (fun x m => ?_) fun χ t => t.2.le (S.lies.2 (e ▸ on C rfl))
  filter_upwards [(Set.finite_Iio k.length).eventually_all.2 fun n _ => (all x m).2 (a * (2 * a) ^ n / A ^ n) (by positivity), broad x m] with j lean broad n lt χ ⟨s, t⟩
  have add := S.T.thick_top.additive_op s.1 (θ x j)
  exact ⟨⟨add, by positivity, fun _ => (broad s trivial).trans_eq (by ring)⟩, add.mono fun _ _ => trivial, by positivity,
    fun on => (lean n lt s t on).trans_eq (by rw [div_mul_cancel₀ _ (by positivity)]; ring)⟩

end FormsAsCovers.Summit.Far.Long
