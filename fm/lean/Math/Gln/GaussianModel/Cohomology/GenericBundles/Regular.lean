import Gln.GaussianModel.Cohomology.GenericBundles.RationalBundles
import Gln.GaussianModel.Cohomology.GenericBundles.KernelFormula
import Gln.GaussianModel.Cohomology.GenericBundles.Koszul

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Real Formula Preadditive
open FormsAsCovers.Hall.Angles (dim_rankFn)
open GaussianFoundations.Laurent (OpField)

section

variable {R : Type} [Ring R] [Norm R] [Neumann R] {U V W : Submodule R R} {p q u f : R}

theorem sub_mem_of_presents (h : Presents U V p q) (m : u ∈ U) : u - u * q * p ∈ V := by
  obtain ⟨v, a, _, b, rfl⟩ := Submodule.mem_sup.1 (h.sup ▸ m)
  obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 b
  have z : v * q = 0 := h.kills.le (mul_mem_img a)
  simpa [add_mul, z, mul_assoc n, h.regular]

theorem mem_of_presents (h : Presents U V p q) : p ∈ U := h.sup.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p))

theorem relDim_img_eq_norm_of_presents (h : Presents U V p q) (a : f ∈ keeping U) (b : f ∈ keeping V) : exc (img U f) V = ‖p * f * q‖ := by
  have e : img U f ⊓ V = img U f ⊓ pre ⊥ q := Submodule.ext fun u => and_congr_right fun m =>
    ⟨fun m => h.kills.le (mul_mem_img m), fun z : u * q = 0 => by simpa [z] using sub_mem_of_presents h (mem_keeping.1 a m)⟩
  rw [relDim_eq_sub_inf, e, ← relDim_eq_sub_inf, ← relDim_img_eq_relDim_pre, ← h.sup, img_sup, img_sup, eq_bot_mono (img_mono (mem_keeping.1 b)) h.kills, bot_sup_eq, img_span, img_span, relDim_bot,
    realDim_span_singleton]

theorem mrank_of_presents (h : Presents U V p q) {P Q : R} (hP : R ∙ P = U) (hQ : ∀ y, y * Q = 0 ↔ y ∈ V) {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ R)
    (a : ∀ i j, m i j ∈ keeping U) (b : ∀ i j, m i j ∈ keeping V) : mrank (m.map (P * · * Q)) ≤ mrank (m.map (p * · * q)) := by
  classical
  grw [← mrank_mul_le_right (.diagonal fun _ => P * q) (m.map (p * · * q)), ← mrank_mul_le_left (_ * _) (.diagonal fun _ => p * Q)]
  refine (congrArg _ (Matrix.ext fun i j => ?_)).le
  have x := (hQ _).2 (b i j _ (sub_mem_of_presents h (hP.le (Submodule.mem_span_singleton_self P))))
  have y := (hQ _).2 (sub_mem_of_presents h (a i j _ (mem_of_presents h)))
  simp only [sub_mul, sub_eq_zero, mul_assoc] at x y
  simp [mul_assoc, ← y, x]

theorem relDim_img_inf_sup_eq (i : f * f = f) (a : f ∈ keeping U) (b : f ∈ keeping V) (c : f ∈ keeping W) (z : exc (img V f) W = 0) :
    exc (img U f) (U ⊓ (V ⊔ W)) = exc (img U f) W := by
  rw [relDim_inf, relDim_of_le (mem_keeping.1 a), inf_of_le_left (mem_keeping.1 a), zero_add]
  refine le_antisymm (relDim_mono le_rfl le_sup_right) ?_
  grw [relDim_triangle₃ _ (img (V ⊔ W) f) W, relDim_img_img_of_idempotent i (keeping_sup b c), img_sup, relDim_sup_le, z, relDim_of_le (mem_keeping.1 c)]
  simp

end

variable {r L : ℕ} {R : Type} [OpField R] {s : Scale r}

theorem turns_little {n : ℤ} (l : |n| ≤ s.v) : (s.lines R).Turns (s.lines R) ((twists (lines r) R).obj fun _ => n).obj (π / 12) := by
  rw [show (fun _ : Fin r => n) = n • 1 by ext; simp]
  exact (s.turns_lines R l).mono (by linarith [s.le, two_le_pi])

theorem turns_level {n : ℤ} (l : |n| ≤ s.v) : (s.lines R).Turns (s.lines R) ((twists (lines r) R).obj fun _ => n).obj (π / 6) := (turns_little l).mono

variable (R) in
theorem exists_mild [NeZero L] (wide : L ≤ s.v) : ∃ M, ∀ a, Mild (s.lines R) M ((twists (lines r) R).obj (level r L (-1) a)).obj := by
  choose C h using fun a => (lines r).exists_esize_twist_le (level r L (-1) a)
  obtain ⟨N, n⟩ := Finite.exists_le C
  obtain ⟨D, D0, k⟩ : ∃ D > 0, ∀ E, (s.lines R).mass E ≤ D * ‖E‖ ∧ ‖E‖ ≤ D * (s.lines R).mass E := (Lines.exists_mass_le r s.point).imp fun _ h => ⟨h.1, h.2 R⟩
  refine ⟨D * (N * D), fun a => ⟨by positivity, (·.map _), turns_level (by have := NeZero.pos L; grind), fun E => ?_⟩⟩
  have l : ‖((twists (lines r) R).obj (level r L (-1) a)).obj E‖ ≤ C a * ‖E‖ :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) E.property.ne) (h a R E.obj)).trans (by simp [FinPart.norm_def])
  have := (s.lines R).mass_nonneg E
  grw [(k _).1, l, (k E).2, n a]
  exact le_of_eq (by ring)

theorem coe_linear {ι κ : Type} (φ : Fin (r + 1) → Matrix ι κ ℤ) {a b : Fin (L + 1)} (next : b.1 = a + 1) (v w) :
    (linear φ (fun i => vertex r L (-1) a * arrow r L _ i) v w).1 = .single a b (∑ i, φ i v w • (lines r).x i) := by
  have one (i) : (vertex r L (-1) a * arrow r L _ i).1 = .single a b ((lines r).x i) := by
    refine (rel_mul (by grind)).trans (Matrix.ext fun c d => ?_)
    simp only [rel, Matrix.of_apply, Matrix.single_apply, one_mul]
    refine @if_congr _ _ _ (_) (_) _ _ _ _ ⟨fun ⟨_, ⟨_, _⟩, _⟩ => by omega, fun _ => ⟨c, by omega⟩⟩ rfl rfl
  simp only [linear, Matrix.of_apply, AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul, one, Matrix.smul_single]
  exact (map_sum (Matrix.singleAddMonoidHom (α := MvPolynomial (Fin r × Fin 2) ℤ) a b) _ _).symm

theorem map_linear {A ι κ μ : Type} [Ring A] [Fintype μ] (f : A →ₙ+* R) (φ : μ → Matrix ι κ ℤ) (p q : R) (v : A) (x : μ → A) :
    ((linear φ (v * x ·)).map f).map (p * · * q) = linear φ fun i => p * (f v * f (x i)) * q := by
  ext; simp only [linear, Matrix.map_apply, Matrix.of_apply, map_sum, map_zsmul, map_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

namespace Model

variable (K : Model L R s) {t t' : System (Word R (Ends r L r))} {E E' : (lines r).Mod R} {e : E ⟶ (small r L R).G.obj (unit R)} {u : (small r L R).G.obj (unit R) ⟶ E'}
  {M ε : ℝ} {p q : R}

theorem exists_quotient [NeZero r] [NeZero L] (start : s.b₀ = 0) (g : Generates (small r L R).words t e) (d : Detects (small r L R).words t' u) (le : t'.space K.φ ≤ t.space K.φ)
    {Y} (f : E' ⟶ Y) : ∃ W, Definable K.φ.range W ∧ t'.space K.φ ≤ W ∧ W ≤ t.space K.φ ∧ ∀ n,
      K.c * exc (img (t.space K.φ) (K.homs n (vertex r L _ 1))) W = ((s.lines R).rankFn (angle n)).r ((e ≫ u) ≫ f) ∧
      K.c * exc (img W (K.homs n (vertex r L _ 1))) (t'.space K.φ) = ((s.lines R).rankFn (angle n)).r (e ≫ u) - ((s.lines R).rankFn (angle n)).r ((e ≫ u) ≫ f) := by
  obtain ⟨w, _, v, det, same⟩ := exists_formula (a' := 1) (level_le r) (by simp only [level_one, lines_h]; abel) (u ≫ f)
  obtain ⟨_, b, gen⟩ := exists_generates (small r L R).words t'
  have df (t : System _) : Definable K.φ.range (t.space K.φ) := t.definable fun b => ⟨b, rfl⟩
  refine ⟨_, (df t).inf ((df t').sup (df w)), le_inf le le_sup_left, inf_le_left, fun n => ?_⟩
  have h := K.centre n
  have k (t) := space_keeps t h.commute
  replace same := @same _ ((generic_angle R start n).fits.isGood fun _ => by simp [level_one, level])
  have x := relDim_img_inf_sup_eq h.idem (k t) (k t') (k w) <| (mul_eq_zero_iff_left K.pos.ne').1 <| by
    rw [← h.exc gen det, same, reassoc_of% (d b).1 ((gen b).2 ⟨𝟙 _, Category.id_comp _⟩), zero_comp, FormsAsCovers.Hall.Angles.RankFn.zero]
  rw [Category.assoc, ← same, h.exc g det, h.exc g d, rank_add_of_idem (le_inf le le_sup_left) inf_le_left (keeping_inf (k t) (keeping_sup (k t') (k w))) h.idem, x]
  exact ⟨rfl, by ring⟩

theorem cuts_small [NeZero r] [NeZero L] (start : s.b₀ = 0) (g : Generates (small r L R).words t e) (d : Detects (small r L R).words t' u) (le : t'.space K.φ ≤ t.space K.φ)
    (m : Moderate K.φ.range (K.homs 1 (vertex r L _ 1)) (K.homs 2 (vertex r L _ 1)) M ε (t.space K.φ) (t'.space K.φ)) :
    ((s.lines R).rankFn (π / 3)).r (e ≫ u) ≤ ((s.lines R).rankFn (π / 3)).r ((s.lines R).loι (π / 6) E ≫ e ≫ u) + K.c * ε ∧
    ((s.lines R).rankFn (-(π / 3))).r (e ≫ u) ≤ ((s.lines R).rankFn (-(π / 3))).r ((e ≫ u) ≫ (s.lines R).hiπ (-(π / 6)) E') + K.c * ε := by
  have a₁ : angle 1 = π / 3 := rfl
  have a₂ : angle 2 = -(π / 3) := rfl
  constructor
  · obtain ⟨Y, f, c⟩ := IsTri.cone ((s.lines R).loι (π / 6) E ≫ e ≫ u)
    obtain ⟨W, x, y, z, k⟩ := K.exists_quotient start g d le f
    have l := mul_le_mul_of_nonneg_left (m W x y z).1 K.pos.le
    rw [mul_add, mul_left_comm, (k 1).1, (k 2).1, a₁, a₂, ← rank_loι (θ := -(π / 3)) (a := π / 6), ← Category.assoc _ (e ≫ u), c.zero, FormsAsCovers.Hall.Angles.RankFn.zero] at l
    have n := (((s.lines R).rankFn (π / 3)).isExact c).ghost (e ≫ u) (𝟙 _)
    rw [Category.comp_id, Category.comp_id] at n
    linarith
  · obtain ⟨W, x, y, z, k⟩ := K.exists_quotient start g d le ((s.lines R).hiπ (-(π / 6)) E')
    have l := mul_le_mul_of_nonneg_left (m W x y z).2 K.pos.le
    rw [mul_add, mul_left_comm, (k 1).2, (k 2).2, a₁, a₂, rank_hiπ (θ := π / 3) (a := -(π / 6)) _] at l
    linarith

theorem rank_linear (g : Generates (small r L R).words t e) (d : Detects (small r L R).words t' u) (pres : Presents (t.space K.φ) (t'.space K.φ) p q)
    {ι κ : Type} [Fintype ι] [Fintype κ] (φ : Fin (r + 1) → Matrix ι κ ℤ) {a b : Fin (L + 1)} (next : b.1 = a + 1) :
    ((s.lines R).rankFn 0).r (biproduct.matrix fun v w => ((twists (lines r) R).obj (level r L (-1) a)).map e ≫
      (∑ i, φ i v w • (twists (lines r) R).times _ _ _ ((lines r).x i)) ≫ ((twists (lines r) R).obj (level r L (-1) b)).map u) ≤
        K.c * mrank (linear φ fun i => p * (K.homs 0 (vertex r L _ a) * K.homs 0 (arrow r L _ i)) * q) := by
  obtain ⟨i, x, y⟩ := exists_big r L R
  obtain ⟨P, -, hP, -⟩ := exists_operators t K.φ
  obtain ⟨-, Q, -, hQ⟩ := exists_operators t' K.φ
  obtain ⟨m, hm⟩ : ∃ m, m = linear φ fun i => vertex r L (-1) a * arrow r L _ i := ⟨_, rfl⟩
  have h := (K.realises 0).matrix (g.twist x) (d.twist x) (P := P) (Q := Q) (by rwa [System.space_map, K.comp_emb]) (by rwa [System.space_map, K.comp_emb])
    (m.map fun o => .of (.inr (Ord.inl o)))
  have l := mrank_of_presents pres hP hQ (m.map (K.homs 0)) (fun _ _ => space_keeps _ (K.commute_homs _ _)) fun _ _ => space_keeps _ (K.commute_homs _ _)
  refine le_trans ?_ (h.le.trans (mul_le_mul_of_nonneg_left ?_ K.pos.le))
  · refine rank_matrix_le (F := (s.lines R).rankFn 0) (biproduct.ι (fun a => ((twists (lines r) R).obj (level r L (-1) a)).obj E) a)
      (biproduct.π (fun a => ((twists (lines r) R).obj (level r L (-1) a)).obj E') b) fun v w => ?_
    rw [Matrix.map_apply, hm]
    exact Twists.entry _ i e u a b _ _ (coe_linear φ next v w ▸ y _)
  · rw [← map_linear, ← hm]
    exact (congrArg mrank (Matrix.ext fun _ _ => by simp only [Matrix.map_apply, FreeRing.lift_of, Sum.elim_inr, homs_apply, mul_assoc])).trans_le l

variable [NeZero r] [NeZero L] (start : s.b₀ = 0) (wide : L ≤ s.v)
include start wide

theorem exists_regular : ∃ C ≥ 1, ∀ {U V p q M ε}, 0 ≤ ε → IsFormula K.φ.range U V → Presents U V p q →
    Moderate K.φ.range (K.homs 1 (vertex r L _ 1)) (K.homs 2 (vertex r L _ 1)) M ε U V →
    ‖p * K.homs 0 (vertex r L _ 1) * q‖ ≤ ‖p * K.homs 1 (vertex r L _ 1) * q‖ + ‖p * K.homs 2 (vertex r L _ 1) * q‖ + ε →
    ∃ j : ℕ → ℝ, ‖p * K.homs 0 (vertex r L _ 1) * q‖ ≤ j 1 + C * ε ∧
      ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ] {φ : Fin (r + 1) → Matrix ι κ ℤ} {ψ : _ → Matrix κ μ ℤ}, IsPiece φ ψ → ∀ a, a + 2 ≤ L → ∃ ρ : ℝ,
        Fintype.card κ * j (a + 1) ≤ mrank (linear φ fun i => p * (K.homs 0 (vertex r L _ a) * K.homs 0 (arrow r L _ i)) * q) +
          (Fintype.card ι + Fintype.card κ) * (C * ε) + ρ ∧ ρ ≤ Fintype.card μ * j (a + 2) ∧
        ρ ≤ mrank (linear ψ fun i => p * (K.homs 0 (vertex r L _ (a + 1)) * K.homs 0 (arrow r L _ i)) * q) + (Fintype.card κ + Fintype.card μ) * (C * ε) := by
  obtain ⟨N, mild⟩ := exists_mild R wide
  have N0 := (mild 0).nonneg; have c0 := K.pos
  refine ⟨6 * N + 3, by linarith, fun {U V p q M ε} ε0 f pres m rel => ?_⟩
  obtain ⟨t, rfl⟩ := f.top.lift K.φ le_rfl
  obtain ⟨t', rfl⟩ := f.bot.lift K.φ le_rfl
  obtain ⟨E, e, g⟩ := exists_generates (small r L R).words t
  obtain ⟨E', u, d⟩ := exists_detects (small r L R).words t'
  have dim (n) : ((s.lines R).rankFn (angle n)).r (e ≫ u) = K.c * ‖p * K.homs n (vertex r L _ 1) * q‖ := by
    rw [(K.centre n).exc g d, relDim_img_eq_norm_of_presents pres (space_keeps _ (K.commute_homs _ _)) (space_keeps _ (K.commute_homs _ _))]
  obtain ⟨x, y⟩ := K.cuts_small start g d f.le m
  obtain ⟨I, P, Q, v, w, _, _, sq, t₁, t₂, between, near, small⟩ := exists_core (e ≫ u) x y ((dim 0).trans_le
    (le_trans (by grw [rel]; exact le_of_eq (by ring)) (add_le_add (add_le_add (dim 1).ge (dim 2).ge) le_rfl)))
  have bound {ι κ : Type} [Fintype ι] [Fintype κ] (φ : Fin (r + 1) → Matrix ι κ ℤ) (a : ℕ) (l : a + 1 ≤ L) :
      ((s.lines R).rankFn 0).r (linearOn φ (fun _ => (a : ℤ) + -1) (fun _ => (a + 1 : ℕ) + -1) I) / K.c ≤
        mrank (linear φ fun i => p * (K.homs 0 (vertex r L _ a) * K.homs 0 (arrow r L _ i)) * q) + (Fintype.card ι + Fintype.card κ) * ((6 * N + 3) * ε) := by
    refine (div_le_iff₀' c0).2 ((rank_core sq t₁ t₂ φ _ (level r L (-1) ⟨a, by omega⟩) (level r L (-1) ⟨a + 1, by omega⟩)).trans ?_)
    grw [K.rank_linear g d pres φ rfl, dim_rankFn, dim_rankFn, (small _ _ (mild _)).1, (small _ _ (mild _)).2]
    have : 0 ≤ (Fintype.card ι + Fintype.card κ) * (K.c * ε) := by positivity
    linarith
  refine ⟨fun a => (s.lines R).rk 0 (((twists (lines r) R).obj fun _ => (a : ℤ) + -1).obj I) / K.c, ?_, fun {ι κ μ _ _ _ _ φ ψ} h a l => ⟨_, ?_, ?_, bound ψ (a + 1) l⟩⟩
  · have k := rank_twist_one (L := 1) ((s.lines R).rankFn 0) (𝟙 I)
    simp only [CategoryTheory.Functor.map_id, FormsAsCovers.Hall.Angles.RankFn.r_id, dim_rankFn] at k
    rw [← sub_le_iff_le_add, le_div_iff₀' c0]
    refine le_trans ?_ k.le
    linarith [(dim 0).ge.trans near, show 0 ≤ K.c * N * ε by positivity]
  · grw [← bound φ a (by omega), ← add_div, ← mul_div_assoc]
    gcongr
    refine h.exact between (d := fun _ => (a + 3 : ℕ) + -1) ?_ ?_ ?_ ?_
    iterate 3 ext; simp <;> omega
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨turns_level (n := 1) ?_, turns_level ?_, turns_level ?_, turns_level ?_, turns_level ?_⟩ <;> rw [abs_le] <;> omega
  · grw [FormsAsCovers.Hall.Angles.RankFn.le_tgt, FormsAsCovers.Hall.Angles.RankFn.dim_biproduct, dim_rankFn, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    exact le_rfl

end Model

end GaussianCohomology.Angles
