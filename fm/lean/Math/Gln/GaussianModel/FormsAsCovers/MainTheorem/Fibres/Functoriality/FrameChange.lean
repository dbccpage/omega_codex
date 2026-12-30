import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ChartNets
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Symmetry

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp FormsAsCovers.Tube NumberField Filter Grand Grand.𝔸
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph)

variable {n N d : ℕ} {P : Type} [Divisors P] {Ω : Set P} {c c' : P → Chain n} {τ τ' : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N]
  {f : Lattices n N → ℝ} {σ : ℝ} {x : frames n}

def moved (x : frames n) (f : Lattices n N → ℝ) (z : Lattices n N) : ℝ := f (mark N x.1 • z)

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem smul_span (x y : Frame n) : mark N x • span N y = span N (x * y) := by rw [span, span, map_mul]; rfl

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem spot_smul (x : Frame n) (z : Lattices n N) : spot (mark N x • z) = spot (span N x) + spot z :=
  QuotientGroup.induction_on z fun z => spot_mul (N := N) (x := x) (y := (z.1, 1))

theorem IsSmooth.moved (h : IsSmooth f) (x) : IsSmooth (moved x f) := fun y m => by simpa only [Fibres.moved, smul_span, mul_assoc] using h _ (mul_mem x.2 m)

theorem moved_weight {φ g} (t : IsTame N φ) (e : rep n g = adelic x.1) (χ) :
    moved x (weight N φ χ) = weight N (fun h => φ (h * g⁻¹)) fun s => χ (spot (span N x.1) + s) := by
  have act {g x} (e : rep n g = adelic x) h : mark N x • lattice N h = lattice N (g * h) := by
    obtain ⟨y, γ, k⟩ := Cusp.exists_global h
    rw [← lattice_global γ, ← lattice_global (g := g * h) γ, lattice_frame k, mul_assoc, lattice_frame (x := x * y) (by rw [map_mul, e, k, map_mul]), smul_span]
  ext z
  rw [moved, weight, weight, spot_smul]
  congr 2
  by_cases m : ∃ h, lattice N h = z
  · obtain ⟨h, rfl⟩ := m
    have eq h : φ (h⁻¹ * g⁻¹) = value N φ (mark N x.1 • lattice N h) := by rw [act e, value_lattice t.left t.level, mul_inv_rev]
    exact (eq h).symm.trans (Function.FactorsThrough.extend_apply (g := fun h => φ (h⁻¹ * g⁻¹)) (fun _ _ k => by simp only [eq, k]) ..).symm
  rw [value_zero m, value_zero fun ⟨h, k⟩ => m ⟨g⁻¹ * h, by rw [← act (x := x.1⁻¹) (by simp only [map_inv, e]), k, map_inv, inv_smul_smul]⟩]

variable (c c' τ τ' x) in
structure IsMoved : Prop where
  chain (p) : c' p = (Frame.toGL x.1)⁻¹ • c p
  graph (p s) : τ' p s = τ p (position (Frame.toGL x.1) + s)

def Chart.move (i : Chart N Ω c τ) (h : IsMoved c c' τ τ' x) : Chart N Ω c' τ' := by
  refine ⟨x⁻¹ * i.frame, i.δ, i.patch, funext h.1 ▸ i.units.smul _, ?_⟩
  have e p : view (c' p) 1 = view (c p) (Frame.toGL x.1) := by simp [h.1, view, mul_smul]
  have see p y : look (view (c' p) 1) ((x⁻¹ * i.frame).1 * y) = look (view (c p) 1) (i.frame.1 * y) := by simp [e, view_toGL, look_look, mul_assoc]
  have zp p : (view (c' p) 1).zp N = (view (c p) 1).zp N := by rw [e, view_zParameter, view_zParameter]
  have graph p y : τ' p (-Real.log |((x⁻¹ * i.frame).1 * y).1.1.det|) = τ p (-Real.log |(i.frame.1 * y).1.1.det|) := by
    simp only [h.2, position_toGL, ← spot_span (N := N), ← spot_mul]; simp [mul_assoc]
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := i.isChart
  constructor <;> (try simp only [Global.move, see, zp, graph]) <;> assumption

theorem Chart.point_move (i : Chart N Ω c τ) (h : IsMoved c c' τ τ' x) (p) : mark N x.1 • (i.move h).point p = i.point p := by
  simp [point, smul_span, move, Global.move, mul_assoc]

variable [NeZero n]

theorem Falls.moved {C e} (h : Falls f C e) (x : frames n) : Falls (moved x f) (size x.1⁻¹.1 ^ e * C) e := by
  have := size_pos x.1⁻¹.1
  refine ⟨mul_pos (by positivity) h.1, fun z ne => ?_⟩
  obtain ⟨y, m, eq, le⟩ := h.2 _ ne
  have := size_pos (x.1⁻¹.1 * y.1)
  exact ⟨_, mul_mem (inv_mem x.2) m, by rw [← smul_span, eq, map_inv, inv_smul_smul], by grw [Prod.fst_mul, size_mul, mul_pow, mul_assoc, Fibres.moved, le]⟩

omit [NeZero n] in
theorem near_moved (h : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) (x : frames n) : (moved x f).support ⊆ {z | |spot z - (σ - spot (span N x.1))| ≤ 1 / 4} :=
  fun z ne => by simpa [spot_smul, sub_sub_eq_add_sub, add_comm] using h ne

theorem IsRapid.moved (w : IsRapid f σ) (x : frames n) : IsRapid (moved x f) (σ - spot (span N x.1)) :=
  ⟨w.1.moved x, near_moved w.2 x, fun e => ⟨_, (w.3 e).choose_spec.moved x⟩⟩

def ChartNet.move (W : ChartNet N Ω c τ) (h : IsMoved c c' τ τ' x) : ChartNet N Ω c' τ' where
  chart l := (W.chart l).move h
  bump l := moved x (W.bump l)
  smooth l := (W.smooth l).moved x
  mem l _ := W.mem l _
  core l z ne := (W.core l ne).imp fun g => .imp_left fun e => smul_left_cancel (mark N x.1) (by simp [← e, smul_span, Chart.move, mul_assoc])
  cover := by
    obtain ⟨A, pos, M, k⟩ := W.cover
    refine ⟨_, mul_pos pos (size_pos x.1.1), M, fun y m => (k _ (mul_mem x.2 m)).imp fun l k => ⟨?_, by rw [moved, smul_span, k.2]⟩⟩
    have := size_pos (x.1.1 * y.1)
    grw [k.1, Prod.fst_mul, size_mul, mul_assoc]
  bounded := W.bounded

theorem ChartNet.test_move (W : ChartNet N Ω c τ) (h : IsMoved c c' τ τ' x) (T f) : (W.move h).net.test T (moved x f) = W.net.test T f := by
  refine funext₃ fun B χ M => tsum_congr fun l => congrArg ((W.chart l).patch.test T · B χ M) (congrArg Classical.epsilon (funext fun w => ?_))
  have e p : ((W.move h).net.part l * moved x f) (((W.chart l).move h).point p) = (W.net.part l * f) ((W.chart l).point p) := by
    simp [Atlas.Net.part, net, move, moved, Chart.point_move]
  exact forall_congr fun p => congrArg (_ → _ = ·) (e p)

variable {Z : P → ℝ} {pr pr' : P → Pair n} [NeZero d]

theorem IsSpecial.test_moved (h : IsSpecial Z N pr) (h' : IsSpecial Z N pr')
    (m : IsMoved (fun p => (pr p).chain) (fun p => (pr' p).chain) (fun p => graph (pr p).det) (fun p => graph (pr' p).det) x) (w : IsRapid f σ) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∀ M, T.LiesOn Z M → test pr' T (moved x f) Z χ M = test pr T f Z χ M := h.1.of_inner <| by
  have W := ChartNet.of h.charts
  filter_upwards [h.test_eq_net_test rfl W w, h'.test_eq_net_test (Set.ext fun p => by simp [m.1 p]) (W.move m) (w.moved x)] with I e e' a χ t
  exact I.forall_iff.2 fun M => by rw [e t, e' t, W.test_move]

omit [Divisors P] in
theorem isMoved_move [Graph.IsGauss (Fld n)] {g h e} (eq : Frame.toGL x.1 = (Subtype.val g)⁻¹) :
    IsMoved (fun p => (pr p).chain) (fun p => (Pair.move g h e (pr p)).chain) (fun p => graph (pr p).det) (fun p => graph (Pair.move g h e (pr p)).det) x :=
  ⟨by simp [eq], fun p s => .trans (by simp [eq, position, e]) (Graph.graph_smul (pr p).det_fixed h.2 _)⟩

end FormsAsCovers.Summit.Fibres
