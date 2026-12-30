import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ThickThinComparison

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True.Wall (Data Scale)
open FormsAsCovers.Near.Copy (whole isWhole)
open Grand.Limit (Divisors IsConvex IsOperation)
open MvPolynomial (X)
variable {P : Type} [Divisors P] {m i : ℕ} {H G W D E u v : P → ℝ} {Θ : Tests.Poly P} {c : ℝ} {t : Term P} {π : Patches P}

theorem convex_square (a : (whole P).Dominates H u) (b : (whole P).Dominates H W) (l : ∀ p, |u p| ≤ W p) : IsConvex fun p => 4 * H p + u p ^ 2 / W p := by
  have pos p := (abs_nonneg _).trans (l p)
  have ratio p : ∃ r, |r| ≤ 1 ∧ u p = r * W p := ⟨u p / W p, by rw [abs_div, abs_of_nonneg (pos p)]; exact div_le_one_of_le₀ (l p) (pos p),
    (div_mul_cancel_of_imp fun z => by simpa [z] using l p).symm⟩
  choose r le e using ratio
  have sq p : u p ^ 2 / W p = r p ^ 2 * W p := by rw [e]; by_cases z : W p = 0 <;> [simp [z]; field_simp]
  have op : IsOperation 2 ![u, W] fun p => r p ^ 2 * W p := fun p => ⟨![2 * r p, -r p ^ 2],
    Fin.forall_fin_two.2 ⟨by simpa using le p, by simp; nlinarith [abs_le.1 (le p)]⟩, by simp [e]; ring, fun q => by simp [e]; nlinarith [mul_nonneg (pos q) (sq_nonneg (r p - r q))]⟩
  exact (op.convex (H := ![H, H]) (Fin.forall_fin_two.2 ⟨⟨a.1, a.2⟩, b.1, b.2⟩)).congr fun p => by simp [sq]; ring

theorem dominates_product (h : ∀ x ∈ ({u, v, W, u * (u / W), v * (v / W)} : Set _), (whole P).Dominates H x) (lu : ∀ p, |u p| ≤ W p) (lv : ∀ p, |v p| ≤ W p) :
    (whole P).Dominates ((9 : ℝ) • H) (u * (v / W)) := by
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at h
  obtain ⟨a, b, w, x, y⟩ := h
  have one {v} (b : (whole P).Dominates H v) (lv : ∀ p, |v p| ≤ W p) := ((convex_square (u := fun p => (u p + v p) / 2)
    ⟨((IsConvex.add a.1 b.1).div_const zero_le_two).congr fun _ => by dsimp; ring, ((IsConvex.add a.2 b.2).div_const zero_le_two).congr fun _ => by dsimp; ring⟩ w
    fun p => by grw [abs_div, abs_add_le, lu, lv]; simp).const_mul zero_le_two).add ((IsConvex.add x.2 y.2).div_const zero_le_two)
  exact ⟨(one b lv).congr fun _ => by dsimp; ring, (one (v := -v) ⟨sub_eq_add_neg H v ▸ b.2, by simpa using b.1⟩ (by simpa)).congr fun _ => by dsimp; ring⟩

variable (Θ) in
structure Times (θ : Tests.Poly P) (u : P → ℝ) : Prop where
  div : u ∈ (whole P).Div
  eq (G : P → ℝ) : (whole P).toChow G θ = (whole P).cls G u * (whole P).toChow G Θ

namespace Times
variable {θ ξ : Tests.Poly P}

theorem of (d : u ∈ (whole P).Div) : Times Θ (X u * Θ) u := ⟨d, fun _ => map_mul ..⟩

theorem sub (a : Times Θ θ u) (b : Times Θ ξ v) : Times Θ (θ - ξ) (u - v) := ⟨sub_mem a.1 b.1, fun G => by rw [map_sub, a.2, b.2, cls_sub a.1 b.1, sub_mul]⟩

theorem smul (a : Times Θ θ u) (c : ℝ) : Times Θ (c • θ) (c • u) := ⟨Submodule.smul_mem _ c a.1, fun G => by rw [toChow_smul, a.2, cls_smul c a.1, Algebra.smul_def, mul_assoc]⟩

theorem op_eq (a : Times Θ θ u) (b : Times Θ ξ v) (d : G ∈ (whole P).Div) (h : ∀ p, 0 < G p → u p = v p) :
    ∀ᶠ T in (whole P).rich, ∀ {c χ M}, T.IsTest (fun _ => True) c χ → T.LiesOn G M → T.op θ χ M = T.op ξ χ M :=
  (eventually_null (ζ := θ - ξ) (toChow_eq.1 (by rw [a.2 G, b.2 G, Space.cls_congr h a.1 b.1])) d).mono fun T h _ _ _ t on => sub_eq_zero.1 (by simpa using h (t.mono (by simp)) on)

end Times

namespace Term
variable (t W D)

def rampWeight : P → ℝ := (2 : ℝ) • t.first ((2⁻¹ : ℝ) • (W ⊔ 0))

def edgePart : P → ℝ := (2 : ℝ) • t.first (((2⁻¹ : ℝ) • W ⊓ (2 : ℝ) • (W - t.e)) ⊔ 0)

def firstSubRampRatio : P → ℝ := t.first D - D * (t.rampWeight W / (W ⊔ 0))

def heart (n : ℕ) (c : ℝ) : P → ℝ := ((8 : ℝ) • t.e - (4 : ℝ) • W) ⊓ ((2 : ℝ) • W - (n + 1 : ℝ) • ((t.rampWeight W - c • W) ⊔ -(t.rampWeight W - c • W)))

def pieces : Set (P → ℝ) := {t.firstSubRampRatio W D ⊔ 0, -t.firstSubRampRatio W D ⊔ 0, t.edgePart W, W ⊔ 0, t.edgePart W * (t.edgePart W / (W ⊔ 0)), t.first (D ⊓ ((4 : ℝ) • (W - t.e) ⊔ 0))}

variable {t W D} {p : P} {n : ℕ}

omit [Divisors P] in
theorem rampWeight_eq_mul (pos : 0 < W p) (le : W p ≤ 2 * t.e p) : t.rampWeight W p = t.f p * W p := by
  dsimp [rampWeight, first]; rw [max_eq_left pos.le, min_eq_left (by linarith)]; ring

omit [Divisors P] in
theorem heart_eq (pos : 0 < W p) (le : W p ≤ 2 * t.e p) : t.heart W n c p = min (8 * t.e p - 4 * W p) ((2 - (n + 1) * |t.f p - c|) * W p) := by
  show min _ (2 * W p - (n + 1) * |t.rampWeight W p - c * W p|) = _
  rw [rampWeight_eq_mul pos le, ← sub_mul, abs_mul, abs_of_pos pos, ← mul_assoc, ← sub_mul]; rfl

omit [Divisors P] in
theorem of_heart (h : 0 < t.heart W n c p) : 0 < W p ∧ W p < 2 * t.e p ∧ (n + 1) * |t.f p - c| < 2 := by
  obtain ⟨a, b⟩ : 0 < 8 * t.e p - 4 * W p ∧ 0 < 2 * W p - (n + 1) * |t.rampWeight W p - c * W p| := lt_min_iff.1 h
  have pos : 0 < W p := pos_of_mul_pos_right (b.trans_le (sub_le_self _ (by positivity))) zero_le_two
  rw [heart_eq pos (by linarith)] at h
  exact ⟨pos, by linarith, sub_pos.1 (pos_of_mul_pos_left (lt_min_iff.1 h).2 pos.le)⟩

variable (t W) in
def part (n : ℕ) : Option (Finset.Icc (-(n + 1) : ℤ) (n + 1)) → P → ℝ
  | none => (6 : ℝ) • W - (8 : ℝ) • t.e
  | some a => t.heart W n (a.1 / (n + 1))

omit [Divisors P] in
theorem exists_part (n) (one : |t.f p| ≤ 1) (pos : 0 < W p) : ∃ a, W p ≤ t.part W n a p := by
  obtain l | l := le_total (8 * t.e p) (5 * W p)
  · exact ⟨none, by dsimp [part]; linarith⟩
  have q : (0 : ℝ) < n + 1 := by positivity
  replace one := abs_le.1 one
  refine ⟨some ⟨⌊(n + 1) * t.f p⌋, Finset.mem_Icc.2 ⟨Int.le_floor.2 (by push_cast; nlinarith), Int.floor_le_iff.2 (by push_cast; nlinarith)⟩⟩, ?_⟩
  rw [part, heart_eq pos (by linarith), sub_div' q.ne', abs_div, abs_of_pos q, mul_div_cancel₀ _ q.ne', mul_comm (t.f p), Int.self_sub_floor, Int.abs_fract]
  exact le_min (by linarith) (le_mul_of_one_le_left pos.le (by linarith [Int.fract_lt_one ((n + 1) * t.f p)]))

theorem abs_level (a : Finset.Icc (-(n + 1) : ℤ) (n + 1)) : |(a.1 / (n + 1) : ℝ)| ≤ 1 := by
  rw [abs_div, abs_of_pos (a := (n + 1 : ℝ)) (by positivity), div_le_one (by positivity)]; exact_mod_cast abs_le.2 (Finset.mem_Icc.1 a.2)

variable (h : t.IsValid m) (dW : W ∈ (whole P).Div) (one : ∀ p, |t.f p| ≤ 1)
include h

include one in
theorem IsValid.abs_first (pos : 0 ≤ D) (p) : |t.first D p| ≤ min (D p) (t.e p) := by grw [Term.first, Pi.mul_apply, abs_mul, one, one_mul, abs_of_nonneg (le_inf pos h.1 p)]; rfl

include one in
theorem IsValid.abs_rim_le_max (p) : |t.edgePart W p| ≤ max (min (W p) (min (2 * t.e p) (4 * (W p - t.e p)))) 0 := by
  have : 0 ≤ t.e p := h.1 p
  grw [edgePart, Pi.smul_apply, smul_eq_mul, abs_mul, abs_two, h.abs_first one le_sup_right]; dsimp; clear * - this; grind

include dW

theorem IsValid.ramp_mem_div : t.rampWeight W ∈ (whole P).Div := Submodule.smul_mem _ _ (h.first (by divisor) (smul_nonneg (by simp) le_sup_right))

theorem IsValid.part_div (n a) : t.part W n a ∈ (whole P).Div := by have := h.ramp_mem_div dW; have := h.3.1; cases a <;> simp only [part, heart] <;> divisor

include one in
theorem IsValid.pieces_div (d : D ∈ (whole P).Div) (pos : 0 ≤ D) (le : D ≤ W ⊔ 0) : t.pieces W D ⊆ (whole P).Div := by
  have band : W ⊔ 0 ∈ (whole P).Div := by divisor
  have firstSubRampRatio : t.firstSubRampRatio W D ∈ (whole P).Div := sub_mem (h.first d pos) (product_div d (h.ramp_mem_div dW) band (fun p => (abs_of_nonneg (pos p)).trans_le (le p)) fun p => by
    grw [rampWeight, Pi.smul_apply, smul_eq_mul, abs_mul, h.abs_first one (smul_nonneg (by simp) le_sup_right), min_le_left]; simp)
  have rim : t.edgePart W ∈ (whole P).Div := Submodule.smul_mem _ _ (h.first (by have := h.3.1; divisor) le_sup_right)
  have low p := (h.abs_rim_le_max (W := W) one p).trans (max_le_max_right 0 (min_le_left ..))
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [sup_div firstSubRampRatio (zero_mem _), sup_div (neg_mem firstSubRampRatio) (zero_mem _), rim, band, product_div rim rim band low low,
    h.first (by have := h.3.1; divisor) (le_inf pos le_sup_right)]

end Term

variable {S : Data (whole P)}

theorem exists_onEdge (h : S.IsEdge G Θ) (pc : 0 < c) (A : ℝ) : ∃ b > 0, ∀ᶠ x : Scale P in S.late, ∀ s > 0, NormOn x.T (fun M => x.T.Kills (c • G) M ∧ KilledByDominatedDivisor x.T c (S.deep x.l) M) Θ s →
    ∀ {v}, x.T.Dom A v → (∀ p, |v p| ≤ 4 * G p) → NormOn x.T (x.T.LiesOn (S.deep x.l)) (X v * Θ) (b * s) := by
  obtain ⟨θ, pθ, -, keep⟩ := S.exists_eventually_kills_and_firm h.tame h.nonneg pc
  obtain ⟨δ, dom, ⟨pδ, small⟩, -, less⟩ := ((S.eventually_dom (Submodule.smul_mem _ (4 : ℝ) h.tame) (c := 2⁻¹) (by simp)).and
    (Eventually.and (Ioc_mem_nhdsGT (show 0 < θ / 16 by positivity)) (Ioc_mem_nhdsGT (show 0 < 2⁻¹ / (|A| + 1) by positivity)))).exists
  have := local_to_sheaf_const_pos S.F; have := S.L_pos
  refine ⟨2 * (S.L * fee S.F * fee S.F / δ), by positivity, ?_⟩
  filter_upwards [keep, S.depth (.of_forall fun l => S.F.rich (S.abs_le_of_killed_case (concave_deep S.band l) pc)), dom, S.layered,
    S.theories (price_eventually_theory_constants_eq S.F), S.rich (eventually_div (Submodule.smul_mem _ (4 : ℝ) (Infinity.Norm.Setup.tame_div h.tame)))]
    with x keep firm dom layers price dG s ps edge v dv le a χ t M on
  have deep : NormOn x.T (fun M => x.T.Kills (θ • G) M ∧ x.T.LiesOn (S.deep x.l) M) Θ (S.L * s) := fun a χ t M on =>
    (firm layers (mul_nonneg ps.le t.2) (thick_top.additive_op t.1 Θ) on.2 fun N i f => edge t ⟨(keep on.1 i).1, f⟩).trans_eq (by ring)
  have := t.nonneg
  have one {E} (e : x.T.Eff E) (d : x.T.Dom 1 (δ • E)) (le : ∀ p, E p ≤ 8 * G p) : |x.T.op (X E * Θ) χ M| ≤ S.L * fee S.F * fee S.F / δ * s * a * x.T.mass M := by
    have f := eff_smul e pδ.le
    refine le_of_mul_le_mul_left ((abs_mul_le_cone deep e pδ d t ⟨x.T.kills_mono (x.T.kills_cone f M) fun p _ => ?_, (thick_liesOn _).cone f on⟩).trans ?_) pδ
    · have : 0 ≤ G p := h.nonneg p
      dsimp; grw [le, small]; linarith
    grw [price.1, mass_cone_le f le_rfl d, price.1]; apply le_of_eq; field_simp
  have p := one (E := (4 : ℝ) • G) ⟨dG, smul_nonneg zero_le_four h.nonneg⟩ (dom.mono (by norm_num)) fun p => by dsimp; linarith [abs_le.1 (le p)]
  have q := one (E := (4 : ℝ) • G + v) ⟨add_mem dG dv.div, fun p => by dsimp; linarith [abs_le.1 (le p)]⟩ (smul_add δ _ v ▸ (dom.add (dv.smul (abs_of_pos pδ).le)).mono (by
    grw [(le_abs_self A).trans (lt_add_one _).le, less]; apply le_of_eq; field_simp; norm_num)) fun p => by dsimp; linarith [abs_le.1 (le p)]
  rw [op_mul] at p q ⊢
  rw [thick_top.op_X_add (thick_top.additive_op t.1 Θ) trivial dG dv.div] at q
  rw [abs_le] at p q ⊢; constructor <;> linarith [p.1, p.2, q.1, q.2]

end FormsAsCovers.Summit.Exact
