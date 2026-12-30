import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Basic
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.TubeEdges

noncomputable section
namespace FormsAsCovers.Summit.Exact
open FormsAsCovers.Tests Filter FormsAsCovers.Near FormsAsCovers.Near.Copy NumberField
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex majorant majorant_pos DominatedSizeLE SizeLE IsOperation clip)
open FormsAsCovers.Graph (Pair)
open MvPolynomial (X rename)
variable {P Q Λ : Type} [Divisors P] [Divisors Q] [PseudoMetricSpace Λ] {ρ : Q → P} {z W u e ξ η : P → ℝ} {g : P → Λ} {S : Set P} {k : ℕ}

theorem exists_tangent (x : ℝ) (e : ℝ) : ∃ t : ℝ, |t| ≤ 2 ∧ ∀ s : ℝ, |s| ≤ 2 → s * x - s ^ 2 / 2 * e ≤ t * x - t ^ 2 / 2 * e :=
  ((isCompact_Icc (a := -2) (b := (2 : ℝ))).exists_isMaxOn (f := fun s => s * x - s ^ 2 / 2 * e) ⟨0, by simp⟩ (by fun_prop)).imp
    fun _ h => ⟨abs_le.2 h.1, fun s m => isMaxOn_iff.1 h.2 s (abs_le.1 m)⟩

theorem nearWeighs_part (h : NearWeighs (whole P) z W e g e) (de : e ∈ (whole P).Div) (du : u ∈ (whole P).Div) (pu : 0 ≤ u) (le : u ≤ e) : NearWeighs (whole P) z W e g u := by
  obtain ⟨H, dH, h⟩ := h
  obtain ⟨⟨E, dE⟩, U, dU⟩ := And.intro (Space.exists_dominates de) (Space.exists_dominates du)
  choose t bound top using exists_tangent
  have convex {A x} (d : (whole P).Dominates A x) : IsConvex fun p => 2 * (A p + E p) + (t (x p) (e p) * x p - t (x p) (e p) ^ 2 / 2 * e p) := by
    have op : IsOperation 2 ![x, e] fun p => t (x p) (e p) * x p - t (x p) (e p) ^ 2 / 2 * e p := fun p =>
      ⟨![t (x p) (e p), -(t (x p) (e p) ^ 2 / 2)], Fin.forall_fin_two.2 ⟨bound .., by dsimp; rw [abs_le]; constructor <;> nlinarith [abs_le.1 (bound (x p) (e p))]⟩,
        by simp [sub_eq_add_neg], fun q => by simpa [sub_eq_add_neg] using top (x q) (e q) _ (bound (x p) (e p))⟩
    simpa using op.convex (H := ![A, E]) (Fin.forall_fin_two.2 ⟨⟨d.1, d.2⟩, dE.1, dE.2⟩)
  have near {x e a δ : ℝ} (p : 0 < e) (small : |a| ≤ 2) (close : |x - a * e| ≤ δ) : |t x e * x - t x e ^ 2 / 2 * e - a ^ 2 / 2 * e| ≤ 2 * δ := by
    have one {s : ℝ} (l : |s| ≤ 2) := abs_le.1 (show |s * (x - a * e)| ≤ 2 * δ by grw [abs_mul, l, close])
    exact abs_le.2 ⟨by linarith [top x e a small, (one small).1], by linarith [(one (bound x e)).2, mul_nonneg p.le (sq_nonneg (t x e - a))]⟩
  let J p := 2 * (U p + E p) + (t (u p) (e p) * u p - t (u p) (e p) ^ 2 / 2 * e p)
  refine ⟨(5 / 2 : ℝ) • H + J, add_mem (Submodule.smul_mem _ _ dH) (Space.mem_div (convex dU)), fun w one => ?_⟩
  obtain ⟨a, ca, x⟩ := h w one
  obtain ⟨b, cb, y⟩ := h (-w) (by simpa)
  obtain ⟨c, cc, s⟩ := h (-(w * w)) fun x => by rw [Weight.neg_apply, Weight.mul_apply, abs_neg, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (one x)).trans (one x)
  refine ⟨_, (convex (A := fun p => (a p + b p) / 2 + U p) (x := fun p => (a p - b p) / 2 + u p) ⟨(IsConvex.add ca dU.1).congr fun _ => by dsimp; ring,
    (IsConvex.add cb dU.2).congr fun _ => by dsimp; ring⟩).add (IsConvex.div_const cc zero_le_two), fun ε pos => ?_⟩
  have third : ε / 5 > 0 := by positivity
  filter_upwards [x _ third, y _ third, s _ third] with l x y s p (m : 0 < e p) deep
  replace x := abs_le.1 (x p m deep); replace y := abs_le.1 (y p m deep); replace s := abs_le.1 (s p m deep)
  obtain ⟨r, pr, lr, eq⟩ : ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ u p = r * e p := ⟨_, div_nonneg (pu p) m.le, (div_le_one m).2 (le p), (div_mul_cancel₀ _ m.ne').symm⟩
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, weigh, Weight.neg_apply, Weight.mul_apply, J, eq] at x y s ⊢
  have i := abs_le.1 (near (x := (a p - b p) / 2 + r * e p) (a := w (g p) + r) (δ := ε / 5 * z p) m
    (abs_le.2 ⟨by linarith [(abs_le.1 (one (g p))).1], by linarith [(abs_le.1 (one (g p))).2]⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  have j := abs_le.1 (near (x := r * e p) (a := r) (δ := 0) m (abs_le.2 ⟨by linarith, by linarith⟩) (by simp))
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem product_div {v : P → ℝ} (du : u ∈ (whole P).Div) (dv : v ∈ (whole P).Div) (dW : W ∈ (whole P).Div) (lu : ∀ p, |u p| ≤ W p) (lv : ∀ p, |v p| ≤ W p) : u * (v / W) ∈ (whole P).Div :=
  have dom {u} (d : u ∈ (whole P).Div) := Copy.eventually_domLE (isWhole.div.1 d)
  have pos p := (abs_nonneg _).trans (lu p)
  let ⟨_, one, x, y, z⟩ := ((eventually_ge_atTop 1).and ((dom dW).and ((dom du).and (dom dv)))).exists
  isWhole.div.2 (Copy.isDivisor_of_domLE (Copy.domLE_mul_div pos one x y z (fun p => (lu p).trans (le_mul_of_one_le_left (pos p) one)) fun p => (lv p).trans (le_mul_of_one_le_left (pos p) one)))

namespace Pulls
variable (h : Pulls ρ)
include h

theorem exists_domLE_comp₂ : ∃ c, ∀ (u : P → ℝ) M, DominatedSizeLE u M → DominatedSizeLE (u ∘ ρ) (M * c) := by
  obtain ⟨c, -, le⟩ := h.size
  have size {u : P → ℝ} {M} (s : SizeLE u M) : SizeLE (u ∘ ρ) (M * c) := fun q => (s _).trans (by have := s.nonneg; grw [le, mul_assoc])
  exact ⟨c, fun u M ⟨a, H, b, d⟩ => ⟨size a, _, size b, h d.1, h d.2⟩⟩

theorem flatOn (f : (whole P).FlatOn S u) : (whole Q).FlatOn (ρ ⁻¹' S) (u ∘ ρ) :=
  let ⟨⟨_, a, x⟩, _, b, y⟩ := f; ⟨⟨_, h a, fun _ m => x m⟩, _, h b, fun _ m => y m⟩

omit h [Divisors P] [Divisors Q] in
theorem within {c} (w : Near.Within z W S c u) : Near.Within (z ∘ ρ) (W ∘ ρ) (ρ ⁻¹' S) c (u ∘ ρ) := Eventually.mono w fun _ h _ => h _

theorem nearConvex : NearConvex (whole P) z W S u → NearConvex (whole Q) (z ∘ ρ) (W ∘ ρ) (ρ ⁻¹' S) (u ∘ ρ)
  | ⟨_, c, k⟩ => ⟨_, h c, fun ε p => within (k ε p)⟩

theorem frame {G} {a : Fin k → _} (f : IsNearFrame (whole P) z W G ξ a) : IsNearFrame (whole Q) (z ∘ ρ) (W ∘ ρ) (G ∘ ρ) (ξ ∘ ρ) (a · ∘ ρ) :=
  ⟨h.div f.1, fun i => h.div (f.2 i), fun _ _ => f.3 _ _, fun _ => f.4 _, fun i => let ⟨v, c, a, x, y⟩ := f.5 i; ⟨v ∘ ρ, c, within a, h.nearConvex x, h.nearConvex y⟩⟩

theorem tube {D m} {a b : Fin k → _} (t : IsTube (whole P) z W D e m g ξ η a b) {E} (d : E ∈ (whole Q).Div) (p : 0 ≤ E) (le : E ≤ W ∘ ρ ⊔ 0) :
    IsTube (whole Q) (z ∘ ρ) (W ∘ ρ) E (e ∘ ρ) (m ∘ ρ) (g ∘ ρ) (ξ ∘ ρ) (η ∘ ρ) (a · ∘ ρ) (b · ∘ ρ) :=
  have w : NearWeighs (whole Q) (z ∘ ρ) (W ∘ ρ) (e ∘ ρ) (g ∘ ρ) (e ∘ ρ) := let ⟨_, d, k⟩ := t.weighs; ⟨_, h.div d, fun w l => h.nearConvex (k w l)⟩
  ⟨⟨d, h.div t.div.2⟩, p, le, ⟨h.div t.edge.1, fun _ => t.edge.2 _, t.edge.3.imp fun _ => .imp_right fun l _ => l _, h.frame t.edge.4, h.frame t.edge.5,
    t.edge.6.imp fun _ l _ => l _⟩, t.compact.imp fun _ => .imp_right fun l _ => l _, w,
    nearWeighs_part w (h.div t.div.2) (Space.inf_div d (h.div t.div.2)) (le_inf p fun _ => (le_min_iff.1 (t.edge.2 _)).1) inf_le_right⟩

theorem thom {Θ} : IsThom (whole P) k z ξ η Θ → IsThom (whole Q) k (z ∘ ρ) (ξ ∘ ρ) (η ∘ ρ) (rename (· ∘ ρ) Θ) := by
  rintro ⟨γ, mem, deg, rfl⟩
  refine ⟨rename (fun v => ⟨_, h.div v.2⟩) γ, Ideal.mem_comap.1 (Ideal.span_le.2 ?_ mem), deg.rename_isHomogeneous, ?_⟩
  · rintro _ ⟨v, ⟨c, l⟩, rfl⟩; exact Ideal.subset_span ⟨⟨_, h.div v.2⟩, ⟨c, fun _ => l _⟩, by simp⟩
  · simp [theta, geom, MvPolynomial.rename_rename, Function.comp_def]

end Pulls

variable {n j N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {ε δ : ℝ} {t l : Fin (frank n) → Fin n → ℤ} {D : P → ℝ} {E : Q → ℝ}

def many (ρ : Q → P) (q : Many n Q j) : Many n P j := (q.1, ρ q.2)

theorem Pulls.many (h : Pulls ρ) : Pulls (many (n := n) (j := j) ρ) := fun u c => by
  obtain ⟨⟨M, s⟩, C, -, le⟩ := And.intro c.exists_size h.size
  refine ⟨⟨M * C, fun q => (s.abs_le _).trans ?_⟩, fun g => h (c.2 g)⟩
  have := s.nonneg; have := q.1.one_le
  show M * (q.1.size ^ j * majorant (ρ q.2)) ≤ _
  grw [le]; apply le_of_eq; ring

def Pulls.tubes (h : Pulls ρ) (T : Tubes j N d pr W D ε δ t l) (dE : E ∈ (whole Q).Div) (p : 0 ≤ E) (le : E ≤ W ∘ ρ ⊔ 0) (all : D = W ⊔ 0) :
    Tubes j N d (pr ∘ ρ) (W ∘ ρ) E ε δ t l :=
  have m := h.many (n := n) (j := j)
  have div := isWhole.div.2 (Many.divisor (n := n) (j := j) (isWhole.div.1 dE))
  { e := T.e ∘ Exact.many ρ
    data := ⟨_, _, _, _, _, _, m.tube T.data.tube div (fun _ => p _) fun _ => le _, fun q => T.data.labelled (Exact.many ρ q), fun q => T.data.band (Exact.many ρ q),
      ⟨fun i => m.flatOn (T.data.finite.1 i), fun i => m.flatOn (T.data.finite.2 i)⟩, T.data.infinite.imp fun _ k q => k (Exact.many ρ q)⟩
    finds := let ⟨C, F, ⟨⟨_, d⟩, a, b, x, y⟩, e⟩ := T.finds
      ⟨C, F ∘ Exact.many ρ, ⟨⟨_, m d.1, m d.2⟩, @fun q => @a (Exact.many ρ q), @fun q => @b (Exact.many ρ q), @fun q => @x (Exact.many ρ q), @fun q => @y (Exact.many ρ q)⟩,
        congrArg (· ∘ Exact.many ρ) e⟩
    weighs := by
      subst all
      obtain ⟨⟨M, k⟩, c, size⟩ := And.intro T.weighs m.exists_domLE_comp₂
      have dom {u} (d : u ∈ (whole (Many n Q j)).Div) := eventually_domLE (isWhole.div.1 (Space.inf_div d (m.div T.data.tube.div.2)))
      obtain ⟨B, one, big, x, y⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (M * c)).and ((dom (m.div T.data.tube.div.1)).and (dom div)))).exists
      have pos (q : Many n Q j) : 0 ≤ min (E q.2) (T.e (Exact.many ρ q)) := le_min (p _) (le_min_iff.1 (T.data.tube.edge.2 _)).1
      have low (q : Many n Q j) := min_le_min_right (T.e (Exact.many ρ q)) (le q.2)
      have more q := le_mul_of_one_le_left ((pos q).trans (low q)) one
      refine ⟨48 * B ^ 3, fun w gentle => ?_⟩
      convert domLE_mul_div (fun q => (pos q).trans (low q)) one x y ((size _ _ (k w gentle)).mono big) (fun q => (abs_of_nonneg (pos q)).trans_le ((low q).trans (more q)))
        fun q => (abs_mul ..).trans_le (((mul_le_of_le_one_left (abs_nonneg _) (gentle.abs_le _)).trans_eq (abs_of_nonneg ((pos q).trans (low q)))).trans (more q)) using 1
      ext q
      have key {a b w : ℝ} (p : 0 ≤ a) (l : a ≤ b) : w * a = a * (w * b / b) := by obtain rfl | z := eq_or_ne b 0 <;> [simp [l.antisymm p]; field_simp]
      exact key (pos q) (low q) }

open Infinity.True.Tubes in
theorem polyOf_pull (h : Pulls ρ) (u : _ → (whole (Many n P j)).Div) : polyOf (fun s => ⟨_, h.many.div (u s).2⟩) = rename (· ∘ many ρ) (polyOf u) := by
  refine Infinity.Thom.Graded.thomPoly (G := fun _ a b => a = rename (· ∘ many (n := n) (j := j) ρ) b) (by constructor <;> simp +contextual) fun a => ?_
  unfold Infinity.Thom.slots; split <;> simp

open Infinity.True.Tubes in
theorem Pulls.isTrue (h : Pulls ρ) {T : Tubes j N d pr W D ε δ t l} {K u} (k : IsTrue K T u) (dE : E ∈ (whole Q).Div) (p le all) :
    IsTrue K (h.tubes T dE p le all) fun s => ⟨_, h.many.div (u s).2⟩ :=
  ⟨k.1.imp fun _ x q => x (Exact.many ρ q), fun s a p b x y => k.2 s a (ρ p) b x (by cases y; constructor <;> assumption), k.3.imp fun _ x q => x (Exact.many ρ q),
    by rw [polyOf_pull h u]; have := (h.many (n := n) (j := j)).thom k.4; exact this⟩

end FormsAsCovers.Summit.Exact
