import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.PointsToVarieties
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.WallAtDepth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space
open FormsAsCovers.Infinity.True (wider Sound)
open FormsAsCovers.Infinity.True.Wall (IsFlat IsHalf IsWallAt)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
open Real (exp exp_pos)
variable {P Y : Type} [Divisors P] [Divisors Y] {κ : TheoryConstantsCost} {m d : ℕ} {a b a' b' B : ℝ} {ζ : Class P} {z V Q : P → ℝ} {H H' Z Z' : P × ℝ → ℝ} {Ω Ω' : Set (P × ℝ)}

theorem IsSlim.of_le {θ} (h : IsSlim Q Ω θ H Z κ d a b) (sub : Ω' ⊆ Ω) (x : a ≤ a') (y : b ≤ b') : IsSlim Q Ω' θ H Z κ d a' b' := fun Y _ σ s C concavity on =>
  (h Y σ s C concavity fun y p => (on y p).imp_right (@sub _)).mono fun _ h fit R one u N big v ε p => (h fit R one u N big v ε p).mono fun _ h _ _ _ t n =>
    (h t n).of_le (by have := n.nonneg; gcongr)

section
variable (x : IsConvex (H' - H)) (y : IsConvex (Z' - Z))
include x y

theorem Pulls.above {σ : Y → P × ℝ} (s : Pulls σ) : ∀ᶠ T in (whole Y).rich,
    (∀ {R : ℝ}, R • T.H - H' ∘ σ ∈ T.Nef → R • T.H - H ∘ σ ∈ T.Nef) ∧ ∀ {N : ℝ}, 1 ≤ N → T.H - N • Z' ∘ σ ∈ T.Nef → T.H - N • Z ∘ σ ∈ T.Nef := by
  filter_upwards [eventually_nef (Y := whole Y) (s x), eventually_nef (Y := whole Y) (s y)] with T x y
  exact ⟨fun a => by convert add_mem a x using 1; ext; simp, fun big b => by convert add_mem b (T.Nef.smul_mem (zero_le_one.trans big) y) using 1; ext; dsimp; ring⟩

theorem IsSlim.mono {θ} (h : IsSlim Q Ω θ H Z κ d a b) : IsSlim Q Ω θ H' Z' κ d a b := fun Y _ σ s C concavity on =>
  ((h Y σ s C concavity on).and (s.above x y)).mono fun _ h fit R one u N big v => h.1 fit R one (h.2.1 u) N big (h.2.2 big v)

theorem Class.IsDeep.mono {t} (h : ζ.IsDeep z V t H Z κ m) : ζ.IsDeep z V t H' Z' κ m :=
  ⟨h.1.imp fun _ h l deep R one => let ⟨θ, p, A, N, h⟩ := h l deep R one
    ⟨θ, p, A, max N 1, fun Y _ σ s => ((h Y σ s).and (s.above x y)).mono fun _ h fit u N big v => h.1 fit (h.2.1 u) N (max_le_iff.1 big).1 (h.2.2 (max_le_iff.1 big).2 v)⟩,
    h.2.imp fun _ h Q low l => (h Q low l).mono x y, fun ε p => (h.3 ε p).mono fun _ => .imp fun _ h Q low => (h Q low).mono x y⟩

theorem IsSteady.mono {n} [Grand.HasField n] {pr : P → Graph.Pair n} {θ} (h : IsSteady pr Q Ω θ (H + Z) κ d) : IsSteady pr Q Ω θ (H' + Z') κ d := fun ε p =>
  have more : IsConvex (H' + Z' - (H + Z)) := (x.add y).congr fun _ => by dsimp; ring
  (h ε p).mono fun _ h g Y _ ρ σ r s e C concavity on => ((h g Y ρ σ r s e C concavity on).and ((r.above more y).and (s.above more y))).mono
    fun _ h fit R one a b => h.1 fit R one (h.2.1.1 a) (h.2.2.1 b)

theorem Class.HasGraphs.mono {n} [Grand.HasField n] {pr : P → Graph.Pair n} {g} : ζ.HasGraphs pr z V g H Z κ m → ζ.HasGraphs pr z V g H' Z' κ m :=
  .imp fun _ => .imp_right fun h β i => (h β i).imp fun _ h Q low w p l s => (h Q low w p l s).imp (·.mono x y) (.imp (·.mono x y)
    (.imp (·.mono ((x.add y).congr fun _ => by dsimp; ring) (IsConvex.zero.congr (by simp))) (.imp (·.mono x y)
      fun h ε p => (h ε p).mono fun _ => (·.mono ((x.add y).congr fun _ => by dsimp; ring) (IsConvex.zero.congr (by simp))))))

end

theorem Class.rename_of (D : P × ℝ → ℝ) (j) : rename (· ∘ Inert.of) ((ζ.pull down).poly (D ∘ Inert.out) j) = (ζ.pull Prod.fst).poly D j := by rw [← pull_poly, pull_pull]; rfl

def crest (V : P → ℝ) (x : Up P) : ℝ := min (coord x) (min (V (down x)) (2 * V (down x)))

variable {W : P → ℝ}

theorem isHalf_crest (cV : IsConvex (-V)) (le : ∀ p, 2 * V p ≤ W p) : IsHalf (W ∘ down) (point (V ∘ down) coord) (crest V) :=
  ⟨funext fun x => by dsimp [point, crest]; grind, ((IsConvex.of_unit (neg_mem unit_coord)).max ((pulls_down cV).max ((pulls_down cV).const_mul zero_le_two))).congr fun _ => by
    dsimp [crest]; grind, fun x => by have := le (down x); dsimp [crest]; grind, fun x => by have := le (down x); dsimp [crest]; grind⟩

theorem isFlat_crest (cV : IsConvex (-V)) (cz : IsConvex z) (pz : 0 ≤ z) {G} (cG : IsConvex (-G)) : IsFlat (whole _) (z ∘ down) (crest V)
    fun x => min (min (min (coord x - z (down x)) (V (down x) - z (down x) - coord x)) (min (V (down x)) (2 * V (down x)))) (G x) := by
  have up := IsConvex.of_unit (unit_coord (P := P)); have dn := IsConvex.of_unit (neg_mem (unit_coord (P := P))); have v := pulls_down cV
  refine ⟨(((((pulls_down cz).add dn).max ((v.add (pulls_down cz)).add up)).max (v.max (v.const_mul zero_le_two))).max cG).congr fun x => ?_, fun x => ?_, ⟨_, up, fun x => ?_⟩,
    _, dn, fun x => ?_⟩ <;> have : 0 ≤ z (down x) := pz _ <;> dsimp [crest] <;> clear * - this
  · simp only [← max_neg_neg]; ring_nf
  all_goals grind

structure Frames (κ : TheoryConstantsCost) (F : Setup (whole (Up P))) (Z τ : Up P → ℝ) (z V W : P → ℝ) (Z' : Up P → ℝ) : Prop where
  dim : F.C = κ.C
  fibre : F.z = z ∘ down
  div : τ ∈ (whole _).Div
  top : W ∘ down ≤ τ
  concave : IsConvex (-V)
  le (p) : 2 * V p ≤ W p
  dom : ∀ v ∈ ({Z, F.z, W ∘ down ⊔ 0, point (V ∘ down) coord} : Set _), (whole _).Dominates Z' v

namespace Frames
variable {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' u : Up P → ℝ} {π : Patches (Up P)} {q N : ℕ}

theorem nonneg (h : Frames κ F u τ z V W Z') (p) : 0 ≤ z p := (h.fibre ▸ F.nonneg) (origin p)

theorem deep (h : Frames κ F u τ z V W Z') {l : ℕ} {x} (lt : l * z (down x) < V (down x)) : l * F.z x < W (down x) := by
  rw [h.fibre, Function.comp]; linarith [h.le (down x), mul_nonneg l.cast_nonneg (h.nonneg (down x))]

theorem isSlim (h : Frames κ F Z τ z V W Z') {Ω' θ} (f : HasDecayingNorms (wider F) Z τ (W ∘ down) a b Ω' θ) (deg : ∀ j, (θ j).IsHomogeneous d) (low : IsLow z V Q)
    (sub : ∀ x : Up P, x.out ∈ Ω → x ∈ Ω') (pa : 0 ≤ a := by positivity) (pb : 0 ≤ b := by positivity) :
    IsSlim Q Ω (fun j => rename (· ∘ Inert.of) (θ j)) (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ d (κ.K * (2 * a)) (κ.K * b) :=
  IsSlim.mono (IsConvex.zero.congr fun _ => (sub_self _).symm) (Z := Z.1 ∘ Inert.of) (Pulls.of (h.dom _ (.inl rfl)).2) <|
  HasDecayingNorms.isSlim ⟨f.1, fun N ε p => (f.2 N ε p).mono fun _ f U k a b c => f U k a b (c.mono sub)⟩ deg pa pb h.dim h.div h.top low.1 fun x p =>
    ⟨h.fibre ▸ (low.2 _ p).1, (mul_pos two_pos (low.2 _ p).2).trans_le (h.le _)⟩

theorem isWalled (h : Frames κ F u τ z V W Z') (v : ζ.IsValid m) {G : P × ℝ → ℝ} (sub : ∀ l x, 0 < wall z V l x → wall z V l x ≤ G x)
    (k : ∀ l : ℕ, 1 ≤ l → IsWallAt F τ (W ∘ down) (point (V ∘ down) coord) κ.K κ.K κ.layers ((ζ.pull down).poly (point (V ∘ down) coord)) u (G ∘ Inert.out) (B * exp (-l / 4)) l) :
    ζ.IsSmallOnWall z V (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ m B := fun l deep R one => by
  have pR := inv_pos.2 (one_pos.trans_le one)
  obtain ⟨θ, k, pθ, small⟩ := (Eventually.and (k l deep) (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨A, k, big⟩ := (k.and (eventually_ge_atTop 1)).exists
  refine ⟨R⁻¹ * θ, ⟨by positivity, inv_mul_le_one_of_le₀ (small.trans one) (by positivity)⟩, R ^ (m + 1) * A, A, fun Y _ σ s => ?_⟩
  filter_upwards [s.long F h.dim h.div h.dom k, v.push s (point_div (Pulls.fst.div (div_of_concave h.concave)) True.unit_snd) le_sup_right] with T k eq fit a N large b
  obtain ⟨k, long⟩ := k fit R one a N (big.trans large) b
  have pN := one_pos.trans_le (big.trans large)
  refine (k _ (by gcongr) long (Push.layered fit.layered)).mono fun j k χ t M on => ?_
  have := (congrArg (|· M|) (eq j pR t)).ge.trans (k χ (Push.isTest.2 t) M (by
    rw [Push.liesOn_comp, h.fibre]
    refine on.mono fun y p => le_min (sub l (σ y) p) ((min_le_right ..).trans (sub_le_sub_right ?_ _))
    show V (σ y).1 ≤ W (σ y).1
    linarith [h.le (σ y).1, (lt_min_iff.1 p).2, mul_nonneg l.cast_nonneg (h.nonneg (σ y).1)]))
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, inv_pow, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at this
  grw [this]; dsimp only
  rw [map_smul, show (Push.inert T σ pR).map (point (V ∘ down) coord) = R⁻¹ • point (V ∘ Prod.fst) Prod.snd ∘ σ from rfl, smul_smul, mul_comm θ]
  generalize T.mass (T.cone _ M) = c, exp _ = e; apply le_of_eq; field_simp

variable (h : Frames κ F Z τ z V W Z') {Det : Up P → ℂ → ℝ → Prop} {full : Prop} (leaf : Leaf (wider F) Z τ V' (W ∘ down) π N m (origin ∘ down) Det full)
  (s : Sound q (wider F) Z τ V' (W ∘ down) (point (V ∘ down) coord) π κ.K) (wide : (2 : ℝ) • V ∘ down + F.z ≤ V') (v : ζ.IsValid (m + 1))
  (steps : True.Steps (wider F) Z (W ∘ down) (point (V ∘ down) coord) π ((ζ.pull down).poly (point (V ∘ down) coord)))
  (computes : True.Computes m leaf.A τ V' (W ∘ down) (point (V ∘ down) coord) leaf.ω ((ζ.pull down).poly (point (V ∘ down) coord)))
  (mem : ∀ j, (ζ.pull down).poly (point (V ∘ down) coord) j ∈ (wider F).polys)

include h s in
theorem isFlat {G} (cG : IsConvex (-G)) : IsFlat (whole _) F.z (crest V)
    fun x => min (min (min (coord x - z (down x)) (V (down x) - z (down x) - coord x)) (min (V (down x)) (2 * V (down x)))) (G x) :=
  h.fibre ▸ isFlat_crest h.concave (pulls_origin (u := z ∘ down) (h.fibre ▸ s.band.convex)) h.nonneg cG

include h s wide v steps computes mem

theorem isDeep {c : ℝ} {t : ℕ → Term P} {Good : Norm.Term (wider F) (m + 1) → Prop} (pc : 0 < c) (more : Frames κ F u τ z V W Z') (same : ∀ i, patch π i = (t i).pull down)
    (valid : ∀ i, (patch π i).IsValid (m + 1))
    (built : True.IsBuilt Good Z (W ∘ down) (point (V ∘ down) coord) π ((ζ.pull down).poly (point (V ∘ down) coord)))
    (walls : ∀ {G}, IsFlat (whole _) 0 (crest V) G → (∀ p, 0 < G p → F.z p ≤ V' p) → ∀ {ε : ℝ} {l : ℕ}, 0 < ε →
      DecaysFlat (wider F) Z τ V' (W ∘ down) (point (V ∘ down) coord) (ε * c / (8 * κ.K)) ((ζ.pull down).poly (point (V ∘ down) coord)) l → 1 ≤ l →
      IsWallAt F τ (W ∘ down) (point (V ∘ down) coord) κ.K κ.K κ.layers ((ζ.pull down).poly (point (V ∘ down) coord)) u G ((3 * κ.K + 1) * ε) l) :
    ζ.IsDeep z V t (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ (m + 1) := by
  have := leaf.finite; have := κ.one_le
  have e := (isHalf_crest h.concave h.le).1; have flat := h.isFlat s (G := V ∘ down) (pulls_down h.concave)
  have deg := (v.pull pulls_down).homogeneous (point (V ∘ down) coord)
  have sound := e ▸ s
  obtain ⟨B, pB, fades⟩ := hasDecayingNorms_flat leaf.charted leaf.shape sound leaf.pointwise (by rwa [← e]) (by rwa [← e]) mem
  have below (x : Up P) (p : 0 < V (down x)) := (le_add_of_nonneg_left (mul_pos two_pos p).le).trans (wide x)
  have less (l : ℕ) p : V p - l * z p ≤ V p := sub_le_self _ (mul_nonneg l.cast_nonneg (h.nonneg _))
  let G (x : P × ℝ) := min (min x.2 (V x.1 - x.2)) (min (V x.1) (2 * V x.1))
  have whole : IsFlat (whole _) 0 (crest V) (G ∘ Inert.out) := by
    have up := IsConvex.of_unit (unit_coord (P := P)); have dn := IsConvex.of_unit (neg_mem (unit_coord (P := P))); have v := pulls_down h.concave
    refine ⟨((dn.max (v.add up)).max (v.max (v.const_mul zero_le_two))).congr fun x => ?_, fun x => ?_, ⟨_, up, fun x => ?_⟩, _, dn, fun x => ?_⟩ <;>
      dsimp [crest, G, coord, down] <;> generalize V x.out.1 = a, x.out.2 = b <;> clear * - a b <;> grind
  refine ⟨⟨(3 * κ.K + 1) * (8 * κ.K * B / c), more.isWalled (G := G) v (fun l x p => ?_) fun l first => ?_⟩, ⟨κ.K * (2 * B), fun Q low l => ?_⟩, fun ε pε => ?_⟩
  · have le : wall z V l x ≤ V x.1 := (min_le_right ..).trans (less ..)
    exact le_min (min_le_left ..) (le_min le (by linarith))
  · rw [mul_assoc]
    exact walls whole (fun x p => below x (lt_min_iff.1 (lt_min_iff.1 p).2).1) (by positivity) (by convert fades l using 1; generalize exp _ = e; field_simp) first
  · have one (x : Up P) (p : 0 < inside z V l x.out) : ((0 < coord x - z (down x) ∧ 0 < V (down x) - z (down x) - coord x) ∧ 0 < V (down x)) ∧ l * z (down x) < V (down x) :=
      ⟨⟨lt_min_iff.1 (lt_min_iff.1 p).1, (lt_min_iff.1 p).2.trans_le (less ..)⟩, sub_pos.1 (lt_min_iff.1 p).2⟩
    have f : HasDecayingNorms (wider F) Z τ (W ∘ down) (B * exp (-l / 4)) 0 {x | 0 < inside z V l x.out} _ := ⟨mem, fun N ε p => (fades l N ε p).mono fun j k U i fin level on =>
      k U i fin level (on.mono fun x p => ⟨below x (one x p).1.2, h.deep (one x p).2⟩) (True.Wall.cls_flat (F := wider F) sound flat (on.mono fun x p => by
        obtain ⟨a, b⟩ := (one x p).1; simp only [lt_min_iff]; exact ⟨⟨a, b, by positivity⟩, b⟩))⟩
    convert h.isSlim (Ω := {x | 0 < inside z V l x}) f deg low fun _ => id using 1
    exacts [funext fun j => (Class.rename_of _ j).symm, by ring, by ring]
  refine (hasDecayingNorms_tail s built (show 0 < ε / κ.K by positivity)).mono fun I => .imp fun l f Q low => ?_
  convert h.isSlim (Ω := {x | l * z x.1 < V x.1}) f (fun j => (deg j).sub (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_)) low fun x => h.deep using 1
  · ext1 j
    simp only [map_sub, Patches.upto, map_sum, ← patch_poly, same, ← Term.pull_poly, Term.pull_pull, ← Class.pull_poly, Class.pull_pull]; rfl
  · ring
  · field_simp
  exact patch_poly (π := π) i ▸ add_comm 1 (m + 1) ▸ (MvPolynomial.isHomogeneous_X ..).mul (valid i).5

open True.Single in
omit wide v steps in
theorem isSteady {Good : Norm.Term (wider F) (m + 1) → Prop} (built : True.IsBuilt Good Z (W ∘ down) (point (V ∘ down) coord) π ((ζ.pull down).poly (point (V ∘ down) coord)))
    {n} [Grand.HasField n] {pr : P → Graph.Pair n} (steady : (Steady.Moves leaf.L N fun x => (pr (down x)).chain) ∧ Steady.Rounds leaf.L π F.H ∧ F.z = leaf.L.z)
    (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q) (all : full) {g R} (eg : F.z * g.1 = point (V ∘ down) coord ⊓ (4 : ℝ) • F.z)
    (base : True.OnBase (F := wider F) Z g R) {b : ℂ} (ne : b ≠ 0) {Δ : leaf.I → ℂ → _} {G}
    (parts : ∀ k {S}, Thom.Inside (leaf.A k) leaf.y₀ S → ∀ c ≠ 0, IsPart (leaf.A k) S (leaf.ω k) (Δ k c) c) (correct : Steady.IsCorrection V' leaf.A b Δ G) [fin : Fintype leaf.I]
    (deg : ∀ j, ((ζ.pull down).poly (point (V ∘ down) coord) j + ∑ k, Norm.poly g (G j k)).IsHomogeneous (m + 1 + 1)) (low : IsLow z V Q)
    (sub : ∀ x ∈ Ω, Inert.of x ∈ along leaf.A b (‖b‖ / 8) ∧ F.z (.of x) < V' (.of x)) :
    IsSteady pr Q (Ω ∩ {x | x.2 < 3 * z x.1}) (fun j => rename (· ∘ Inert.of) ((ζ.pull down).poly (point (V ∘ down) coord) j + ∑ k, Norm.poly g (G j k)))
      (F.H ∘ Inert.of + Z' ∘ Inert.of) κ (m + 1 + 1) := by
  obtain rfl := Subsingleton.elim leaf.finite fin
  have dz := F.dom.div; have dυ := Space.mem_div (Y := whole _) (IsConvex.of_unit (unit_coord (P := P)))
  refine leaf.isSteady h.dim steady.1 steady.2.1 steady.2.2 all s built computes mem base.toSized ne
    (fun k c root => parts k ((leaf.charted.slender k).inside (leaf.charted.fit k) leaf.pos) c (by rintro rfl; simpa [ne] using (mem_roots.1 root).symm)) correct deg
    (h.dom _ (.inl rfl)).2 (fun x y a b => ?_) low.1 (fun x p => (low.2 _ p).1.trans (congrFun h.fibre x).ge) (E := (4 : ℝ) • F.z - coord) (by divisor)
    (fun x p => (congrFun eg x).trans (min_eq_left (max_le (min_le_of_left_le (sub_pos.1 p).le) (mul_nonneg zero_le_four (F.nonneg x))))) fun x on => ⟨sub x on.1, ?_⟩
  · rw [eg, h.fibre]; simp [point, same _ _ a, b]
  rw [h.fibre]; change z x.1 ≤ 4 * z x.1 - x.2; linarith [on.2.out]

open True.Single in
omit steps in
set_option maxHeartbeats 800000 in
theorem hasGraphs {Good : Norm.Term (wider F) (m + 1) → Prop} (built : True.IsBuilt Good Z (W ∘ down) (point (V ∘ down) coord) π ((ζ.pull down).poly (point (V ∘ down) coord)))
    {n} [Grand.HasField n] {pr : P → Graph.Pair n} (steady : (Steady.Moves leaf.L N fun x => (pr (down x)).chain) ∧ Steady.Rounds leaf.L π F.H ∧ F.z = leaf.L.z)
    (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q)
    (all : full) {g R} (eg : F.z * g.1 = point (V ∘ down) coord ⊓ (4 : ℝ) • F.z) (base : True.OnBase (F := wider F) Z g R) {graph : P → ℂ} {y : ℝ} (py : 0 < y) (δ : Circle)
    (phase : ∀ {x d t}, Det x d t → 0 < F.z x ∧ (t ≤ y → sect (d, t) = δ * graph (down x))) : ζ.HasGraphs pr z V graph (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ (m + 1) := by
  have := leaf.finite; have := κ.one_le
  have e := (isHalf_crest h.concave h.le).1
  choose Δ expands parts using leaf.shifts all
  obtain ⟨_, green⟩ := (eventually_all.2 fun k => True.eventually_green Copy.isWhole leaf.charted.one s.div.2 s.toRapid (leaf.charted.slender k) (leaf.charted.fit k)
    (leaf.charted.narrow k) (leaf.shape k).choose_spec (fun _ => True.Tubes.hasForm_imaginary (A := leaf.A k)) (leaf.tubed.covers.choose_spec k) 0).exists
  obtain ⟨B, pB, shift⟩ := exists_shift leaf.charted leaf.shape leaf.pos expands @parts base (e ▸ s) leaf.pointwise (Good := Good) (by rwa [← e])
    (fun ε p k x l U level on i conv => let ⟨_, _, G⟩ := green k (l + 1) ε p; let ⟨⟨_, present, near⟩, G⟩ := G l l.lt_succ_self U level on x i conv
      ⟨_, _, True.hasForm_frozen conv i level.pos present, near.1, G.bound⟩) (by rwa [← e]) mem
  obtain ⟨C, pC, root⟩ := exists_inverse
  have := True.large_scale_norm_const_pos (F := wider (True.long 0 F Z)) (Z := ⟨coord ⊔ 0, (IsConvex.of_unit unit_coord).max .zero⟩)
  obtain ⟨A, l₅, l₁, l₂, l₃, l₄⟩ := ((eventually_ge_atTop (κ.K * (2 * (True.largeScaleNormConstant (wider (True.long 0 F Z)) ⟨coord ⊔ 0, (IsConvex.of_unit unit_coord).max .zero⟩ * B)))).and <|
    (eventually_ge_atTop 8).and ((eventually_ge_atTop (16 * C)).and ((eventually_ge_atTop y⁻¹).and (eventually_ge_atTop (κ.K * 2 * B * (C + 1)))))).exists
  refine ⟨A, by positivity, fun β i => ?_⟩
  obtain ⟨b, big, root⟩ := root (δ * β) (by simpa using i)
  obtain ⟨G, correct, small, cauchy, closed⟩ := shift b (norm_pos_iff.1 (by positivity))
  refine ⟨fun j => rename (· ∘ Inert.of) (∑ k, Norm.poly g (G j k)), fun Q low w pw l le => ?_⟩
  have pe := exp_pos (-l / 4)
  have tiny {c} (k : c ≤ A) : c * (w + exp (-l / 4)) ≤ 1 := by grw [k, le]
  have deg j : (∑ k, Norm.poly g (G j k)).IsHomogeneous (m + 1 + 1) := .sum _ _ _ fun k _ => list_sum_mem (S := MvPolynomial.homogeneousSubmodule _ ℝ _) <|
    List.forall_mem_map.2 fun a _ => add_comm 1 (m + 1) ▸ (MvPolynomial.isHomogeneous_X ..).mul
      (by simpa using MvPolynomial.IsHomogeneous.prod .univ _ _ fun i _ => MvPolynomial.isHomogeneous_X ℝ (a.u i).1)
  have narrow : C * (w + exp (-l / 4)) ≤ min ‖b‖ 1 / 8 := by grw [← big]; norm_num; linarith [tiny l₂]
  have near (p : Up P) (on : ‖graph (down p) - β‖ ≤ w ∧ l * z (down p) < V (down p)) : p ∈ along leaf.A b (C * (w + exp (-l / 4))) ∧ F.z p < V' p := by
    have pV := (mul_nonneg l.cast_nonneg (h.nonneg _)).trans_lt on.2
    refine ⟨fun k x i at' => ?_, (lt_add_of_pos_left _ (mul_pos two_pos pV)).trans_le (wide p)⟩
    obtain ⟨-, -, ne, lt⟩ : x ∈ Polar.domain _ _ := (leaf.atlas k).domain ▸ i
    have deep := (lt_div_iff₀ (phase (leaf.label at' i)).1).2 (h.deep on.2)
    have t : ‖yAt x‖ ≤ exp (-l / 4) := ((leaf.charted.slender k).wide.choose_spec p x at' ne lt ((mul_pos two_pos pV).trans_le (h.le _))).2.1.trans <|
      (mul_le_of_le_one_left (exp_pos _).le (by linarith [leaf.charted.one])).trans (Real.exp_le_exp.2 (by dsimp at deep ⊢; linarith [l.cast_nonneg (α := ℝ)]))
    have dist : ‖sect (detAt x, ‖yAt x‖) - δ * β‖ ≤ w := by
      rw [(phase (leaf.label at' i)).2 (by linarith [(inv_mul_le_one₀ py).1 (tiny l₃)]), ← mul_sub]; simpa using on.1
    exact (root _ ne ‖yAt x‖ ⟨norm_nonneg _, by linarith [tiny l₁]⟩ (by linarith [tiny l₁])).imp fun c => .imp mem_roots.2 (·.trans (by gcongr))
  refine ⟨(h.isSlim (small _ (by positivity) narrow l) deg low fun x on => ⟨(near x on).1, (near x on).2, h.deep on.2⟩).of_le le_rfl
    (by grw [← l₄]; rw [← sub_nonneg]; generalize exp _ = e; ring_nf; positivity) (by simp), ?_⟩
  have four : 4 ≤ (l : ℝ) := by
    have := Real.add_one_le_exp (-l / 8)
    have : exp (-l / 4) = exp (-l / 8) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    nlinarith [tiny l₁, sq_nonneg (exp (-l / 8) - 2⁻¹)]
  have dz := F.dom.div; have dV := pulls_down.div (div_of_concave h.concave); have up := IsConvex.of_unit (unit_coord (P := P))
  have dυ := Space.mem_div (Y := whole _) up; have cU : IsConvex (coord (P := P) ⊔ 0) := up.max .zero
  let Ω := {x : Up P | (‖graph (down x) - β‖ ≤ w ∧ l * z (down x) < V (down x)) ∧ coord x < 3 * z (down x)}
  have here {U : Ultrafilter (Up P)} (on : ∀ᶠ x in U, x ∈ Ω) : ∀ᶠ x in F.near F.z U, point (V ∘ down) coord x = max (coord x) 0 ∧ F.z x * g.1 x = point (V ∘ down) coord x := by
    refine (True.near_of (F := F) (E := ((4 : ℝ) • F.z) ⊓ (V ∘ down) - coord) (by divisor) (on.mono fun x on => le_sub_iff_add_le.2 ?_)).mono fun x p => ?_
    · have := (mul_le_mul_of_nonneg_right four (h.nonneg _)).trans_lt on.1.2
      rw [h.fibre]; exact le_min (by dsimp; linarith [on.2]) (by dsimp; linarith [on.2])
    have : 0 ≤ F.z x := F.nonneg x
    rw [show F.z x * g.1 x = _ from congrFun eg x]; dsimp [point] at p ⊢; generalize F.z x = a, coord x = b, V (down x) = c at p this; clear * - p this; grind only [= min_def, = max_def]
  replace closed N ε p := (closed N ε p).mono fun _ k U i fin level (on : ∀ᶠ x in U.1, x ∈ Ω) => k U i fin level
    (on.mono fun x on => ⟨fun k y i a => ((near x on.1).1 k y i a).imp fun _ => .imp_right (·.trans narrow), (near x on.1).2⟩) ((here on).mono fun x k => k.2.trans (congrFun e x))
  rw [← e] at closed
  have polys := mem
  replace mem j := add_mem (mem j) (sum_mem (t := .univ) fun k _ => Norm.poly_mem g (G j k))
  replace deg j := ((v.pull pulls_down).homogeneous (point (V ∘ down) coord) j).add (deg j)
  rw [show ζ.line V + _ = fun j => rename (· ∘ Inert.of) ((ζ.pull down).poly (point (V ∘ down) coord) j + ∑ k, Norm.poly g (G j k)) from
    funext fun j => (congrArg (· + _) (Class.rename_of _ j).symm).trans (map_add ..).symm]
  have ne : b ≠ 0 := norm_pos_iff.1 (by positivity)
  have last := h.isSteady leaf s computes polys built steady same all eg base ne @parts correct deg low (Ω := {x | ‖graph x.1 - β‖ ≤ w ∧ l * z x.1 < V x.1}) fun x on =>
    ⟨fun k y i a => ((near (.of x) on).1 k y i a).imp fun _ => .imp_right (·.trans (by grw [narrow, min_le_left])), (near (.of x) on).2⟩
  refine ⟨?_, ?_, last, fun ε pε => ?_⟩
  pick_goal 3
  · obtain ⟨J, cauchy⟩ := cauchy (ε / κ.K) (by positivity)
    filter_upwards [eventually_ge_atTop J] with i li
    simp only [← map_sub]
    refine ((HasDecayingNorms.isSlim (F := True.long 0 F Z) (Z := 0) (a := 0) (b := ε / κ.K) (Ω := {x | ‖graph x.1 - β‖ ≤ w ∧ l * z x.1 < V x.1} ∩ {x | x.2 < 3 * z x.1})
      ⟨fun j => True.polys_long (F := wider F) (sub_mem (mem j) (mem i)), fun N δ p => (eventually_ge_atTop J).mono fun j lj U k fin level on => ?_⟩ (fun j => (deg j).sub (deg i))
      le_rfl (by positivity) h.dim h.div h.top low.1 fun x p => ⟨(low.2 _ p).1.trans (congrFun h.fibre x).ge, (mul_pos two_pos (low.2 _ p).2).trans_le (h.le _)⟩).mono
      ((Pulls.of (h.dom _ (.inl rfl)).2).congr fun _ => by simp) (IsConvex.zero.congr fun _ => (sub_self _).symm)).of_le le_rfl (by simp) (mul_div_cancel₀ _ (by positivity)).le
    exact ((True.norm_long (True.polys_long (F := wider F) (sub_mem (mem j) (mem i)))).trans (cauchy i li j lj U k fin level
      (on.mono fun x on => ⟨fun k y i a => ((near x on.1).1 k y i a).imp fun _ => .imp_right (·.trans (by grw [narrow, min_le_left])), (near x on.1).2⟩)
      ((here on).mono fun x k => k.2.trans (congrFun e x)))).trans (by simp [p.le])
  · refine (h.isSlim (a := 0) (b := 0) (Ω' := {x ∈ Ω | z (down x) < coord x}) ⟨mem, fun N ε p => (closed N ε p).mono fun j k U i fin level on => ?_⟩ deg low
      (Ω := {x | ‖graph x.1 - β‖ ≤ w ∧ l * z x.1 < V x.1} ∩ {x | z x.1 < x.2 ∧ x.2 < 3 * z x.1}) fun x on => ⟨⟨on.1, on.2.2⟩, on.2.1⟩).of_le le_rfl (by simp) (by simp)
    obtain ⟨Q, -, -, le⟩ := k U i fin level (on.mono fun _ => And.left)
    have flat := ((here (on.mono fun _ => And.left)).and (True.near_of (F := F) dυ (on.mono fun _ k => h.fibre ▸ k.2.le))).mono fun _ k => k.1.1.trans (max_eq_left k.2.le)
    rw [map_sub, map_mul, True.cls_long (l := (wider F).near (wider F).z U) (Setup.X_mem s.tame) (zero_mem _) ((Setup.Flat.cls (F := wider F) ⟨(True.semi_of_convex up).congr flat,
      (True.semi_of_convex (IsConvex.of_unit (neg_mem unit_coord))).congr (flat.mono fun _ => congrArg (-·))⟩ s.tame).trans (map_zero _).symm), map_zero, zero_mul, sub_zero] at le
    exact le.trans (by simp)
  refine ((HasDecayingNorms.isSlim (F := True.long 0 F Z) (Z := ⟨_, cU⟩) (a := True.largeScaleNormConstant (wider (True.long 0 F Z)) ⟨_, cU⟩ * B) (b := 0)
    (Ω := {x | ‖graph x.1 - β‖ ≤ w ∧ l * z x.1 < V x.1} ∩ {x | x.2 < 3 * z x.1}) ⟨fun j => True.polys_long (F := wider F) (mem j),
      fun N ε p => (closed 0 ε p).mono fun j k U i fin level on => ?_⟩ deg (by positivity) le_rfl h.dim h.div h.top low.1 fun x p =>
    ⟨(low.2 _ p).1.trans (congrFun h.fibre x).ge, (mul_pos two_pos (low.2 _ p).2).trans_le (h.le _)⟩).mono ((Pulls.of (h.dom _ (.inl rfl)).2).congr fun _ => by simp)
      (IsConvex.zero.congr fun _ => (sub_self _).symm)).of_le le_rfl l₅ (by simp)
  obtain ⟨Q, m, bound, le⟩ := k U i fin level on
  have one := (True.exists_scale_free_class_norm_bound (wider (True.long 0 F Z)) ⟨_, cU⟩).choose_spec.2 N (F.near F.z U) _ (True.tame_long (F := wider F) s.tame) 1 one_pos
    ((True.semi_of_convex (cU.add cU)).congr ((here on).mono fun _ k => by simp [k.1])) ((True.semi_of_convex IsConvex.zero).congr ((here on).mono fun _ k => by simp [k.1]))
  rw [← add_sub_cancel (X (point (V ∘ down) coord) * Q) (_ + _), map_add, map_mul]
  exact (norm_add_le_of_le (norm_mul_le_of_le one ((True.norm_long (True.polys_long (F := wider F) m)).trans ((True.norm_long (F := wider F) m).trans bound)))
    ((True.norm_long (True.polys_long (F := wider F) (sub_mem (mem j) (mul_mem (Setup.X_mem s.tame) m)))).trans le)).trans_eq (by rw [True.largeScaleNormConstant]; ring)

end Frames
end FormsAsCovers.Summit.Exact
