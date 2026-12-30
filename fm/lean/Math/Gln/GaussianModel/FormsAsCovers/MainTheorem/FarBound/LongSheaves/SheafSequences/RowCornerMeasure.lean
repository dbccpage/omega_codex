import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.SecondEstimates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.CornerBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Grand.Limit Filter Diagonal Pairing
open Subquotient₃ _root_.FormsAsCovers.Summit.Far.Line
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open scoped ENNReal NNReal

variable {P P₀ I J ι α K Ψ : Type} [Divisors P] [Divisors P₀] [Fintype ι] {d d₀ N o u j : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} (B : Diagonal.Base X)
  (H : (convex P).Convex) {H₀ : (convex P₀).Convex} (π : Lined ι X₀ X) (g : Deg H₀) {l : Filter I} {t θ : ℝ}

structure IsEighthOfPolarisation : Prop where
  nef : IsConvex g.1 ∧ IsConvex ((4⁻¹ : ℝ) • H.1 - g.1 ∘ π.fst)
  low : g.1 ∘ π.fst ≤ (8⁻¹ : ℝ) • H.1
  high : ∃ c ≥ 0, (8⁻¹ : ℝ) • H.1 ≤ π.up g.1 c
  ends : (fun p => ∑ i, |π.υ i p|) ∈ B.cone
  large : IsLarge H.1

variable (t θ) in
def degreesAt (n : ℕ) : Set (P → ℝ) := .Icc ((t * (n + θ / 2)) • (eighth H).1) ((t * (n + θ)) • (eighth H).1)

variable {B H} {𝓓 : Deep B H.1 l}

variable (t u j) in
structure IsAt (a : I → P → ℝ) (x : Spot 𝓓 N o θ) : Prop where
  slow : x.s = (u / 8 : ℝ) • H.1 + (j : ℝ) • g.1 ∘ π.fst
  base : x.c = a
  degrees : degreesAt H t θ (8 * o + u + j) ⊆ x.degrees t

variable {π g} (h : IsEighthOfPolarisation B H π g)

omit [NeZero d] in
include h in
theorem IsEighthOfPolarisation.exists_spot (pos : 0 ≤ θ) (le : u + 2 * j ≤ 8 * N) {a : I → P → ℝ} (base : ∀ i, a i ∈ B.cone ∧ (N : ℝ) • (𝓓.E i).1 - a i ∈ B.cone ∧ a i ≤ (N : ℝ) • (𝓓.E i).1)
    (t0 : 0 ≤ t) (late : X.first ≤ (t * (θ / 2)) • (eighth H).1) : ∃ x : Spot 𝓓 N o θ, IsAt u j π g t a x := by
  obtain ⟨c, c0, high⟩ := h.high
  rify at le; have j0 := j.cast_nonneg (α := ℝ)
  have low := smul_le_smul_of_nonneg_left h.low j0; have up {x y : ℝ} (l : x ≤ y) := smul_le_smul_of_nonneg_right l h.large.nonneg
  have slack : 0 ≤ (j * c) • fun p => ∑ i, |π.υ i p| := fun _ => by dsimp; positivity
  have slow : (u / 8 : ℝ) • H.1 + (j : ℝ) • g.1 ∘ π.fst ≤ ((u + j) / 8 : ℝ) • H.1 := (add_le_add le_rfl low).trans_eq (by module)
  refine ⟨⟨_, (o + (u + j) / 8 : ℝ) • H.1, a, ⟨isConvex_add₂ (isConvex_smul H.2 (u / 8)) (isConvex_smul (π.hom.isPull.convex h.nef.1) j),
    isConvex_congr (isConvex_add₂ (isConvex_smul H.2 (N - u / 8 - j / 4) (by linarith)) (isConvex_smul h.nef.2 j))⟩, base, isConvex_smul H.2 _, ⟨_, B.cone.smul_mem (mul_nonneg j0 c0) h.ends⟩,
    le_add_of_le_of_nonneg ((add_le_add (up (sub_le_self _ pos)) slow).trans (add_smul ..).ge) slack, up (by linarith), slow.trans (up (by linarith))⟩, rfl, rfl,
    Set.Icc_subset_Icc ((add_le_add le_rfl late).trans_eq (by unfold eighth; module)) (le_trans ?_ (smul_le_smul_of_nonneg_left ((add_le_add (up (show o + (u + θ) / 8 ≤ o + θ + u / 8 by linarith))
      (smul_le_smul_of_nonneg_left high j0)).trans_eq (by unfold Lined.up; module)) t0))⟩
  exact le_of_eq (by unfold eighth; module)

variable {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} (f : ScaledKernel κ t)

variable (H θ) in
def Estimated {A : MatrixSequenceModule X} (p : κ.S.Rule) (z : ℝ≥0) (Z : Bool → (P → ℝ) → A.Sub) (a b : P → ℝ) (n : ℕ) (Y W K' : A.Sub) : Prop := letI 𝓢 := f.scene A
  ∀ D ∈ degreesAt H t θ n, ∀ ⦃D' R T⦄, Spotted z D 𝓢 p (Z true a) (Z false a) R → Spotted z D 𝓢 p (Z true b) (Z false b) T → R.hi ≤ T.hi ∧ R.lo ≤ T.lo → kernel 𝓢 p ≤ R.hi →
    𝓢.G (closedRow 𝓢 D' Y) ⊥ ≠ ∞ ∧ 𝓢.G (closedRow 𝓢 D' K') ⊥ ≠ ∞ → D' ≤ D → (∀ V ∈ [Y, W], 𝓢.G (𝓢.row D V) (𝓢.row D' V) ≤ z) → Wide.Estimates (32 * z) 𝓢 D' (kernel 𝓢 p) Y W K' R T

variable {f}

omit [NeZero d] in
theorem eventually_full {Y A c} {z : ℝ≥0} (deep : Pairing.IsDeep (𝓢 := (f.scene <| 𝓓.A ·)) l Y) (c0 : 0 ≤ c) (cv : IsConvex (π.up A c)) (full : π.IsFull κ.S A) (pos : 0 < z) :
    ∀ᶠ i in l, letI 𝓢 := f.scene (𝓓.A i); 𝓢.G (closedRow 𝓢 (A ∘ π.fst) (Y i)) ⊥ ≠ ∞ ∧ ∀ D ≤ π.up A c, 𝓢.G (𝓢.row D (Y i)) (𝓢.row (A ∘ π.fst) (Y i)) ≤ z := by
  filter_upwards [Below.iff.1 (deep.below κ.free cv) z (ENNReal.coe_pos.2 pos), deep.finite κ.free cv] with i upper fin
  have mono {D} (l : D ≤ π.up A c) : (f.scene (𝓓.A i)).row D (Y i) ≤ (f.scene (𝓓.A i)).row (π.up A c) (Y i) := Product.prod_mono _ (lat_mono l) le_rfl
  have le := mono (D := A ∘ π.fst) (le_add_of_nonneg_right fun _ => by dsimp; positivity)
  replace fin := ne_top_of_le_ne_top fin (Gauge.mono_left _ le)
  refine ⟨by rwa [Gauge.closure_left], fun D l => (Gauge.mono_left _ (mono l)).trans (ENNReal.le_of_add_le_add_right fin ?_)⟩
  grw [Gauge.add_of_le _ le bot_le, upper, full c c0, ← full 0 le_rfl, π.up_zero, Rk_gen, (f.scene (𝓓.A i)).le_row _ (deep.full i), add_comm]

variable [Nonempty P₀] [DecidableEq ι] [Fintype α] [DecidableEq α] [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ₀ Λ : Degrees K Ψ} {δ : π.link.Lowering κ.S Λ₀} {n : ℕ}
  {list : Option α → Subquotient₃.Terms X₀ X} {s : Script list δ n (t • g) H.1} {fl : Subquotient₃.Flow X₀ Λ t}

include h in
set_option maxHeartbeats 600000 in
theorem IsEighthOfPolarisation.eventually_measured {k : ℕ} {r : ℤ} {row : ℤ → Fin (4 * n + 1)} {x : J → Spot 𝓓 N o θ} {γ : I → P → ℝ} {A b : I → Deg H₀} {Y : ∀ i, Subquotient₃.Block α → (𝓓.A i).Sub}
    {M : ∀ i, (𝓓.A i).Sub} {z₀ : ℝ≥0} (t0 : 0 ≤ t) (θ0 : 0 ≤ θ) (late : majorant ∘ π.fst ≤ (t * (θ / 2)) • (eighth H).1)
    (flow : ∀ a, π.link.fn (((moveHom TestsBoundedBy.even).comp fl.φ.toRingHom) a) = f.zone.hom (π.link.fn a)) (fits : s.Fits (t • (8 * o + u - r - n + θ / 2 : ℝ) • g.1))
    (rows : ∀ j ∈ Finset.Icc 1 k, (row (r + j)).1 = r + j + n)
    (spots : ∀ j ∈ Finset.Icc 1 k, (∃ q, IsAt u j π g t (fun i => γ i + (j : ℝ) • (A i).1 ∘ π.fst) (x q)) ∧ ∃ q, IsAt u j π g t (fun i => γ i + (b i).1 ∘ π.fst) (x q))
    (deep : ∀ V ∈ [(Y · .main), (Y · .sub), M], Pairing.IsDeep (𝓢 := (f.scene <| 𝓓.A ·)) l V) (pos : 0 < z₀) :
    ∀ᶠ i in l, letI 𝓢 := f.scene (𝓓.A i); ∀ ⦃p Z S e z Z'⦄, z₀ ⊔ e ≤ z → Subquotient₃.ContainsRowsAtPoints f p x i Z S e → p.RuleLiesOnSites (.range TestsBoundedBy.odd) → Z' ≤ M i →
      (∀ j ∈ Finset.Icc 1 k, (j : ℝ) • (A i).1 ≤ (b i).1 ∧ Estimated H θ f p z Z ((o : ℝ) • (𝓓.E i).1 + (γ i + (j : ℝ) • (A i).1 ∘ π.fst))
        ((o : ℝ) • (𝓓.E i).1 + (γ i + (b i).1 ∘ π.fst)) (8 * o + u + j) (Y i .main) (Y i .sub) Z') →
      ∀ (q : π.lines.Fits H₀ (𝓓.h i)) ⦃v v' : Deg (𝓓.h i)⦄, v.1 + v'.1 = (u / 8 : ℝ) • H.1 + γ i → ∃ R, Wide.IsMeasured (𝓢 := 𝓢) s fl (Y i) Z' p (32 * z) R row (g + A i) r k ∧
        ∀ ⦃x y⦄ (a : x ⟶ y), R.rank a = (S.onCorner q v v').rank a := by
  obtain ⟨⟨c, c0, high⟩, y, y0, offset, y1⟩ := And.intro h.high (fits.offset 0)
  have eq (j) (m : j ∈ Finset.Icc 1 k) : twists n s.D (t • g) (0, row (r + j)) + 0 = (t * ((8 * o + u + j : ℕ) + θ / 2)) • g.1 + y • majorant := by
    have e : ((row (r + j)).1 : ℝ) = r + j + n := mod_cast rows j m
    change s.D 0 + (row (r + j)).1 • t • g.1 + 0 = _
    rw [offset, ← Nat.cast_smul_eq_nsmul ℝ, e]; module
  have slack (V) (mem : V ∈ [(Y · .main), (Y · .sub), M]) := (Finset.Icc 1 k).eventually_all.2 fun j m =>
    eventually_full (π := π) (c := t * ((8 * o + u + j : ℕ) + θ / 2) * c) (deep V mem) (by positivity) (isConvex_add₂ (π.hom.isPull.convex
      ((eq j m).symm ▸ isConvex_add₂ (isConvex_smul h.nef.1 _) (isConvex_smul Divisors.majorant_mem y))) (isConvex_smul (B.convex h.ends) _)) (fits.full (0, row (r + j))) pos
  filter_upwards [slack _ (.head _), slack _ (.tail _ (.head _)), slack _ (.tail _ (.tail _ (.head _)))] with i main sub top p Z S e z Z' small has on inside each q v v' sum
  have poly (p : κ.S.Rule) : ∀ a ∈ entries p, ∃ D, a ∈ κ.S.poly D D := let ⟨D, _, x, y, z⟩ := p.deg
    Set.forall_mem_insert.2 ⟨⟨D, AddSubmonoid.subset_closure ⟨_, x, _, y, p.val_den.symm⟩⟩, fun _ m => ⟨D, z m⟩⟩
  have count : (entries s.q ∪ entries p).Countable := ((s.q.finite.insert _).union (p.finite.insert _)).countable
  obtain ⟨R, ker, blur, ranks, near⟩ := has.exists_corner π on δ flow count (fun a m => Or.elim m (poly s.q a) (poly p a)) Set.subset_union_right q v v'
  refine ⟨R, ⟨blur _, fun j m => ?_⟩, ranks⟩
  have size : 0 ≤ t * ((8 * o + u + j : ℕ) + θ / 2) := by positivity
  have up : 0 ≤ majorant ∘ π.fst := fun _ => (majorant_pos _).le
  have mem : (t * ((8 * o + u + j : ℕ) + θ / 2)) • (eighth H).1 + y • majorant ∘ π.fst ∈ degreesAt H t θ (8 * o + u + j) :=
    ⟨le_add_of_nonneg_right (smul_nonneg y0 up), (add_le_add le_rfl ((smul_le_of_le_one_left up (y1 rfl)).trans late)).trans_eq (by module)⟩
  have spotted {a : I → P → ℝ} {w : Deg H₀} (k : ∃ q, IsAt u j π g t (fun i => γ i + a i) (x q)) (e : w.1 ∘ π.fst = (j : ℝ) • g.1 ∘ π.fst + a i) :
      Spotted z ((t * ((8 * o + u + j : ℕ) + θ / 2)) • (eighth H).1 + y • majorant ∘ π.fst) (f.scene (𝓓.A i)) p (Z true ((o : ℝ) • (𝓓.E i).1 + (γ i + a i)))
        (Z false ((o : ℝ) • (𝓓.E i).1 + (γ i + a i))) (R.row w) := by
    obtain ⟨n, k⟩ := k
    have := near n w (by change w.1 ∘ π.fst + v.1 + v'.1 = _; rw [add_assoc, sum, e, k.slow, k.base]; module) _ (k.degrees mem) _ le_rfl
    simp only [k.base, Gauge.self, add_zero] at this
    exact this.imp_right (.imp (·.trans (ENNReal.coe_le_coe.2 (le_sup_right.trans small))) (·.trans (ENNReal.coe_le_coe.2 (le_sup_right.trans small))))
  have le : (j • (g + A i)).1 ≤ (j • g + b i).1 := le_of_eq_of_le (by change j • (g.1 + (A i).1) = j • g.1 + _; module) (add_le_add le_rfl (each j m).1)
  have sends := R.sends (a := j • (g + A i)) (b := j • g + b i) (s := 1) (one_mem_secs_of_nonneg (sub_nonneg.2 le))
  rw [R.action.one] at sends
  have under : (t * ((8 * o + u + j : ℕ) + θ / 2)) • (eighth H).1 + y • majorant ∘ π.fst ≤ π.up (twists n s.D (t • g) (0, row (r + j)) + 0) (t * ((8 * o + u + j : ℕ) + θ / 2) * c) :=
    (add_le_add (smul_le_smul_of_nonneg_left high size) le_rfl).trans_eq (by rw [eq j m]; ext; simp only [Lined.up]; dsimp; ring)
  have less := ENNReal.coe_le_coe.2 (le_sup_left.trans small)
  have one := spotted (a := fun i => (j : ℝ) • (A i).1 ∘ π.fst) (w := j • (g + A i)) (spots j m).1
    (show j • (g.1 ∘ π.fst + (A i).1 ∘ π.fst) = (j : ℝ) • g.1 ∘ π.fst + (j : ℝ) • (A i).1 ∘ π.fst by module)
  have two := spotted (a := fun i => (b i).1 ∘ π.fst) (w := j • g + b i) (spots j m).2 (show j • g.1 ∘ π.fst + (b i).1 ∘ π.fst = (j : ℝ) • g.1 ∘ π.fst + (b i).1 ∘ π.fst by module)
  have key := (each j m).2 _ mem (D' := (twists n s.D (t • g) (0, row (r + j)) + 0) ∘ π.fst) one two ⟨fun _ m => sends.hi m, fun _ m => sends.lo m⟩ (ker _)
  replace key := key ⟨(main j m).1, ne_top_of_le_ne_top (top j m).1 (Gauge.mono_left _ (Gauge.closure_mono _ (Product.prod_mono _ le_rfl inside)))⟩
    (by rw [eq j m]; exact add_le_add (smul_le_smul_of_nonneg_left h.low size) le_rfl)
  exact ⟨j • g + b i, le, key (List.forall_mem_cons.2 ⟨((main j m).2 _ under).trans less, List.forall_mem_singleton.2 (((sub j m).2 _ under).trans less)⟩)⟩

end FormsAsCovers.Summit.Far.Slow
