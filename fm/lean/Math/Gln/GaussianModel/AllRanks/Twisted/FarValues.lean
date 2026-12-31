import Gln.GaussianModel.AllRanks.Twisted.Cancellation

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {E Ω Ω' : Lin} [Tensor E] [Tensor Ω] [Tensor Ω'] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {I J : Type*} {l : Filter I} {δ δ' c ε : ℝ}

variable (E Ω l) in
structure Values where
  val : I → Point E Ω
  inf {ι : Type} [Finite ι] (X Y : E.Sub ι) : Tendsto (fun i => dist (val i (X ⊓ Y)) (val i X ⊓ val i Y)) l (𝓝 0)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : E.Sub ι) : Tendsto (fun i => dist (val i (X.map f)) ((val i X).map f)) l (𝓝 0)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) (X : E.Sub ι) : Tendsto (fun i => dist (val i (X.comap f)) ((val i X).comap f)) l (𝓝 0)

namespace Values

variable (l) in
def const (σ : SitedFieldEmbedding E Ω) : Values E Ω l := ⟨fun _ => σ.toPoint, by simp [tendsto_const_nhds], by simp [tendsto_const_nhds], by simp [tendsto_const_nhds]⟩

def push (v : Values E Ω l) (σ : SitedFieldEmbedding Ω Ω') : Values E Ω' l where
  val i := ⟨⟨σ.toLax.comp (v.val i).toLax, fun X => (σ.rk_eq _).trans ((v.val i).rk_eq X)⟩, fun g X =>
    (congrArg (σ ·) ((v.val i).map_perm g X)).trans (σ.map_perm g _)⟩
  inf X Y := (v.inf X Y).congr fun i => by rw [← σ.dist_eq, σ.map_inf]; rfl
  map f X := (v.map f X).congr fun i => by rw [← σ.dist_eq, σ.map_map]; rfl
  comap f X := (v.comap f X).congr fun i => by rw [← σ.dist_eq, σ.map_comap]; rfl

@[simp] theorem push_val (v : Values E Ω l) (σ : SitedFieldEmbedding Ω Ω') (i) (X : E.Sub ι) : (v.push σ).val i X = σ (v.val i X) := rfl

def Follows (v : Values E Ω l) (δ : ℝ) (X : E.Sub ι) (Y : I → Ω.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ i in l, dist (v.val i X) (Y i) ≤ δ + ε

variable {v : Values E Ω l} {X X' : E.Sub ι} {Y Y' : I → Ω.Sub ι}

theorem follows_of_le (h : ∀ᶠ i in l, dist (Y i) (v.val i X) ≤ δ) : v.Follows δ X Y := fun _ _ => h.mono fun _ _ => by rw [dist_comm]; linarith

theorem follows_of_eq (h : ∀ i, v.val i X = Y i) : v.Follows 0 X Y := follows_of_le (by simp [h])

variable (v X) in
theorem follows_self : v.Follows 0 X (v.val · X) := follows_of_eq fun _ => rfl

namespace Follows
variable (h : v.Follows δ X Y)
include h

theorem mono (le : δ ≤ δ') : v.Follows δ' X Y := fun ε p => (h ε p).mono fun _ _ => by linarith

theorem move (k : ∀ᶠ i in l, dist (Y i) (Y' i) ≤ δ') : v.Follows (δ + δ') X Y' := fun ε p => by
  filter_upwards [h ε p, k] with i _ _; linarith [dist_triangle (v.val i X) (Y i) (Y' i)]

protected theorem inf (k : v.Follows δ' X' Y') : v.Follows (δ + δ') (X ⊓ X') fun i => Y i ⊓ Y' i := fun ε p => by
  have p : 0 < ε / 3 := by positivity
  filter_upwards [h _ p, k _ p, (v.inf X X').eventually_le_const p] with i _ _ _
  grw [dist_triangle _ (v.val i X ⊓ v.val i X'), dist_inf_inf]; linarith

protected theorem map (f : Mat ι κ) : v.Follows δ (X.map f) fun i => (Y i).map f := fun ε p => by
  filter_upwards [h _ (half_pos p), (v.map f X).eventually_le_const (half_pos p)] with i _ _
  grw [dist_triangle _ ((v.val i X).map f), dist_map_le]; linarith

protected theorem comap (f : Mat κ ι) : v.Follows δ (X.comap f) fun i => (Y i).comap f := fun ε p => by
  filter_upwards [h _ (half_pos p), (v.comap f X).eventually_le_const (half_pos p)] with i _ _
  grw [dist_triangle _ ((v.val i X).comap f), dist_comap_le]; linarith

protected theorem prod {X' : E.Sub κ} {Y'} (k : v.Follows δ' X' Y') : v.Follows (δ + δ') (X.prod X') fun i => (Y i).prod (Y' i) :=
  (h.comap _).inf (k.comap _)

protected theorem sup (k : v.Follows δ' X' Y') : v.Follows (δ + δ') (X ⊔ X') fun i => Y i ⊔ Y' i := by
  simp only [Lin.Sub.sup_eq_map]; exact (h.prod k).map _

theorem rk_le [l.NeBot] (k : ∀ᶠ i in l, rk (Y i) ≤ c) : rk X ≤ c + δ := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨i, _, _⟩ := ((h ε p).and k).exists
  linarith [(abs_le.1 (abs_rk_sub_le (v.val i X) (Y i))).2, (v.val i).rk_eq X]

end Follows

theorem eventually_excess_le_val (v : Values E Ω l) (X X' : E.Sub ι) (p : 0 < ε) : ∀ᶠ i in l, exc X X' ≤ exc (v.val i X) (v.val i X') + ε := by
  filter_upwards [(v.inf X X').eventually_le_const p] with i _
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  linarith [(abs_le.1 (abs_rk_sub_le (v.val i (X ⊓ X')) (v.val i X ⊓ v.val i X'))).1, (v.val i).rk_eq X, (v.val i).rk_eq (X ⊓ X')]

theorem _root_.Grand.Twisted.excess_le_add_dist (X Y X' Y' : Ω.Sub ι) : exc X Y ≤ exc X' Y' + dist X X' + dist Y Y' := by
  linarith [excess_triangle₄ X X' Y, excess_triangle₄ X' Y' Y, excess_le_dist₂ X X', dist_comm Y Y', excess_le_dist₂ Y' Y]

namespace Follows

theorem excess_le_of_follows [l.NeBot] (h : v.Follows δ X Y) (h' : v.Follows δ' X' Y') (k : ∀ᶠ i in l, exc (Y i) (Y' i) ≤ c) : exc X X' ≤ c + δ + δ' :=
  le_of_forall_pos_le_add fun ε p => by
    have p : 0 < ε / 3 := by positivity
    obtain ⟨i, ⟨_, _⟩, _, _⟩ := (((h _ p).and (h' _ p)).and (k.and (v.eventually_excess_le_val X X' p))).exists
    linarith [excess_le_add_dist (v.val i X) (v.val i X') (Y i) (Y' i)]

theorem dist_le [l.NeBot] (h : v.Follows δ X Y) (h' : v.Follows δ' X' Y) : dist X X' ≤ δ + δ' := le_of_forall_pos_le_add fun ε p => by
  have p : 0 < ε / 4 := by positivity
  obtain ⟨i, ⟨_, _⟩, _, _⟩ := (((h _ p).and (h' _ p)).and ((v.eventually_excess_le_val X' X p).and (v.eventually_excess_le_val X X' p))).exists
  linarith [dist_eq_excess_add_excess X X', dist_eq_excess_add_excess (v.val i X) (v.val i X'), dist_triangle_right (v.val i X) (v.val i X') (Y i)]

theorem finsetInf {s : Finset J} {X : J → E.Sub ι} {Y : I → J → Ω.Sub ι} (h : ∀ j ∈ s, v.Follows δ (X j) (Y · j)) :
    v.Follows (s.card * δ) (s.inf X) fun i => s.inf (Y i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using follows_of_eq fun i => (v.val i).map_top
  | cons j s _ k =>
    simp only [Finset.inf_cons]; rw [Finset.forall_mem_cons] at h
    exact (h.1.inf (k h.2)).mono (by rw [Finset.card_cons]; push_cast; linarith)

protected theorem relComp {X : E.Sub (κ ⊕ μ)} {X' : E.Sub (ι ⊕ κ)} {Y Y'} (h : v.Follows δ X Y) (k : v.Follows δ' X' Y') :
    v.Follows (δ' + δ) (X.relComp X') fun i => (Y i).relComp (Y' i) := ((k.comap _).inf ((h.comap _).comap _)).map _

protected theorem follows_congruenceRel {K X X' : E.Sub Unit} {N Y Y'} (k : v.Follows ε K N) (h : v.Follows δ X Y) (h' : v.Follows δ' X' Y') :
    v.Follows (δ + δ' + ε) (congruenceRel K X X') fun i => congruenceRel (N i) (Y i) (Y' i) := (h.prod h').inf (k.comap _)

end Follows

theorem eventually_auto [Complete Ω] [IsRich Ω] (v : Values E Ω l) {a : Auto E} {A : Set Site} (c : A.Countable) (o : On Aᶜ a.1.graph)
    (s : Finset (E.Sub Unit)) (p : 0 < ε) : ∀ᶠ i in l, ∃ b : Auto Ω, On Aᶜ b.1.graph ∧ ∀ X ∈ s, dist (b • v.val i X) (v.val i (a • X)) ≤ ε := by
  have p : 0 < ε / 5 := by positivity
  filter_upwards [(v.comap .inl a.1.graph).eventually_le_const p, (v.comap .inr a.1.graph).eventually_le_const p,
    s.eventually_all.2 fun X _ => (((v.follows_self X).comap .fst).inf (v.follows_self a.1.graph)).map .snd _ p] with i x y z
  obtain ⟨b, -, o, e⟩ := exists_extends rich_top trivial c ((v.val i).on o)
  rw [(Auto.graphIso a).kernel] at x; rw [(Auto.graphIso a).slack] at y
  rw [Lax.map_bot, dist_of_le bot_le, rk_bot] at x y
  refine ⟨b, o, fun X m => ?_⟩
  have z : dist (v.val i (a • X)) ((v.val i a.1.graph).relImage (v.val i X)) ≤ _ := z X m
  have t : dist ((v.val i a.1.graph).relImage (v.val i X)) (b • v.val i X) ≤ _ := dist_relImage _ b.1.graph _ _
  rw [dist_self, dist_eq_two_mul_excess _ b.1.graph, (v.val i).rk_eq, Lin.Map.rk_graph, Lin.Map.rk_graph] at t
  rw [dist_comm]; linarith [dist_triangle (v.val i (a • X)) ((v.val i a.1.graph).relImage (v.val i X)) (b • v.val i X)]

end Values
end Grand.Twisted
