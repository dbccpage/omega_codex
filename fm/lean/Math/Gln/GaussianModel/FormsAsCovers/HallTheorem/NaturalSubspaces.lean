import Gln.GaussianModel.FormsAsCovers.HallTheorem.SiteColouring

namespace FormsAsCovers.Hall.Leibniz

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois RamanujanBound Lin.Sub Set Filter Topology

theorem exists_swap_on {R : Type} [OpField R] {U : Set Site} (big : ¬U.Countable) {g : Laurent.Sym} (f : ∀ s ∉ U, g s = s) {α : Type} [Countable α] (x : α → R) :
    ∃ θ : R, IsUnit θ ∧ Lies U θ ∧ ∀ a, θ * x a = g • x a * θ := by
  classical
  obtain ⟨B, b, o⟩ := exists_lies (x, g • x)
  obtain ⟨k, onto⟩ := exists_surjective_nat (Option α)
  obtain ⟨θ, u, l, e⟩ := OpField.swaps g (B \ U) (fun n => (k n).elim 0 x) (b.mono sdiff_le) fun s m => f s m.2
  obtain ⟨A, sub, a, l⟩ := l.exists_countable
  obtain ⟨n, inj⟩ := countable_iff_exists_injOn.1 a
  have v := Set.Infinite.natEmbedding (U \ B) fun h => big ((h.countable.union b).mono (by simp))
  obtain ⟨π, p⟩ := Site.exists_extend (a.union b) (f := fun s => if s ∈ B then s else v (n s)) fun s m t k => by
    have := (v (n s)).2.2; have := (v (n t)).2.2
    dsimp only; split_ifs; exacts [id, by grind, by grind, fun h => inj (by grind) (by grind) (v.injective (Subtype.ext h))]
  have fix := o.fixed (g := π) (by grind)
  refine ⟨π • θ, u.map (MulSemiringAction.toRingHom _ R π), (l.image π).mono (image_subset_iff.2 fun s m => ?_), fun a => ?_⟩
  · have := (v (n s)).2.1; grind
  obtain ⟨n, q⟩ := onto (some a)
  have a : π • x a = x a ∧ π • g • x a = g • x a := ⟨congr($fix.1 a), congr($fix.2 a)⟩
  simpa [q, a] using congrArg (π • ·) (e n)

theorem exists_finitary (g : Laurent.Sym) (I : Finset Site) :
    ∃ (h : Laurent.Sym) (I' : Finset Site), (∀ s, s ∈ I ∨ g s = s → h s = g s) ∧ ∀ s ∉ I', h s = s := by
  induction I using Finset.induction with
  | empty => exact ⟨1, ∅, by simp +contextual⟩
  | insert a I _ k =>
    obtain ⟨h, I', p, q⟩ := k
    refine ⟨Equiv.swap (h a) (g a) * h, {h a, g a} ∪ I', fun s m => ?_, fun s n => ?_⟩ <;> rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    · have := h.apply_eq_iff_eq (x := s) (y := a); have := g.apply_eq_iff_eq (x := s) (y := a); grind
    · grind

variable {L N : Lin} {ι A : Type} [Finite ι]

def kept (D : Op N) : Class N where
  Mem X := ∀ v ∈ X, (fun i => D (v i)) ∈ X
  top := by simp
  inf h k v m := ⟨h v m.1, k v m.2⟩
  map {_ _ _ _ f _} h := fun _ ⟨v, m, e⟩ => ⟨_, h v m, e ▸ funext (f.app_natural (D : N.M →+ N.M) v)⟩
  comap {_ _ _ _ f _} h v m := by rw [Lin.Sub.mem_comap]; convert h _ m using 1; exact funext (f.app_natural (D : N.M →+ N.M) v)

theorem mem_graph {x : Op N} {v} : v ∈ x.graph ↔ x (v (.inl ())) = v (.inr ()) := by simp [mem_iff_rel]

theorem kept_graph {D x : Op N} (h : Commute x D) : kept D x.graph := fun v m => mem_graph.2 (by rw [← mem_graph.1 m]; exact congr($h.eq _))

variable [Ranked N]

theorem commutator_le_dist {D : Op N} {Y} (h : kept D Y) (x : Op N) : ‖D * x - x * D‖ ≤ dist x.graph Y := by
  have l := Pigeon.lawful_ops (fun _ : Unit ⊕ Unit => D) id
  have a : exc Y (l.pre x.graph) ≤ exc Y x.graph := l.excess_img_eq_excess_pre .. ▸ excess_mono₃ (fun _ m => let ⟨v, m, e⟩ := l.mem_img.1 m; e ▸ h v m) le_rfl
  have b : rk (x.graph ⊓ l.pre x.graph) ≤ rk (D * x - x * D).ker := by
    rw [← rk_map_eq (f := .fst) fun v m z => ?_]
    · exact rk_mono (map_le_iff.2 fun v => by simp +contextual [mem_graph])
    have z : v (.inl ()) = 0 := by simpa using congrFun z ()
    ext (_ | _); exacts [z, by simp [← mem_graph.1 m.1, z]]
  have := excess_triangle₄ x.graph Y (l.pre x.graph)
  rw [excess_eq_rank_sub_rank_inf₂, Op.rk_graph] at this; rw [Op.rk_ker] at b; rw [dist_eq_excess_add_excess]; linarith

theorem rk_null {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {E : Option (κ ⊕ ι) → Option (κ ⊕ ι) → Op N} (u : IsUnits E)
    {M : κ → ι → Op N} (c : ∀ a b k i, Commute (E a b) (M k i)) :
    rk (Op.null M) = Fintype.card ι - Fintype.card (Option (κ ⊕ ι)) * ‖Op.flat E M‖ := by
  have m (i j k l a) : E i j (E k l a) = if j = k then E i l a else 0 := by rw [← Op.mul_apply, u.mul]; split <;> rfl
  have c (a b k i v) : M k i (E a b v) = E a b (M k i v) := congr($((c a b k i).symm.eq) v)
  have l : Pigeon.Lawful (L := N) ⊤ fun v a => ∑ i, E i a (v i) := ⟨Op.null fun a => Sum.elim (E · a) fun b => if b = a then -1 else 0, trivial,
    by simp [-Fintype.sum_option, Lin.Sub.Rel, DFunLike.ite_apply, add_neg_eq_zero, funext_iff]⟩
  have := l.rk_pre (Function.Involutive.bijective fun v => funext fun a => by simpa [-Fintype.sum_option, m] using congr($u.sum (v a))) ((Op.flat E M).ker.pow _)
  let f : Mat (Option (κ ⊕ ι)) ι := .pull fun i => some (.inr i)
  rw [show l.pre _ = (Op.null M).comap f from ?_, rk_comap,
    show Lin.Sub.map f (⊤ : N.Sub _) = ⊤ from top_unique fun v _ => ⟨fun o => o.elim 0 (Sum.elim 0 v), trivial, by simp [f]⟩] at this
  · simp only [exc, top_sup_eq, rk_top, rk_pow, Op.rk_ker, Nat.card_eq_fintype_card] at this; linarith
  ext v
  have k (a) : Op.flat E M (∑ i, E i a (v i)) = ∑ k, E (some (.inl k)) a (∑ i, M k i (v (some (.inr i)))) := by
    simp only [Op.flat, Op.sum_apply, Op.mul_apply]; simp [-Fintype.sum_option, m, c]
  simp only [Pigeon.Lawful.mem_pre, Lin.Sub.mem_pow, Op.mem_ker, k, Lin.Sub.mem_comap, Op.mem_null, f, Mat.pull_app]
  refine ⟨fun h k => (DFunLike.congr_fun u.sum (∑ i, M k i (v (some (.inr i))))).symm.trans ?_, fun h => by simp only [h]; simp⟩
  rw [Op.sum_apply]; exact Finset.sum_eq_zero fun a _ => by simpa [m] using congrArg (E a (some (.inl k))) (h a)

variable [Tensor L] [Complete L] [Products L]

theorem exists_emb (ρ : Op L →+* Op N) : ∃ j : Emb L N, ∀ x, j (Op.graph x) = (ρ x).graph := by
  classical
  obtain ⟨m, h⟩ := exists_matching (.id _) ρ fun {ι κ} _ _ M => by
    obtain ⟨S, c, o⟩ := exists_lies M
    obtain ⟨E, T, u, -, d, l⟩ := exists_units (Option (κ ⊕ ι)) (Op L) c
    have com (a b k i) := ((l a b).apart ((o.apply k).apply i) d.symm).commute
    rw [rk_null (u.map ρ) fun a b k i => (com a b k i).map ρ, ← Op.map_flat, norm_act]; exact (rk_null u com).symm
  have total {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ Y, m.Rel X Y := mem_of_graphs (P := ⟨fun X => ∃ Y, m.Rel X Y, ⟨_, m.top⟩,
    fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, m.inf a b⟩, fun ⟨_, a⟩ => ⟨_, m.map _ a⟩, fun ⟨_, a⟩ => ⟨_, m.comap _ a⟩⟩) (fun x => ⟨_, h x⟩) X
  choose j r using @total
  have eq {ι : Type} [Finite ι] {X : L.Sub ι} {Y} (h : m.Rel X Y) : j X = Y := by
    have := m.6 (m.inf (r X) h); rw [inf_idem] at this
    exact (eq_of_le_of_rk_le (inf_le_left (b := Y)) (by linarith [m.6 (r X)])).symm.trans (eq_of_le_of_rk_le inf_le_right (by linarith [m.6 h]))
  exact ⟨⟨.mk' j (fun X Y => eq (m.inf (r X) (r Y))) (fun f X => eq (m.map f (r X))) fun f X => eq (m.comap f (r X)),
    fun X => show rk (j X) = _ by linarith [m.6 (r X)]⟩, fun x => eq (h x)⟩

inductive Kind (A : Type)
  | plain | home | cell (a : A)

variable (e : Site × Kind A × ℕ ≃ Site)

def kind (x : Site) : Kind A := (e.symm x).2.1

@[simp] theorem kind_apply (p) : kind e (e p) = p.2.1 := by simp [kind]

def dom (I : Finset Site) : Set Site := {x | kind e x = .plain ∨ kind e x ≠ .home ∧ column e x ∈ I}

theorem dom_mono : Monotone (dom e) := fun _ _ l _ => .imp_right (.imp_right (@l _))

structure Cells (ρ : Op L →+* Op N) (t : Site → A → Op L) (φ : Site → A → Op N) : Prop where
  lies (s a) : Lies {x | kind e x = .home ∨ kind e x = .cell a ∧ column e x = s} (t s a)
  smul (G : Kind A → Laurent.Sym) (s a) : G .home = 1 → shift e (G ·.1) • t s a = t (G (.cell a) s) a
  carry {θ : Op L} {s s' a} : Lies {x | kind e x ≠ .home} θ → θ * t s a = t s' a * θ → ρ θ * φ s a = φ s' a * ρ θ

def natural (j : Emb L N) (φ : Site → A → Op N) : Class L where
  Mem X := ∀ᶠ I in atTop, On (dom e I) X ∧ ∀ a, kept (∑ s ∈ I, φ s a) (j X)
  top := by simp
  inf h k := (h.and k).mono fun _ h => ⟨(On _).inf h.1.1 h.2.1, fun a => by rw [Hom.map_inf]; exact (kept _).inf (h.1.2 a) (h.2.2 a)⟩
  map h := h.mono fun _ h => ⟨(On _).map h.1, fun a => by rw [Hom.map_map]; exact (kept _).map (h.2 a)⟩
  comap h := h.mono fun _ h => ⟨(On _).comap h.1, fun a => by rw [Hom.map_comap]; exact (kept _).comap (h.2 a)⟩

variable {e} {ρ : Op L →+* Op N} {t : Site → A → Op L} {φ : Site → A → Op N} {j : Emb L N} {x : Op L} {I : Finset Site}

set_option linter.unusedSectionVars false

theorem dom_subset : dom e I ⊆ {x | kind e x ≠ .home} := fun _ m => by grind [dom]

theorem lies_of_natural (h : (natural e j φ).closure x.graph) : Lies {x | kind e x ≠ .home} x :=
  Op.lies_iff.2 ((On.closed _).closure_le (P := natural e j φ) |>.2 (fun _ _ _ k => On.mono (Eventually.exists k).choose_spec.1 dom_subset) h)

variable (hj : ∀ x, j (Op.graph x) = (ρ x).graph)
include hj

theorem tendsto_commutator (h : (natural e j φ).closure x.graph) (B : Finset A) :
    Tendsto (fun I => ‖(∑ a ∈ B, ∑ s ∈ I, φ s a) * ρ x - ρ x * ∑ a ∈ B, ∑ s ∈ I, φ s a‖) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε pos => by
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 h ε pos
  refine Eventually.mono y fun I k => lt_of_le_of_lt ?_ d
  rw [Real.dist_0_eq_abs, abs_of_nonneg (IsRank.nonneg _), ← j.dist_eq, hj]
  refine commutator_le_dist (fun v m => ?_) _
  convert sum_mem (t := B) fun a _ => k.2 a v m; simp

theorem natural_graph (o : Lies (dom e I) x) (h : ∀ I' ≥ I, ∀ a, Commute (ρ x) (∑ s ∈ I', φ s a)) : natural e j φ x.graph :=
  (eventually_ge_atTop I).mono fun I' l => ⟨Op.lies_iff.1 (o.mono (dom_mono e l)), fun a => hj x ▸ kept_graph (h I' l a)⟩

variable (h : Cells e ρ t φ)
include h

theorem Cells.exists_plain : ∃ m : Emb L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), natural e j φ (m X) := by
  let u : Site ↪ Site := ⟨fun s => e (s, .plain, 0), fun _ _ => by simp⟩
  refine ⟨TestsBoundedBy.move u, mem_of_graphs (P := (natural e j φ).preimage (TestsBoundedBy.move u).toHom) fun x => ?_⟩
  have o : Lies {s | kind e s = .plain} (moveOp u x) := (lies_moveOp u x).mono (range_subset_iff.2 fun _ => kind_apply ..)
  rw [Class.preimage_apply, ← Op.graph_map]
  exact natural_graph hj (I := ∅) (o.mono fun _ => .inl) fun _ _ a => .sum_right _ _ _ fun s _ =>
    h.carry (o.mono (by grind)) (o.apart (h.lies s a) (by grind)).commute

theorem Cells.swaps [Countable A] : SwapsColumns e (natural e j φ) := by
  intro g T c f ι _ X x
  have := Fintype.ofFinite ι
  obtain ⟨I, o, -⟩ := Eventually.exists x
  obtain ⟨g', I', p, q⟩ := exists_finitary g I
  obtain ⟨M, rfl⟩ := Op.exists_null X
  let G : Kind A → Laurent.Sym := fun | .plain => g | .home => 1 | .cell _ => g'
  obtain ⟨θ, u, l, k⟩ := exists_swap_on (U := dom e I' ∩ column e ⁻¹' Tᶜ) (g := shift e (G ·.1))
    (fun k => not_countable_univ ((c.union (k.preimage (f := fun s => e (s, .plain, 0)) fun _ _ => by simp)).mono fun s _ => by simp [dom, em]))
    (e.surjective.forall.2 fun ⟨s, k, n⟩ => by cases k <;> simp [dom, G] <;> grind)
    (Sum.elim (Function.uncurry M) fun i : I' × A => t i.1 i.2)
  have l' := l.mono inter_subset_left
  refine ⟨θ, natural_graph hj l' fun I'' le a => ?_, u, l.mono inter_subset_right, ?_⟩
  · rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul, ← g'.sum_comp I'' (φ · a * ρ θ) fun s n => le (by_contra fun m => n (q s m))]
    refine Finset.sum_congr rfl fun s _ => h.carry (l'.mono dom_subset) ?_
    by_cases m : s ∈ I'
    · exact (k (.inr (⟨s, m⟩, a))).trans congr($(h.smul G s a rfl) * θ)
    · rw [q s m]; exact (l'.apart (h.lies s a) (disjoint_left.2 fun _ a b => by rcases a with a | a <;> rcases b with b | b <;> simp [b, m] at a)).commute
  refine (Op.null_mem (P := .equalizer (Op.turnEmb u).toHom (perm (shift e (G ·.1))).toHom) fun a b =>
    ((Op.turn_graph u).2 (k (.inl (a, b)))).trans (Op.graph_smul _)).trans (On.congr o (e.surjective.forall.2 fun ⟨s, k, n⟩ => ?_))
  cases k <;> simp +contextual [dom, G, p]

end FormsAsCovers.Hall.Leibniz
