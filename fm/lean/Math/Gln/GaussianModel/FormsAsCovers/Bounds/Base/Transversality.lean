import Gln.GaussianModel.FormsAsCovers.Bounds.Base.LocalRing
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section
namespace FormsAsCovers.Bound.Base
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub FormsAsCovers.Tuples Filter Topology
open GaussianFoundations.Galois (SubField turn)

variable {L M : Lin} [Tensor L] [Tensor M] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {δ ε : ℝ}

section
variable (N : M.Sub (Unit ⊕ Unit)) (q : Op M)

def kerAt : M.Sub Unit := (N ⊓ q.graph).map .fst

def imAt : M.Sub Unit := (N ⊔ q.graph).comap .inr

theorem rk_kerAt : rk (kerAt N q) = rk (N ⊓ q.graph) := rk_map_eq fun w m z => by
  have z : w (.inl ()) = 0 := by simpa using congrFun z ()
  ext (_ | _) <;> simp [z, ← mem_graph.1 m.2]

theorem rk_kerAt_add : rk (kerAt N q) + rk (imAt N q) ≤ rk N := by
  have a := rk_exact .fst (N ⊔ q.graph)
  have b := rk_mono (show q.graph.map .fst ≤ (N ⊔ q.graph).map .fst by gcongr; exact le_sup_right)
  have c := rk_mono (show (imAt N q).map .inr ≤ (N ⊔ q.graph) ⊓ ker .fst from map_le_iff.2 fun _ m => ⟨m, by simp [funext_iff]⟩)
  rw [rk_map_eq fun w _ z => by simpa [funext_iff] using z] at c
  have d := rk_sup_add_inf N q.graph
  simp only [Op.graph_fst, Op.rk_graph, rk_top, Nat.card_unique, Nat.cast_one] at b d
  linarith [rk_kerAt N q]

variable {N q}

theorem mem_kerAt {v} : v ∈ kerAt N q ↔ Sum.elim (fun _ => v ()) (fun _ => q (v ())) ∈ N := by
  refine ⟨?_, fun h => ⟨_, ⟨h, mem_graph.2 rfl⟩, by simp [unit_fun_eq]⟩⟩
  rintro ⟨w, ⟨m, g⟩, rfl⟩
  convert (show w ∈ N from m)
  ext (_ | _) <;> simp [mem_graph.1 g]

theorem rk_img_add (a : Op M) (X : M.Sub Unit) : rk (img a X) + rk (X ⊓ a.ker) = rk X := by
  rw [rk_img, exc]; linarith [rk_sup_add_inf X a.ker]

theorem kerAt_step {B t : Op M} (n : On S N) (oq : On S q.graph) (ob : On S B.graph) (ot : On Sᶜ t.graph) (sq : t * t = 0) (half : ‖t‖ = 1 / 2) :
    2 * rk (kerAt N (q + t * B)) ≤ rk (kerAt N q) + rk (kerAt N q ⊓ pre B (imAt N q)) := by
  have tt (a) : t (t a) = 0 := DFunLike.congr_fun sq a
  have comm {x : Op M} (o : On S x.graph) (a) : x (t a) = t (x a) := DFunLike.congr_fun (Op.tensor (Op.apart_iff.2 ⟨S, o, ot⟩)).1 a
  have a : kerAt N (q + t * B) ⊓ t.ker ≤ kerAt N q ⊓ t.ker := fun v ⟨m, z⟩ =>
    ⟨mem_kerAt.2 (by simpa [← comm ob, Op.mem_ker.1 z] using mem_kerAt.1 m), z⟩
  have b : img t (kerAt N (q + t * B)) ≤ (kerAt N q ⊓ pre B (imAt N q)) ⊓ t.range := fun v m => by
    obtain ⟨x, m, e⟩ := mem_img.1 m
    replace m := mem_kerAt.1 m
    refine ⟨⟨mem_kerAt.2 ?_, mem_pre.2 ?_⟩, Op.mem_range.2 ⟨x, e⟩⟩
    · convert Op.apply_mem ⟨S, n, ot⟩ m using 1
      ext (_ | _) <;> simp [← e, comm oq, tt]
    · refine mem_comap.2 ?_
      convert sub_mem (le_sup_left (b := q.graph) m) (le_sup_right (a := N) (mem_graph.2 rfl : Sum.elim (fun _ => x) (fun _ => q x) ∈ q.graph)) using 1
      ext (_ | _) <;> simp [← e, comm ob]
  have oe : On S (kerAt N q) := by unfold kerAt; in_class
  replace a := rk_mono a
  replace b := rk_mono b
  rw [Indep.rk_inf (Q := t.ker) ⟨S, oe, Class.comap _ ot⟩, Op.rk_ker, half] at a
  rw [Indep.rk_inf (Q := t.range) ⟨S, by unfold pre imAt; in_class, Class.map _ ot⟩, Op.rk_range, half] at b
  linarith [rk_img_add t (kerAt N (q + t * B))]

end

variable {k : SubField L} (F : SubField L)

def Tame (X : ∀ p : Point k, p.M.Sub ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (Z : L.Sub κ) (C : ℕ), F Z ∧
  ∀ (p : Point k) (φ ψ : Emb p.M p.M), dist (φ (X p)) (ψ (X p)) ≤ C * dist (φ (p.val Z)) (ψ (p.val Z))

variable {F}

namespace Tame
variable {X Y : ∀ p : Point k, p.M.Sub ι} {q : Op L}

theorem val {Z : L.Sub ι} (h : F Z) : Tame F fun p : Point k => p.val Z := ⟨_, _, Z, 1, h, by simp⟩

theorem map (h : Tame F X) (f : Mat ι κ) : Tame F fun p => (X p).map f :=
  let ⟨_, _, Z, C, m, h⟩ := h
  ⟨_, _, Z, C, m, fun p φ ψ => le_trans (by simpa only [Hom.map_map] using dist_map_le ..) (h p φ ψ)⟩

theorem comap (h : Tame F X) (f : Mat κ ι) : Tame F fun p => (X p).comap f :=
  let ⟨_, _, Z, C, m, h⟩ := h
  ⟨_, _, Z, C, m, fun p φ ψ => le_trans (by simpa only [Hom.map_comap] using dist_comap_le ..) (h p φ ψ)⟩

theorem inf (h : Tame F X) (h' : Tame F Y) : Tame F fun p => X p ⊓ Y p := by
  obtain ⟨⟨_, _, Z, C, m, h⟩, _, _, Z', C', m', h'⟩ := And.intro h h'
  refine ⟨_, _, Z.prod Z', C + C', F.prod m m', fun p φ ψ => ?_⟩
  have a := dist_map_le .fst ((φ (p.val Z)).prod (φ (p.val Z'))) ((ψ (p.val Z)).prod (ψ (p.val Z')))
  have b := dist_map_le .snd ((φ (p.val Z)).prod (φ (p.val Z'))) ((ψ (p.val Z)).prod (ψ (p.val Z')))
  have fst {α β} [Finite α] [Finite β] (A : p.M.Sub α) (B : p.M.Sub β) : (A.prod B).map .fst = A ∧ (A.prod B).map .snd = B := by simp
  simp only [fst] at a b
  simp only [Hom.map_inf, Lax.map_prod, Nat.cast_add]
  grw [dist_inf_inf, h, h', a, b, add_mul]

theorem prod {Y : ∀ p : Point k, p.M.Sub κ} (h : Tame F X) (h' : Tame F Y) : Tame F fun p => (X p).prod (Y p) := (h.comap .fst).inf (h'.comap .snd)

theorem sup (h : Tame F X) (h' : Tame F Y) : Tame F fun p => X p ⊔ Y p := by simpa only [Lin.Sub.sup_eq_map] using (h.prod h').map (.fst + .snd)

theorem graph (le : k ≤ F) (h : k q.graph) : Tame F fun p : Point k => (value p.val q).graph := by simpa only [Point.graph_value _ h] using val (le h)

theorem exists_on (h : Tame F X) : ∃ S : Set Site, S.Countable ∧ ∀ p, On S (X p) := by
  obtain ⟨_, _, Z, C, -, h⟩ := h
  obtain ⟨S, c, e⟩ := Sited.exists_fixed Z
  exact ⟨S, c, fun p => ⟨S, le_rfl, c, fun g f => by simpa [← p.val_perm, e g f] using h p (perm g) (.id _)⟩⟩

theorem exists_swap (s : k.Swaps F) {X Y : ∀ p : Point k, p.M.Sub Unit} (h : Tame F X) (h' : Tame F Y) (pos : 0 < ε) :
    ∃ θ : Op L, k θ.graph ∧ ∀ p, rk (X p ⊓ pre (value p.val θ) (Y p)) ≤ rk (X p) * rk (Y p) + ε := by
  obtain ⟨⟨S, c, o⟩, T, c', o'⟩ := And.intro h.exists_on h'.exists_on
  obtain ⟨g, d⟩ : ∃ g : Equiv.Perm Site, Disjoint (g '' S) T := (exists_copy Set.countable_empty c c' (by simp)).imp fun _ h => h.2.symm
  obtain ⟨_, _, Z, C, m, h⟩ := h
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt pos (C : ℝ)
  obtain ⟨_, n, -, w, near⟩ := s g ∅ (by simp) (by simp) m η pos
  obtain ⟨θ, u, rfl⟩ := Op.exists_unit w
  refine ⟨θ, n, fun p => ?_⟩
  have u' : IsUnit (value p.val θ) := isUnit_of_ker <| rk_eq_zero.1 <| by
    rw [Op.rk_ker, p.norm_value n, ← Op.rk_ker, Op.ker_eq_bot.2 (Op.isUnit_iff_bijective.1 u).1, rk_bot]
  have a := h p (Op.turnEmb u') (perm g)
  rw [(p.has n).turn u u', ← p.val_perm] at a
  grw [p.val.dist_le, Op.turnEmb_apply u, near.le] at a
  have b := rk_mono (show Op.turnEmb u' (X p ⊓ pre (value p.val θ) (Y p)) ≤ Op.turnEmb u' (X p) ⊓ Y p from fun w m => by
    obtain ⟨v, n, rfl⟩ := Op.mem_turn_graph.1 m
    exact ⟨(Op.apply_mem_turn u').2 n.1, mem_pre.1 n.2⟩)
  have e := (On.indep (On.image (o p) g) (o' p) d).rk_inf
  have f := (le_of_abs_le (abs_rk_sub_le (Op.turnEmb u' (X p) ⊓ Y p) (perm g (X p) ⊓ Y p))).trans (dist_inf_inf ..)
  simp only [Emb.rk_eq, dist_self] at b e f
  linarith

end Tame

variable [Complete L] (rich : k.Rich)
include rich

theorem exists_units (n : ℕ) : ∃ E : Fin (n + 1) → Fin (n + 1) → Op L, Hall.IsUnits E ∧ ∀ i j, k (E i j).graph ∧ ‖E i j‖ = 1 / (n + 1) := by
  have := rich_lin_of_rich rich
  obtain ⟨E, mul, sum⟩ := Rich.exists_matrix_units k.lin (Fin (n + 1))
  have u := Hall.IsUnits.map ⟨mul, sum⟩ (Op.mapHom k.incl.toHom)
  refine ⟨_, u, fun i j => ⟨by simp, ?_⟩⟩
  have le (i j a b) : ‖Op.mapHom k.incl.toHom (E i j)‖ ≤ ‖Op.mapHom k.incl.toHom (E a b)‖ := by
    simpa only [u.mul, ite_true] using Hall.IsRank.mid (Op.mapHom k.incl.toHom (E i a)) (Op.mapHom k.incl.toHom (E a b)) (Op.mapHom k.incl.toHom (E b j))
  have e := u.norm_corner (x := 1) (by simp) 0
  rw [mul_one, Hall.IsRank.one, Fintype.card_fin, Nat.cast_succ] at e
  rw [(le i j 0 0).antisymm (le ..), eq_div_iff (by positivity)]; linarith

theorem exists_rank (pos : 0 < δ) (le : δ ≤ 1) : ∃ e : Op L, k e.graph ∧ δ ≤ ‖e‖ ∧ ‖e‖ ≤ 2 * δ := by
  obtain ⟨E, -, h⟩ := exists_units rich ⌊δ⁻¹ - 1⌋₊
  have a := Nat.floor_le (sub_nonneg.2 ((one_le_inv₀ pos).2 le))
  have b := Nat.lt_floor_add_one (δ⁻¹ - 1)
  have c := mul_inv_cancel₀ pos.ne'
  refine ⟨_, (h 0 0).1, ?_⟩
  rw [(h 0 0).2, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [mul_nonneg pos.le ⌊δ⁻¹ - 1⌋₊.cast_nonneg]

variable {N : ∀ p : Point k, p.M.Sub (Unit ⊕ Unit)} {q B : Op L}

theorem exists_step (n : Tame F N) (mq : k q.graph) (mb : k B.graph) : ∃ r : Op L, k r.graph ∧ dist q r ≤ ‖B‖ ∧ ∀ p,
    2 * rk (kerAt (N p) (value p.val r)) ≤
      rk (kerAt (N p) (value p.val q)) + rk (kerAt (N p) (value p.val q) ⊓ pre (value p.val B) (imAt (N p) (value p.val q))) := by
  obtain ⟨S, c, o⟩ := n.exists_on
  obtain ⟨T, c', oq⟩ := GaussianFoundations.exists_on q.graph
  obtain ⟨U, c'', ob⟩ := GaussianFoundations.exists_on B.graph
  obtain ⟨E, u, h⟩ := exists_units rich 1
  obtain ⟨g, ot⟩ := exists_on_compl (c.union (c'.union c'')) (E 0 1).graph
  have mt := k.perm_mem g (h 0 1).1
  have sq : g • E 0 1 * g • E 0 1 = 0 := by simp [← smul_mul', u.mul]
  have half : ‖g • E 0 1‖ = 1 / 2 := by rw [← Op.rk_range, Op.range_smul, Emb.rk_eq, Op.rk_range, (h 0 1).2]; norm_num
  rw [← Op.graph_smul] at mt ot
  generalize g • E 0 1 = t at *
  refine ⟨q + t * B, (opsOf k.toClass).add_mem mq ((opsOf k.toClass).mul_mem mt mb), ?_, fun p => ?_⟩
  · change ‖-q + _‖ ≤ _; simpa using Op.rank_le_right t B
  rw [((p.has mq).add ((p.has mt).mul (p.has mb))).value_eq]
  refine kerAt_step (S := S ∪ (T ∪ U)) (On.mono (o p) (by grind)) (p.graph_value mq ▸ p.on_val (On.mono oq (by grind)))
    (p.graph_value mb ▸ p.on_val (On.mono ob (by grind))) (p.graph_value mt ▸ p.on_val ot) ?_ ((p.norm_value mt).trans half)
  rw [← ((p.has mt).mul (p.has mt)).value_eq, sq, has_zero.value_eq]

variable (le : k ≤ F) (s : k.Swaps F)
include le s

theorem exists_near (n : Tame F N) (one : ∀ p, rk (N p) ≤ 1) (pos : 0 < ε) : ∃ q : Op L, k q.graph ∧ ∀ p, rk (kerAt (N p) (value p.val q)) ≤ ε := by
  by_contra! bad
  have key (i : ℕ) : ∃ q : Op L, k q.graph ∧ ∀ p, rk (kerAt (N p) (value p.val q)) ≤ 1 - i * (ε ^ 2 / 4) := by
    induction i with
    | zero => exact ⟨0, (opsOf k.toClass).zero_mem, fun _ => by simpa using rk_le_one _⟩
    | succ i h =>
      obtain ⟨q, m, h⟩ := h
      obtain ⟨θ, m', i'⟩ := Tame.exists_swap (X := fun p => kerAt (N p) (value p.val q)) (Y := fun p => imAt (N p) (value p.val q)) s
        ((n.inf (.graph le m)).map _) ((n.sup (.graph le m)).comap _) (half_pos (pow_pos pos 2))
      obtain ⟨r, mr, -, step⟩ := exists_step rich n m m'
      obtain ⟨p₀, large⟩ := bad q m
      refine ⟨r, mr, fun p => ?_⟩
      have a := mul_le_mul_of_nonneg_left ((rk_kerAt_add (N p) (value p.val q)).trans (one p)) (rk_nonneg (kerAt (N p) (value p.val q)))
      have b := mul_nonneg (sub_nonneg.2 (h p)) (add_nonneg (sub_nonneg.2 (rk_le_one (kerAt (N p) (value p.val q)))) (by positivity : 0 ≤ i * (ε ^ 2 / 4)))
      push_cast
      linarith [step p, i' p, pow_le_pow_left₀ pos.le (large.le.trans (h p₀)) 2]
  obtain ⟨i, large⟩ := exists_lt_nsmul (by positivity : 0 < ε ^ 2 / 4) 1
  obtain ⟨q, -, h⟩ := key i
  rw [nsmul_eq_mul] at large
  linarith [(rk_nonneg _).trans (h (.generic k))]

theorem exists_general {X Y : ∀ p : Point k, p.M.Sub Unit} (x : Tame F X) (y : Tame F Y) (one : ∀ p, rk (X p) + rk (Y p) ≤ 1) (pos : 0 < ε) :
    ∃ q : Op L, k q.graph ∧ ∀ p, rk (X p ⊓ pre (value p.val q) (Y p)) ≤ ε :=
  (exists_near rich le s (x.prod y) (by simpa) pos).imp fun _ h => ⟨h.1, fun p => le_trans (rk_mono fun v m =>
    mem_kerAt.2 (mem_prod.2 ⟨m.1, mem_pre.1 m.2⟩)) (h.2 p)⟩

theorem exists_better (n : Tame F N) (one : ∀ p, rk (N p) ≤ 1) (pos : 0 < δ) (small : δ ≤ 1) (m : k q.graph) (h : ∀ p, rk (kerAt (N p) (value p.val q)) ≤ δ) :
    ∃ r : Op L, (k r.graph ∧ ∀ p, rk (kerAt (N p) (value p.val r)) ≤ δ * (3 / 4)) ∧ dist q r ≤ 2 * δ := by
  obtain ⟨e, me, lo, hi⟩ := exists_rank rich pos small
  let E (p) := kerAt (N p) (value p.val q)
  let I (p) := imAt (N p) (value p.val q)
  have te : Tame F E := (n.inf (.graph le m)).map _
  obtain ⟨a, ma, ha⟩ := exists_general (Y := fun p => (value p.val e).ker) rich le s te ((Tame.graph le me).comap _)
    (fun p => by rw [Op.rk_ker, p.norm_value me]; linarith [h p]) (div_pos pos four_pos)
  have mea : k (e * a).graph := (opsOf k.toClass).mul_mem me ma
  obtain ⟨c, mc, hc⟩ := exists_general (X := fun p => img (value p.val (e * a)) (E p)) (Y := I) rich le s (((Tame.graph le mea).inf (te.comap _)).map _)
    ((n.sup (.graph le m)).comap _) (fun p => by
      linarith [rk_img_add (value p.val (e * a)) (E p), rk_nonneg (E p ⊓ (value p.val (e * a)).ker), rk_kerAt_add (N p) (value p.val q), one p])
    (div_pos pos four_pos)
  obtain ⟨r, mr, near, step⟩ := exists_step (B := c * (e * a)) rich n m ((opsOf k.toClass).mul_mem mc mea)
  refine ⟨r, ⟨mr, fun p => ?_⟩, near.trans ((Op.rank_le_right ..).trans ((Op.rank_le_left ..).trans hi))⟩
  replace step := step p
  rw [((p.has mc).mul (p.has mea)).value_eq] at step
  set X := E p ⊓ pre (value p.val c * value p.val (e * a)) (I p)
  have u := rk_mono (show X ⊓ (value p.val (e * a)).ker ≤ E p ⊓ pre (value p.val a) (value p.val e).ker from fun v m =>
    ⟨m.1.1, mem_pre.2 (by simpa [((p.has me).mul (p.has ma)).value_eq] using Op.mem_ker.1 m.2)⟩)
  have v := rk_mono (show img (value p.val (e * a)) X ≤ img (value p.val (e * a)) (E p) ⊓ pre (value p.val c) (I p) from
    le_inf (img_mono inf_le_left) (img_le_iff.2 fun v m => mem_pre.2 (mem_pre.2 (by simpa using mem_pre.1 m.2))))
  linarith [rk_img_add (value p.val (e * a)) X, ha p, hc p, h p]

theorem exists_transverse {N : L.Sub (Unit ⊕ Unit)} (n : F N) (one : rk N ≤ 1) : ∃ q : Op L, k q.graph ∧ ∀ p : Point k, p.val N ⊓ p.val q.graph = ⊥ := by
  have : CompleteSpace (Op L) := Op.isUniformEmbedding_graph.completeSpace <| IsClosed.isComplete <| by
    simp only [Set.range, Op.exists_graph]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  let Good (i : ℕ) (q : Op L) := k q.graph ∧ ∀ p : Point k, rk (kerAt (p.val N) (value p.val q)) ≤ (3 / 4) ^ i
  have step (i q) (h : Good i q) : ∃ r, Good (i + 1) r ∧ dist q r ≤ 2 * (3 / 4) ^ i :=
    exists_better (δ := (3 / 4) ^ i) rich le s (.val n) (by simp [one]) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) h.1 h.2
  choose! next good near using step
  let q (i : ℕ) : Op L := i.rec 0 next
  have all (i) : Good i (q i) := i.rec ⟨(opsOf k.toClass).zero_mem, fun _ => by simpa using rk_le_one _⟩ fun i h => good i _ h
  obtain ⟨r, lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := q) (3 / 4) 2 (by norm_num) fun i => near i _ (all i))
  replace lim := (Op.continuous_graph.tendsto _).comp lim
  refine ⟨r, (k.closed _).mem_of_tendsto lim (.of_forall fun i => (all i).1), fun p => rk_eq_zero.1 (le_antisymm ?_ (rk_nonneg _))⟩
  exact le_of_tendsto_of_tendsto' (((by fun_prop : Continuous fun X => rk (p.val N ⊓ p.val X)).tendsto _).comp lim)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 3 / 4) (by norm_num) (by norm_num)) fun i => by
      simpa only [rk_kerAt, p.graph_value (all i).1] using! (all i).2 p

end FormsAsCovers.Bound.Base
