import Gln.GaussianModel.AllRanks.ShtukaLowerBound.AbsorptionEstimates

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι κ β γ δ : Type} [Finite ι] [Finite κ] [Fintype β] [Fintype γ] [Fintype δ] {X Y : Sys Ω}
  {f f' p : Ω.Map Unit Unit} {g : β → Ω.Map Unit Unit} {g' : γ → Ω.Map Unit Unit} {S : Set Site}

namespace Cost
variable (h : Cost k)

theorem comp_le {μ : Type} [Finite μ] (g : Ω.Map κ μ) (f : Ω.Map ι κ) : h (g.comp f).graph ≤ h g.graph + h f.graph := f.graph_comp g ▸ h.relComp_le ..

theorem ofMat (f : Mat ι κ) : h (Lin.Map.ofMat f : Ω.Map ι κ).graph = 0 := h.const (by simp [Lin.Map.graph_ofMat])

theorem add_le (f g : Ω.Map ι κ) : h (f + g).graph ≤ h f.graph + h g.graph := by
  rw [show f + g = (Lin.Map.ofMat (.fst + .snd)).comp ((f.prod g).comp (.ofMat (.pair 1 1))) by ext; simp]
  grw [h.comp_le, h.comp_le, h.ofMat, h.ofMat, Lin.Map.graph_prod, relProd, h.inf_le, h.comap_le, h.comap_le]; simp

theorem sum_le {α : Type*} (s : Finset α) (f : α → Ω.Map ι κ) : h (∑ a ∈ s, f a).graph ≤ ∑ a ∈ s, h (f a).graph :=
  Finset.le_sum_of_subadditive (fun f : Ω.Map ι κ => h f.graph) (by simpa using (h.ofMat (0 : Mat ι κ)).le) h.add_le s f

end Cost

def rels (g : β → Ω.Map Unit Unit) : Ω.Sub β := Lin.Map.ker (∑ b, (g b).comp (.ofMat (.pull fun _ => b)))

omit [Tensor Ω] in
@[simp] theorem mem_rels {x} : x ∈ rels g ↔ ∑ b, g b (fun _ => x b) = 0 := by simp [rels]

omit [Tensor Ω] in
theorem rels_unit (f : Ω.Map Unit Unit) : rels (fun _ : Unit => f) = f.ker := by ext; simp

omit [Tensor Ω] in
theorem rels_unit_mul (a : Auto Ω) : (rels fun b => a.1 * g b) = rels g := by
  ext; simp [← map_sum, map_eq_zero_iff _ (Auto.bijective a).1]

theorem Cost.rels_le (h : Cost k) (C : γ → β → Ω.Map Unit Unit) (e : ∀ c, g' c = ∑ b, g b * C c b) : h (rels g') ≤ h (rels g) + ∑ c, ∑ b, h (C c b).graph := by
  classical
  let i (b : β) : Mat Unit β := .of fun x a => if a = b then x () else 0
  have : rels g' = Lin.Map.preimage (∑ c, ∑ b, (Lin.Map.ofMat (i b)).comp ((C c b).comp (.ofMat (.pull fun _ => c)))) (rels g) := by
    ext x
    simp only [mem_rels, e, Lin.Map.sum_apply, Lin.Map.mul_apply, Lin.Map.mem_preimage]
    rw [Finset.sum_comm]; simp only [← map_sum]
    congr! 3; ext; simp [i]
  grw [this, Lin.Map.preimage, h.relPreimage_le, h.sum_le, add_comm]
  gcongr; grw [h.sum_le]; gcongr
  grw [h.comp_le, h.comp_le, h.ofMat, h.ofMat]; simp

def Generates (k : SubField Ω) (g : β → Ω.Map Unit Unit) (g' : γ → Ω.Map Unit Unit) : Prop :=
  ∃ C : γ → β → Ω.Map Unit Unit, (∀ c b, k (C c b).graph) ∧ ∀ c, g' c = ∑ b, g b * C c b

theorem Generates.cost_rels_le_of_generates (s : Generates k g g') (h : Cost k) : h (rels g') ≤ h (rels g) := by
  obtain ⟨C, m, e⟩ := s; simpa [fun c b => h.const (m c b)] using h.rels_le C e

theorem Cost.rels_comp (h : Cost k) (π : γ → β) (e : γ → Ω.Map Unit Unit) : h (rels fun c => g (π c) * e c) ≤ h (rels g) + ∑ c, h (e c).graph := by
  classical
  have z : h (0 : Ω.Map Unit Unit).graph = 0 := by simpa using h.ofMat (0 : Mat Unit Unit)
  simpa [apply_ite (fun f : Ω.Map Unit Unit => h f.graph), z] using
    h.rels_le (g := g) (g' := fun c => g (π c) * e c) (fun c b => if b = π c then e c else 0) (by simp)

theorem Cost.rels_sub (h : Cost k) (π : γ → β) : h (rels fun c => g (π c)) ≤ h (rels g) := by
  simpa [show h (1 : Ω.Map Unit Unit).graph = 0 by simpa using h.ofMat (1 : Mat Unit Unit)] using h.rels_comp (g := g) π 1

theorem Cost.rels_pair (h : Cost k) (a b : Auto Ω) : h (rels (Sum.elim (fun _ : Unit => b.1) fun _ : Unit => a.1)) = h (a⁻¹ * b).1.graph := by
  rw [← rels_unit_mul a⁻¹]
  have e (v) : a⁻¹.1 (a.1 v) = v := DFunLike.congr_fun a.inv_mul v
  apply le_antisymm <;> refine le_of_eq_of_le (congrArg (fun X => h X) ?_) (h.comap_le (.pair .fst (-.snd)) _) <;> ext <;>
    simp [Lin.Map.mem_graph, funext_iff, add_eq_zero_iff_eq_neg, e]

theorem Cost.ratio_le (h : Cost k) (g : β → Auto Ω) (a b) : h ((g a)⁻¹ * g b).1.graph ≤ h (rels fun b => (g b).1) := by
  rw [← h.rels_pair]; convert h.rels_sub (g := fun b => (g b).1) (Sum.elim (fun _ : Unit => b) fun _ : Unit => a) with c; cases c <;> rfl

theorem rels_mul (i : ∀ b, Indep (g b).graph p.graph) : (rels fun b => g b * p) = rels g ⊔ p.ker.pow β := by
  have j : Indep (∑ b, (g b).comp (.ofMat (.pull fun _ => b)) : Ω.Map β Unit).graph p.graph :=
    Class.HasMap.sum (P := Apart p.graph) fun b _ => Class.HasMap.comp (i b) (.ofMat _)
  have e (x : β → Ω.M) : ∑ b, (g b * p) (fun _ => x b) = p (∑ b, g b fun _ => x b) := by simp only [(commute_of_indep (i _)).eq, map_sum, Lin.Map.mul_apply]
  refine le_antisymm (fun x m => ?_) (sup_le (fun x m => by rw [mem_rels, e, mem_rels.1 m, map_zero]) fun x m => by simp_all)
  have j : Indep _ p.ker := Indep.symm ((Apart _).relPreimage j.symm (Class.bot _))
  obtain ⟨y, q⟩ := mem_map_snd.1 ((map_inf_pow j .snd).ge ⟨mem_map_snd.2 ⟨x, Lin.Map.rel_graph.2 rfl⟩, by
    rw [mem_rels, e] at m; simpa [pow_unit] using m⟩)
  exact mem_sup.2 ⟨x - y, by rw [rels, Lin.Map.mem_preimage, map_sub, Lin.Map.rel_graph.1 (rel_inf.1 q).1]; simp, y,
    mem_pow.2 fun b => mem_pow.1 q.2 (.inl b), by simp⟩

theorem ker_mul (i : Indep f.graph p.graph) : (f * p).ker = f.ker ⊔ p.ker := by simpa only [rels_unit, pow_unit] using rels_mul fun _ : Unit => i

def Spans (k : SubField Ω) (X : Sys Ω) (g : β → Ω.Map Unit Unit) : Prop := ∃ (f p : Ω.Map Unit Unit) (e e' : β → Ω.Map Unit Unit),
  k p.graph ∧ p.ker ≠ ⊤ ∧ sys ⊤ f.ker = X ∧ f = ∑ b, g b * p * e b ∧ ∀ b, Indep (g b).graph p.graph ∧ k (e b).graph ∧ k (e' b).graph ∧ g b * p = f * e' b

theorem spans_one : Spans k 1 fun _ : Unit => 1 :=
  have o := Auto.one_mem k.toClass
  ⟨1, 1, 1, 1, o, fun e => by simpa [rk_bot] using congrArg rk e, by simp [Sys.one_def], by simp, fun _ => ⟨Auto.one_mem (Apart _), o, o, rfl⟩⟩

theorem spans_pack {Φ : Ω.Sub (β ⊕ Unit)} [Complete Ω] (r : k.Rich) (h : IsPacking Φ) (m : k Φ) (i : ∀ b, Indep (g b).graph Φ) :
    Spans k (sys ⊤ (pack Φ (rels g))) g := by
  classical
  obtain ⟨S, og, o⟩ := Indep.exists_common (Y := fun _ : Unit => Φ) fun b _ => i b
  obtain ⟨T, sub, c, og⟩ := On.exists_countable_family og
  have o := On.mono (o ()) (Set.compl_subset_compl.2 sub)
  let u : Ω.Map Unit β := .ofGraph Φ.relSymm (eq_top_iff.2 fun y _ => mem_map_fst.2 ((h.packs.target y).imp fun _ => rel_relSymm.2))
    (eq_bot_iff.2 fun x e => (h.packs.zero_iff (y := 0) (by simpa [relSymm, Pi.zero_def] using e)).2 rfl)
  have rel {x y} : Φ.Rel x y ↔ u y = x := by rw [← Lin.Map.rel_graph, Lin.Map.graph_ofGraph, rel_relSymm]
  obtain ⟨E, ke, oe, co⟩ := r.exists_isCompl_off (le_baseConstantPart (k.packBase m)) c (Class.packBase _ o)
  let p := projAlong co
  have base {x} : x ∈ (packBase Φ).pow β ↔ ∃ y, u y = x := by rw [← h.packs.source]; simp only [← rel]; rfl
  let w (b : β) : Ω.Map Unit β := (Lin.Map.ofMat (.of fun x a => if a = b then x () else 0)).comp p
  let e' (b : β) : Ω.Map Unit Unit := .ofGraph (Φ.relComp (w b).graph)
    (eq_top_iff.2 fun x _ => mem_map_fst.2 <| by
      obtain ⟨y, e⟩ := (base (x := w b x)).1 (mem_pow.2 fun a => by by_cases e : a = b <;> simp [w, e]; exact projAlong_mem co x)
      exact ⟨y, by simp [rel, e]⟩)
    (eq_bot_iff.2 fun y e => (h.packs.zero_iff (x := 0) (by
      have e : (Φ.relComp (w b).graph).Rel 0 y := by simpa [Lin.Sub.Rel, -rel_relComp] using e
      simp at e; exact e)).1 rfl)
  have ue (b x) : u (e' b x) = w b x := by
    have := (Lin.Map.rel_graph (f := e' b) (x := x)).2 rfl
    rw [Lin.Map.graph_ofGraph] at this; simpa [rel] using this
  let e (b : β) : Ω.Map Unit Unit := (Lin.Map.ofMat (.pull fun _ => b)).comp u
  have kp : k p.graph := hasMap_projAlong co (k.packBase m) ke
  refine ⟨∑ b, g b * e b, p, e, e', kp, fun z => h.base_ne_bot (eq_bot_iff.2 fun x q => ?_), congrArg _ (h.packs.pack_eq fun x y q => ?_).symm, ?_, fun b =>
    ⟨On.indep_compl (og b) (hasMap_projAlong co (Class.packBase _ o) oe), ?_, ?_, ?_⟩⟩
  · exact co.inf_eq_bot.le ⟨q, by simpa [p] using z.ge (mem_top (x := x))⟩
  · simp [e, rel.1 q]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc]; congr 1; ext1 y
    simpa [e] using ((projAlong_eq_self co).2 (mem_pow.1 (base.2 ⟨y, rfl⟩) b)).symm
  · exact Class.HasMap.comp (.ofMat _) (by rw [Class.HasMap, Lin.Map.graph_ofGraph]; exact k.relSymm m)
  · rw [Lin.Map.graph_ofGraph]; exact k.relComp m (Class.HasMap.comp (.ofMat _) kp)
  · ext1 x
    rw [Lin.Map.mul_apply _ (∑ b, _), Lin.Map.sum_apply, Fintype.sum_eq_single b fun a n => by simp [e, ue, w, n]]
    simp [e, ue, w]

theorem exists_spans [Complete Ω] [Nonempty β] (r : k.Rich) (g : β → Ω.Map Unit Unit) : ∃ X, Spans k X g :=
  let ⟨_, c, o⟩ := exists_on_family fun b => (g b).graph
  let ⟨_, p, m, i⟩ := exists_packing r β c
  ⟨_, spans_pack r p m fun b => On.indep_compl (o b) i⟩

namespace Spans
variable (s : Spans k X g)
include s

theorem reindex (π : γ ≃ β) : Spans k X fun c => g (π c) :=
  let ⟨f, p, e, e', a, b, c, d, h⟩ := s; ⟨f, p, e ∘ π, e' ∘ π, a, b, c, d.trans (π.sum_comp _).symm, fun _ => h _⟩

protected theorem mul (t : Spans k Y g') : ∃ σ, (∀ b c, Indep (g b).graph (perm σ (g' c).graph)) ∧
    Spans k (X * Y) fun b : β × γ => g b.1 * (perm σ).onMap (g' b.2) := by
  obtain ⟨f, p, e, e', kp, z, rfl, sum, h⟩ := s
  obtain ⟨f', p', d, d', kp', z', rfl, sum', h'⟩ := t
  have all {β : Type} [Fintype β] (f p : Ω.Map Unit Unit) (g e e' : β → Ω.Map Unit Unit) := Site.exists_large ((eventually_on f.graph).and ((eventually_on p.graph).and
    (eventually_all.2 fun b => (eventually_on (g b).graph).and ((eventually_on (e b).graph).and (eventually_on (e' b).graph)))))
  obtain ⟨S, c, of, op, o⟩ := all f p g e e'
  obtain ⟨T, c', of', op', o'⟩ := all f' p' g' d d'
  obtain ⟨σ, dis⟩ := Site.exists_disjoint c' c
  let φ := (perm (L := Ω) σ).toHom.onEnd Unit
  have gr (a) : (φ a).graph = perm σ a.graph := (perm σ).toHom.map_graph.symm
  have ind {a b : Ω.Map Unit Unit} (x : On S a.graph) (y : On T b.graph) : Indep a.graph (φ b).graph := gr b ▸ On.indep x (On.image y σ) dis
  have swap {a b : Ω.Map Unit Unit} (x : On S a.graph) (y : On T b.graph) := (commute_of_indep (ind x y)).symm.mul_mul_mul_comm
  have const {a b : Ω.Map Unit Unit} (x : k a.graph) (y : k b.graph) : k (a * φ b).graph := Class.HasMap.comp x (by rw [Class.HasMap, gr]; exact k.perm_mem σ y)
  have ker (a) : (φ a).ker = perm σ a.ker := by simp only [Lin.Map.preimage, gr, Hom.map_relPreimage, Lax.map_bot]
  refine ⟨σ, fun b c => gr _ ▸ ind (o b).1 (o' c).1, f * φ f', p * φ p', fun b => e b.1 * φ (d b.2), fun b => e' b.1 * φ (d' b.2), const kp kp', ?_, ?_, ?_,
    fun ⟨b, c⟩ => ⟨?_, const (h b).2.1 (h' c).2.1, const (h b).2.2.1 (h' c).2.2.1, ?_⟩⟩
  · intro x
    have i : Indep p.ker (perm σ p'.ker) := On.indep (Class.relPreimage _ op (Class.bot _)) (On.image (Class.relPreimage _ op' (Class.bot _)) σ) dis
    have x := congrArg rk x
    have a := rk_strictMono z.lt_top
    have b := rk_strictMono z'.lt_top
    rw [ker_mul (ind op op'), ker, i.rk_sup, Emb.rk_eq] at x
    simp only [rk_top, Nat.card_unique, Nat.cast_one] at x a b; nlinarith
  · rw [ker_mul (ind of of'), ker, ← sys_perm σ ⊤ f'.ker, Lax.map_top, sys_mul_of_disjoint (A := f.ker) (A' := perm σ f'.ker) dis (Class.top _) (Class.relPreimage _ of (Class.bot _)) (Class.top _)
      (On.image (Class.relPreimage _ of' (Class.bot _)) σ), inf_idem]
  · conv_lhs => rw [sum, sum', map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun b _ => ?_
    change _ = g b.1 * φ (g' b.2) * _ * _
    rw [swap op (o' _).1, ← map_mul, swap (b := g' b.2 * p') (o _).2.1 (Class.HasMap.comp (o' _).1 op'), ← map_mul]
  · have j : Indep (φ (g' c)).graph (φ p').graph := by rw [gr, gr]; exact (h' c).1.perm σ
    exact Class.HasMap.comp (P := Apart _) (Indep.symm (Class.HasMap.comp (P := Apart _) (h b).1.symm (ind (o b).1 op').symm))
      (Indep.symm (Class.HasMap.comp (P := Apart _) (ind op (o' c).1) j.symm))
  · change g b * φ (g' c) * _ = _
    rw [swap op (o' _).1, swap (o _).2.2 of', ← map_mul, ← map_mul, (h b).2.2.2, (h' c).2.2.2]

variable [Complete Ω]

theorem cost_over_top_and_sys_eq_rels (r : k.Rich) {b} (u : IsUnit (g b)) : X.Over k ⊤ ∧ ∀ h : Cost k, h.sys X = h (rels g) := by
  obtain ⟨f, p, e, e', kp, z, rfl, sum, m⟩ := s
  have pos : 0 < 1 - rk p.ker := by simpa using rk_strictMono z.lt_top
  have c (b) := (commute_of_indep (m b).1).eq
  have le {a b c : Ω.Map Unit Unit} (h : a = b * c) : a.range ≤ b.range := by
    rw [h, Lin.Map.mul_eq_comp, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top
  have same : f.range = p.range := le_antisymm (le (c := ∑ b, g b * e b) (by simp only [sum, c, mul_assoc, Finset.mul_sum]))
    (le (c := e' b * u.unit⁻¹.1) (by rw [← mul_assoc, ← (m b).2.2.2, c, mul_assoc, u.mul_val_inv, mul_one]))
  have rank : exc ⊤ f.ker = 1 - rk p.ker := by
    rw [excess_top_eq_card_sub_rk, Nat.card_unique, Nat.cast_one]; linarith [f.rk_ker_add_range, p.rk_ker_add_range, congrArg rk same]
  refine ⟨Sys.over_sys.2 ⟨k.top, trivial, rank ▸ pos⟩, fun h => ?_⟩
  have x : h (rels fun _ : Unit => f) = h (rels fun b => g b * p) := le_antisymm (Generates.cost_rels_le_of_generates ⟨fun _ => e, fun _ b => (m b).2.1, fun _ => sum⟩ h)
    (Generates.cost_rels_le_of_generates ⟨fun b _ => e' b, fun b _ => (m b).2.2.1, fun b => by simpa using (m b).2.2.2⟩ h)
  have kk : k p.ker := k.relPreimage kp k.bot
  have i : Indep (rels g) p.ker := Indep.symm <| (Apart _).relPreimage (Indep.symm <| (Apart _).relPreimage
    (Class.HasMap.sum (P := Apart p.graph) fun b _ => Class.HasMap.comp (m b).1 (.ofMat _)) (Class.bot _)) (Class.bot _)
  rw [rels_unit, rels_mul fun b => (m b).1] at x
  rw [Cost.sys_sys, top_inf_eq, rank, div_eq_iff pos.ne', x, mul_comm]
  refine (h.sup_pow_le r kk i).antisymm ?_
  obtain ⟨E, ke, j, co⟩ := exists_compl_indep r kk i
  have a := rk_sup_add_inf p.ker E
  simp only [co.sup_eq_top, co.inf_eq_bot, rk_bot, rk_top, Nat.card_unique, Nat.cast_one] at a
  grw [show 1 - rk p.ker = rk E by linarith, ← h.inf_pow r ke j, inf_pow_of_isCompl i j co, h.inf_le, h.const (k.pow ke), add_zero]

end Spans

variable (k) in
@[irreducible] def pairSys (x : InvertibleMatrixClass Ω) : Sys Ω := Classical.epsilon fun X => Spans k X (fun b : Fin 2 => (x.rep ^ b.1).1) ∧ X.size ≤ 2 * X.rank

variable [Complete Ω] (r : k.Rich) (x : InvertibleMatrixClass Ω)
include r

theorem pairSys_spec : Spans k (pairSys k x) (fun b : Fin 2 => (x.rep ^ b.1).1) ∧ (pairSys k x).size ≤ 2 * (pairSys k x).rank := by
  obtain ⟨S, c, o⟩ := exists_on_family fun b : Fin 2 => (x.rep ^ b.1).1.graph
  obtain ⟨Φ, p, m, i⟩ := exists_packing r (Fin 2) c
  have j : On S (rels fun b : Fin 2 => (x.rep ^ b.1).1) := Class.relPreimage _ (Class.HasMap.sum fun b _ => Class.HasMap.comp (o b) (.ofMat _)) (Class.bot _)
  have e := p.excess_pack_eq_div_card Indep.top_left (On.indep_compl j i)
  unfold pairSys
  refine Classical.epsilon_spec (p := fun X : Sys Ω => Spans k X _ ∧ X.size ≤ 2 * X.rank) ⟨_, spans_pack r p m fun b => On.indep_compl (o b) i, ?_⟩
  rw [p.packs.pack_top] at e
  rw [Sys.rank_sys, e, excess_top_eq_card_sub_rk, rels, Lin.Map.rk_preimage, (Lin.Map.surjective_iff _).1 fun y => ⟨![y (), 0], by simp⟩]
  simp

theorem spans_pairSys : Spans k (pairSys k x) fun b : Fin 2 => (x.rep ^ b.1).1 := (pairSys_spec r x).1

theorem over_pairSys : (pairSys k x).Over k ⊤ := ((spans_pairSys r x).cost_over_top_and_sys_eq_rels r (b := 0) (Units.isUnit _)).1

theorem Spans.cost_sys_eq_graph_of_spans_pair {a : Auto Ω} (s : Spans k X fun b : Fin 2 => (a ^ b.1).1) (h : Cost k) : h.sys X = h a.1.graph := by
  have := ((s.reindex (.ofBijective (Sum.elim (fun _ : Unit => 1) fun _ : Unit => 0) (by decide))).cost_over_top_and_sys_eq_rels r (b := .inl ()) (Units.isUnit _)).2 h
  rw [this, ← one_mul a, ← inv_one, ← h.rels_pair]
  congr! with b; cases b <;> simp

theorem cost_sys_pairSys_eq_graph (h : Cost k) : h.sys (pairSys k x) = h x.graph := (spans_pairSys r x).cost_sys_eq_graph_of_spans_pair r h

end Grand.Lower
