import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Maps
import Gln.GaussianModel.AllRanks.Twisted.Lang.TensorPowers

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Mirror Function
noncomputable section

variable {Ω : Lin} [Tensor Ω] {ι I : Type} [Finite ι] {k : SubField Ω} {S T A : Set Site} {N E X : Ω.Sub Unit} {R : Ω.Sub (Unit ⊕ Unit)} {δ ε : ℝ}
  (c : Cancel S ⊥ N) {φ φ' ω : Ω.Map Unit Unit} {x y : Unit → Ω.M} {a : Auto Ω}

omit [Tensor Ω] in
theorem mem_of_pi [Finite I] {P : Class Ω} {X : I → Ω.Sub ι} (h : P (.pi X)) (i) : P (X i) := by
  classical
  convert P.map (f := .pull (i, ·)) h
  refine le_antisymm (fun x m => mem_map.2 ⟨fun p => if p.1 = i then x p.2 else 0, mem_pi.2 fun j => ?_, by simp⟩) (map_le_iff.2 fun x m => by simpa using mem_pi.1 m i)
  by_cases e : j = i <;> simp [e, m]

def coord (a : Fin c.n) : Ω.Map Unit Unit := (Lin.Map.ofMat (.pull fun _ => a)).comp c.ψ

theorem coord_apply (a) : coord c a x = fun _ => c.ψ x a := by simp [coord]
theorem coord_mem (a x) : coord c a x ∈ N ⊓ c.Q := coord_apply c a ▸ mem_pow.1 ((range_cancel c).le (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)) a
theorem coord_inj : (∀ a, coord c a x = coord c a y) ↔ x = y := by rw [← (injective_cancel c).eq_iff]; simp [coord_apply, funext_iff]
theorem mem_down_unit : x ∈ c.down X ↔ ∀ a, coord c a x ∈ X := by simp [c.mem_down, coord_apply]

theorem rel_down : (c.down R).Rel x y ↔ ∀ a, R.Rel (coord c a x) (coord c a y) := by
  simp only [Lin.Sub.Rel, c.mem_down, pow_bot, sup_bot_eq, coord_apply]
  congr! 2; ext (_ | _) <;> rfl

theorem exists_coord {x : Fin c.n → Unit → Ω.M} (h : ∀ a, x a ∈ N ⊓ c.Q) : ∃ y, ∀ a, coord c a y = x a :=
  (Lin.Map.mem_image.1 ((range_cancel c).ge ((mem_pow (x := (x · ()))).2 h))).imp fun y e a => by rw [coord_apply, e.2]

def Gives (φ φ' : Ω.Map Unit Unit) : Prop := ∀ a x, coord c a (φ' x) = φ (coord c a x)

theorem exists_gives (o : On c.newᶜ φ.graph) (h : ∀ x ∈ N, φ x ∈ N) : ∃ φ', Gives c φ φ' := by
  choose f e using fun x => exists_coord c (x := fun a => φ (coord c a x)) fun a =>
    ⟨h _ (coord_mem c a x).1, mem_pow.1 (apply_mem_pow (On.indep_compl c.on_Q o).symm (mem_pow.2 fun _ => (coord_mem c a x).2)) ()⟩
  exact ⟨⟨f, c.down φ.graph, by simp [rel_down, ← e, coord_inj]⟩, fun a x => e x a⟩

variable {c} in
theorem Gives.graph_eq (h : Gives c φ φ') : φ'.graph = c.down φ.graph := rel_ext (by simp [rel_down, ← h _ _, coord_inj])

variable {c} in
theorem Gives.rk_ker (h : Gives c φ φ') (o : On c.newᶜ φ.graph) : rk φ'.ker = rk (φ.ker ⊓ N) / rk N := by
  rw [show φ'.ker = c.down φ.ker by ext x; simpa [mem_down_unit, h _ _] using (coord_inj c (x := φ' x) (y := 0)).symm, c.rk_down (by sites)]
  simp

theorem down_cross_le {X Y B B' : Ω.Sub Unit} (x : On c.newᶜ X) (y : On c.newᶜ Y) (b : On c.newᶜ B) (b' : On c.newᶜ B') :
    c.down (cross (X ⊓ N) Y B B') ≤ cross (c.down X) (c.down Y) (c.down B) (c.down B') := rel_le_iff.2 fun u w h => by
  have o := c.off_new c.on_top
  let Z : Ω.Sub ((Unit ⊕ Unit) ⊕ Unit) := (X ⊓ N).comap .snd ⊓ B'.comap (.comp .fst .fst - .snd) ⊓ B.comap (.snd - .comp .snd .fst)
  simp only [rel_down, cross, rel_relComp, rel_congruence_iff] at h ⊢
  have this a : ∃ z ∈ N ⊓ c.Q, z ∈ X ∧ coord c a u - z ∈ B' ∧ z - coord c a w ∈ B := by
    have e z : Z.Rel (Sum.elim (coord c a u) (coord c a w)) z ↔ (z ∈ X ⊓ N ∧ coord c a u - z ∈ B') ∧ z - coord c a w ∈ B := by simp [Z, Lin.Sub.Rel]
    obtain ⟨z, p, q⟩ := h a
    obtain ⟨z, r, s⟩ := mem_map_fst.1 ((map_inf_pow (X := Z) (On.indep_compl c.on_Q (by unfold Z; sites)).symm .fst).ge
      (mem_inf.2 ⟨mem_map_fst.2 ⟨z, (e z).2 ⟨⟨p.1.2, p.2⟩, q.2⟩⟩, mem_pow.2 (Sum.rec (fun _ => (coord_mem c a u).2) fun _ => (coord_mem c a w).2)⟩))
    replace r := (e z).1 r
    exact ⟨z, ⟨r.1.1.2, mem_pow.1 s (.inr ())⟩, r.1.1.1, r.1.2, r.2⟩
  choose z m e using this
  obtain ⟨z, f⟩ := exists_coord c m
  choose _ p q using h
  exact ⟨z, by simp [mem_down_unit, f, e, (p _).1.1, (q _).1.2]⟩

theorem exists_cancel_of {ψ : Ω.Map Unit ι} {Q : Ω.Sub Unit} (cA : A.Countable) (d : Disjoint S A) (oN : On S N) (oQ : On A Q) (o : On (S ∪ A) ψ.graph)
    (i : Injective ψ) (r : ψ.range = (N ⊓ Q).pow ι) (m : k ψ.graph) (q : k Q) :
    ∃ c : Cancel S ⊥ N, c.new = A ∧ c.In k.toClass ∧ ∃ e : Fin c.n ≃ ι, ∀ a x, coord c a x = fun _ => ψ x (e a) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨⟨n, .comp (.ofMat (.pull e.symm)) ψ, Q, A, cA, d, bot_le, Class.bot _, oN, oQ, Class.HasMap.comp (.ofMat _) o, ?_, ?_⟩, rfl,
    ⟨Class.HasMap.comp (.ofMat _) m, q⟩, e.symm, by simp [coord_apply]⟩
  · ext x; simp [← map_eq_zero_iff ψ i (x := x)]; simp [funext_iff, e.symm.surjective.forall]
  · rw [Lin.Map.range, Lin.Map.image_comp, ← Lin.Map.range, r, Lin.Map.image_ofMat, ← reindex_eq_map]
    ext x; simp [e.surjective.forall]

variable [Complete Ω] (r : k.Rich) (m : c.In k.toClass)
include r m

theorem exists_twice (cS : S.Countable) (cT : T.Countable) (j : Disjoint (S ∪ c.new) T) (kE : k E) (oE : On T E) (z : E ≠ ⊥) (kω : k ω.graph) (oω : On T ω.graph)
    (i : ∀ x ∈ E, ω x = 0 → x = 0) : ∃ (d : Cancel T ⊥ (ω.image E)) (e : Cancel (S ∪ T) ⊥ (N ⊓ E)), d.In k.toClass ∧ e.In k.toClass ∧ Disjoint d.new (S ∪ c.new) ∧
      ∀ (R : Ω.Sub _) x y, (∀ a, R.Rel (ω (coord e a x)) (ω (coord e a y))) → (d.down (c.down R)).Rel x y := by
  obtain ⟨b, n, f⟩ := r.exists_cancel (E' := ⊥) (Class.bot _) kE z.bot_lt cT (Class.bot _) oE (cS.union c.countable)
  have := b.on_Q; have := c.on_Q; have := b.on_ψ; have := c.on_ψ
  have rg {κ : Type} [Finite κ] (g : Ω.Map Unit κ) : ((g.right (Fin b.n)).comp (.comp (.ofMat (.pull Prod.fst)) b.ψ)).range = (g.image (E ⊓ b.Q)).right _ := by
    rw [← Lin.Map.image_right, Lin.Map.range, Lin.Map.image_comp, Lin.Map.image_comp, ← Lin.Map.range, range_cancel, Lin.Map.image_ofMat]
    exact congrArg _ ((reindex_eq_map (Equiv.prodPUnit _).symm _).symm.trans (by ext; simp [forall_and, Unique.forall_iff]))
  have has {κ : Type} [Finite κ] {g : Ω.Map Unit κ} {P : Class Ω} (h : P g.graph) (k : P b.ψ.graph) :
    P ((g.right (Fin b.n)).comp (.comp (.ofMat (.pull Prod.fst)) b.ψ)).graph := Class.HasMap.comp (.right h) (.comp (.ofMat _) k)
  obtain ⟨d, nd, md, s, es⟩ := exists_cancel_of (N := ω.image E) b.countable b.disjoint (by sites) b.on_Q (has (On.inl oω) b.on_ψ)
    ((injective_iff_map_eq_zero _).2 fun x h => (coord_inj b).1 fun a => (i _ (coord_mem b a x).1 (funext fun u => by
      simpa [coord_apply] using congr($h (a, u)))).trans (map_zero _).symm) (by
      have := map_inf_pow (X := E.comap .fst ⊓ ω.graph) (Q := b.Q) (by sites) .snd
      rw [rg, show ω.image (E ⊓ b.Q) = ω.image E ⊓ b.Q from le_antisymm (le_inf (ω.image_mono inf_le_left) (by
        grw [inf_le_right, ← pow_unit b.Q, image_pow (by sites), inf_le_right])) fun y h => by
          obtain ⟨x, p, q⟩ := mem_map_snd.1 (this.ge (mem_inf.2 ⟨h.1, mem_pow.2 fun _ => h.2⟩))
          exact Lin.Map.mem_image.2 ⟨x, ⟨rel_comap_fst.1 p.1, mem_pow.1 q (.inl ())⟩, Lin.Map.rel_graph.1 p.2⟩]
      ext; simp [Unique.forall_iff]) (has kω n.1) n.2
  obtain ⟨e, -, me, t, et⟩ := exists_cancel_of (S := S ∪ T) (N := N ⊓ E) (Q := c.Q ⊓ b.Q) (c.countable.union b.countable) (by sites) (by sites) (by sites)
    (has (g := c.ψ) (by sites) (by sites)) (fun x y h => (coord_inj b).1 fun a => injective_cancel c (funext fun u => by
      simpa [coord_apply] using congr($h (a, u)))) (by
      rw [rg, ← pow_unit (E ⊓ b.Q), image_pow (by sites), range_cancel]; ext; simp; grind) (has m.1 n.1) (Class.inf _ m.2 n.2)
  refine ⟨d, e, md, me, nd ▸ f, fun R x y h => (rel_down d).2 fun a => (rel_down c).2 fun u => ?_⟩
  have this x : coord c u (coord d a x) = ω (coord e (t.symm ((s a).1, u)) x) := by
    rw [es, et]
    simpa [coord_apply] using congr($((commute_of_indep (On.indep (Class.HasMap.comp (.ofMat (.pull fun _ : Unit => u)) c.on_ψ) oω j)).eq) (coord b (s a).1 x))
  simpa only [this] using h _

theorem presents_of_exc_graph_le (o : On c.newᶜ R) (h : exc a.1.graph (c.down R) ≤ δ) (l : rk R ≤ (1 + ε) * rk N) : Presents k (2 * δ + ε) R a := by
  obtain ⟨T, s, cT, oT⟩ := exists_sites_in o
  obtain ⟨T', s', cT', oT'⟩ := exists_sites_in (c.off_new c.on_top)
  obtain ⟨A, cA, oA, oA'⟩ := Site.exists_large ((eventually_on a.1.graph).and (eventually_on (c.down R)))
  obtain ⟨u, Q, mu, q, e, oQ, f⟩ := exists_up c r m (cT.union cT') (by sites) (On.inr oT') cA
  have i := On.indep_compl oA oQ
  refine ⟨u⁻¹, Q, Auto.inv_mem mu, q, fun z => by simpa [← e, z] using c.pos, i, ?_⟩
  have : c.down R ⊓ Q.pow _ ≤ u⁻¹ • R := by rw [← inv_smul_smul u (c.down R ⊓ _), f (On.inl oT)]; gcongr; exact inf_le_left
  rw [dist_comm, dist_eq_two_mul_excess, Auto.rk_smul]
  grw [← this, excess_inf_pow₃ i (On.indep_compl oA' oQ), rk_inf_pow i, h, l, e]
  exacts [by simp; linarith, rk_nonneg _]

omit r m [Complete Ω] in
theorem Presents.perm (h : Presents k δ R a) (g) : Presents k δ (perm g R) (Auto.copy g a) := by
  obtain ⟨τ, Q, t, q, z, i, d⟩ := h
  refine ⟨Auto.copy g τ, GaussianFoundations.perm g Q, Auto.graph_copy g τ ▸ k.perm_mem g t, k.perm_mem g q, by simpa [← rk_eq_zero] using z, Auto.graph_copy g a ▸ i.perm g, ?_⟩
  rw [Auto.graph_copy, Auto.copy, ← Auto.hom_smul, ← (GaussianFoundations.perm g).map_pow, ← Hom.map_inf]
  exact ((GaussianFoundations.perm g).dist_eq ..).trans_le (by simpa using d)

omit r m in
theorem exists_presents_mix [IsRich Ω] [Fintype I] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {𝒜 l σ s t}
    (m : c.In v.const.toClass) (p : HasPow v 𝒜 l σ s t) {R : I → Ω.Sub (Unit ⊕ Unit)} (o : ∀ i, On c.newᶜ (R i)) (le : ∀ i, rk (R i) ≤ (1 + ε) * rk N)
    (h : ∀ i, ∃ a ∈ 𝒜, v.field a.1.graph ∧ exc a.1.graph (c.down (R i)) ≤ δ) {Q : Partition Ω I} (q : Q.In v.const.toClass) (off : ∀ i, Q.Off (R i)) :
    ∃ a : Auto Ω, v.field a.1.graph ∧ Presents v.const (2 * δ + ε) (Q.mix R) a ∧ HasDiv v v.base σ (matrixClass a ^ l).graph s t := by
  choose b mb fb h using h
  obtain ⟨A, cA, oψ, ob⟩ := Site.exists_large ((eventually_on c.ψ.graph).and (Filter.eventually_all.2 fun i =>
    (eventually_on (b i).1.graph).and (eventually_on (c.down (R i)))))
  wlog oQ : Q.In (On (A ∪ c.new)ᶜ) generalizing Q
  · have i : Indep (Lin.Sub.pi R) (Lin.Sub.pi Q) := Class.pi (Apart _) fun i => Indep.symm (Class.pi (Apart _) fun j => (off i j).symm)
    obtain ⟨U, V, cU, cV, d, u, w⟩ := i.exists_countable
    obtain ⟨g, f, j⟩ := exists_perm_disjoint cU cV ((cA.union c.countable).mono (Set.sdiff_subset (t := U))) Set.disjoint_sdiff_left
    have e i : perm g (R i) = R i := On.fixed (mem_of_pi u i) f
    obtain ⟨a, x, y, z⟩ := this (q.perm_mem g) (fun i => e i ▸ Partition.off_copy (off i) g) fun i => On.mono (On.image (mem_of_pi w i) g) <| by
      rintro _ ⟨s, m, rfl⟩ a
      exact j.notMem_of_mem_left ⟨a, fun u => d.notMem_of_mem_left (g.injective (f _ u) ▸ u) m⟩ ⟨s, m, rfl⟩
    refine ⟨Auto.copy g⁻¹ a, Auto.graph_copy _ a ▸ v.field.perm_mem _ x, ?_, by rwa [matrixClass_copy]⟩
    rw [← perm_inv_perm g (Q.mix R), Q.map_mix]
    simpa only [e] using y.perm g⁻¹
  have of {X : Ω.Sub (Unit ⊕ Unit)} (h : On A X) := oQ.off_compl (On.inl h)
  have fo i := of (ob i).1
  obtain ⟨a, e⟩ := Auto.exists_graph (G := Q.mix fun i => (b i).1.graph) (by
    have g i := Auto.graphIso (b i)
    constructor <;> simp only [← Q.mix_map _ fo, ← Q.mix_comap, (g _).1, (g _).2, (g _).3, (g _).4, Q.mix_top, Q.mix_bot])
  refine ⟨a, e ▸ (q.mono v.const_le).mix fb, presents_of_exc_graph_le c v.rich m ((oQ.subset (by simp)).mix o) ?_ ((Q.rk_mix off).trans_le (Q.mean_le fun i _ => le i)),
    p.mix q fo mb e⟩
  refine (excess_mono₃ e.le (Q.mix_le_iff'.2 fun i => ?_)).trans (Q.excess_mix_le fo (fun i => of (ob i).2) h)
  grw [← Q.inf_le_mix R i, c.down_inf (by simp)]
  exact inf_le_inf_left _ fun x h => c.mem_down.2 fun a => SetLike.le_def.1 le_sup_left (mem_pow.2 fun u =>
    mem_pow.1 (apply_mem_pow (On.indep_compl (On.inl oψ) (oQ i)) (mem_pow.2 fun _ => mem_pow.1 h u)) a)

end
end Grand.Twisted
