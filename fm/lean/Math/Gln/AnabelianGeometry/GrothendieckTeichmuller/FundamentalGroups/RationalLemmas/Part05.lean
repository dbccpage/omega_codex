import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

def SumEmptyEmbedding : Fin 3 ⊕ Empty ↪ Fin 3 := (Equiv.sumEmpty (Fin 3) Empty).toEmbedding
abbrev EmptyEmbedding (K : Type) : Empty ↪ K := ⟨Empty.elim, fun a => a.elim⟩

theorem forget_inl_forget_sumEmptyEmbedding (g : G (M (Fin 3))) : profinitePathMap (fg .inl) (profinitePathMap (fg SumEmptyEmbedding) g) = g := by
  rw [← profinitePathMap_comp, ← fg_trans]
  have : fg (Function.Embedding.inl.trans SumEmptyEmbedding) = ContinuousMap.id (M (Fin 3)) := by
    ext ⟨a⟩; rfl
  rw [this, gmap_id_apply]

theorem profinitePathMap_forget_eq_discretePathMap_key (k0 : K0) (e : El) {K : Type} [Finite K] {x y : X K} (p : Path x y) :
    profinitePathMap (fg SumEmptyEmbedding) (profinitePathMap (fg .inl) (e.w (cls p))) =
      Hat.of (umap ((e.Wm Empty).comp (sx (EmptyEmbedding K))) (discretePathClass p)) := by
  have : SumEmptyEmbedding.trans (Function.Embedding.inl : Fin 3 ↪ Fin 3 ⊕ K) = sb (EmptyEmbedding K) := by
    ext (a | a)
    · rfl
    · exact a.elim
  rw [← profinitePathMap_comp, ← fg_trans, this, El.w, ← profinitePathMap_comp, (k0 e K).2.2.2.1, gmap_cls_eq_cls_map, umap_ucls_eq_ucls_map]
  rfl

theorem valueMap_emptyEmbedding_eq (k0 : K0) (e : El) {K : Type} [Finite K] {x y : X K} (h : e.Wm K y = e.Wm K x) :
    e.Wm Empty (sx (EmptyEmbedding K) y) = e.Wm Empty (sx (EmptyEmbedding K) x) := by
  have hF : ∀ z, e.Wm Empty (sx (EmptyEmbedding K) z) = fg (sb (EmptyEmbedding K)) (e.Wm K z) := fun z =>
    (DFunLike.congr_fun ((k0 e K).2.2.2.1 _ (EmptyEmbedding K)) z).symm
  rw [hF, hF, h]

theorem umap_Wm_comp_ucls_mem_Ud (k0 : K0) (e : El) {K : Type} [Finite K] {x y : X K} (p : Path x y)
    (h : e.Wm K y = e.Wm K x) : umap ((e.Wm Empty).comp (sx (EmptyEmbedding K))) (discretePathClass p) ∈
      T.DiscretePathClasses (e.Wm Empty (sx (EmptyEmbedding K) x)) (e.Wm Empty (sx (EmptyEmbedding K) x)) :=
  ⟨(p.map ((e.Wm Empty).comp (sx (EmptyEmbedding K))).continuous).cast rfl (valueMap_emptyEmbedding_eq k0 e h).symm, by
    rw [umap_ucls_eq_ucls_map]; exact ucls_eq_of_forall_eq _ _ fun _ => rfl⟩

theorem map_snd_le_discrete_loops (k0 : K0) (e : El) {K : Type} [Finite K] {x : X K}
    {Γ : Subgroup (G (MM K) × PathGroupoidUniversalGroup (MM Empty))} (h : e.RestLoopClasses x = Γ) :
    Γ.map (MonoidHom.snd _ _) ≤ T.DiscreteFundamentalGroup (e.Wm Empty (sx (EmptyEmbedding K) x)) := by
  rintro _ ⟨q, hq, rfl⟩
  rw [← h] at hq
  obtain ⟨y, p, -, hy, rfl⟩ := hq
  exact Subgroup.subset_closure (umap_Wm_comp_ucls_mem_Ud k0 e p hy)

theorem injOn_forget_of_rational (k0 : K0) (j1 : J1) (krf : FiniteIndexRelationClosure) (e : El) (K : Type) [Finite K] (x : X K)
    (hr : ∀ i n, ∃ r : ℚ, x.1.2 i n = r) : Set.InjOn (profinitePathMap (fg .inl)) (e.ModuliLoopsAtRest x) := by
  obtain ⟨Γ, h1, h2, h3⟩ := j1 e K x hr
  have m : ∀ q ∈ e.ModuliLoopsAtRest x, (q, profinitePathMap (fg SumEmptyEmbedding) (profinitePathMap (fg .inl) q)) ∈
      closure (Prod.map id Hat.of '' (Γ : Set (G (MM K) × PathGroupoidUniversalGroup (MM Empty)))) := fun q hq => by
    refine map_mem_closure (f := fun q => (q, profinitePathMap (fg SumEmptyEmbedding) (profinitePathMap (fg .inl) q)))
      (continuous_id.prodMk ((profinitePathMap _).continuous.comp (profinitePathMap _).continuous)) hq ?_
    rintro _ ⟨γ, y, p, hp, hy, rfl⟩
    exact ⟨_, h1.subset ⟨y, p, fun a => (hp a).2, hy, rfl⟩, Prod.ext rfl (profinitePathMap_forget_eq_discretePathMap_key k0 e p).symm⟩
  intro a ha b hb E
  have := map_mem_closure₂ (f := fun u v : G (MM K) × G (MM Empty) => u⁻¹ * v)
    (u := Prod.map id Hat.of '' (Γ : Set (G (MM K) × PathGroupoidUniversalGroup (MM Empty))))
    (continuous_fst.inv.mul continuous_snd) (m a ha) (m b hb) (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact ⟨u⁻¹ * v, mul_mem (inv_mem hu) hv, Prod.ext rfl (by simp)⟩)
  have h4 := krf _ _ _ Γ (map_snd_le_discrete_loops k0 e h1) h3 (a⁻¹ * b) (by
    convert this using 1
    refine Prod.ext rfl ?_
    show 1 = _⁻¹ * _
    rw [E, inv_mul_cancel])
  exact inv_mul_eq_one.1 (closure_minimal (t := {1}) h2 isClosed_singleton h4)

theorem iInter_closure_discreteImages_subset_closure (L : BaseFacts) (k0 : K0) (j1 : J1) (fi : DeckGroupFact1) (e : El) (κ : Type) [Finite κ]
    (K : κ → Type) [∀ k, Finite (K k)]
    (x : ∀ k, X (K k)) (hx : ∀ k, (x k).1.1 = I ∧ ∀ i n, ∃ r : ℚ, (x k).1.2 i n = r) :
    (⋂ k, closure (DiscreteImagesInFourPointGroup e (x k))) ⊆
      closure {ρ | ∃ γ, ∀ k, ∃ q, e.IsModuliLoopAtRest γ (x k) q ∧ ρ = profinitePathMap (fg .inl) q} := by
  intro ρ hρ
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨o⟩⟩
  · exact subset_closure ⟨fun _ => I, fun k => hκ.elim k⟩
  have : Nonempty κ := ⟨o⟩
  choose Γ h1 h2 h3 using fun k => j1 e (K k) (x k) (hx k).2
  have ex : ∀ a b : X Empty, a.1.1 = b.1.1 → a = b := fun a b h =>
    Subtype.ext (Prod.ext h (funext fun i => i.elim))
  have xo : ∀ k, (x k).1.1 = (x o).1.1 := fun k => (hx k).1.trans (hx o).1.symm
  have b0 : ∀ k, sx (EmptyEmbedding _) (x o) = sx (EmptyEmbedding _) (x k) := fun k => ex _ _ (xo k).symm
  have F := fi _ κ (e.Wm Empty (sx (EmptyEmbedding _) (x o))) (fun k => (Γ k).map (MonoidHom.snd _ _))
    fun k => by rw [b0 k]; exact ⟨map_snd_le_discrete_loops k0 e (h1 k), h3 k⟩
  have m : profinitePathMap (fg SumEmptyEmbedding) ρ ∈ closure (Hat.of '' ⋂ k,
      (((Γ k).map (MonoidHom.snd _ _) : Subgroup _) : Set (PathGroupoidUniversalGroup (MM Empty)))) := by
    rw [← F]
    refine Set.mem_iInter.2 fun k => map_mem_closure (profinitePathMap _).continuous (Set.mem_iInter.1 hρ k) ?_
    rintro _ ⟨γ, _, ⟨y, p, hp, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, (h1 k).subset ⟨y, p, fun a => (hp a).2, hy, rfl⟩, rfl⟩, (profinitePathMap_forget_eq_discretePathMap_key k0 e p).symm⟩
  rw [← forget_inl_forget_sumEmptyEmbedding ρ]
  refine map_mem_closure (profinitePathMap _).continuous m ?_
  rintro _ ⟨u, hu, rfl⟩
  have : ∀ k, ∃ (y : X (K k)) (p : Path (x k) y), (∀ a, (p a).1.2 = (x k).1.2) ∧
      e.Wm _ y = e.Wm _ (x k) ∧ umap ((e.Wm Empty).comp (sx (EmptyEmbedding _))) (discretePathClass p) = u := fun k => by
    obtain ⟨q, hq, E⟩ := Set.mem_iInter.1 hu k
    rw [← h1] at hq
    obtain ⟨y, p, hp, hy, rfl⟩ := hq
    exact ⟨y, p, hp, hy, E⟩
  choose y p hp hy E using this
  have U := L.ta.hCovD _ _ (e.Wm Empty) (e.cov.cov _).1 (sx (EmptyEmbedding _) (x o)) _ u
    (E o ▸ umap_Wm_comp_ucls_mem_Ud k0 e (p o) (hy o))
  have w : ∀ k, (fun w : X Empty × PathGroupoidUniversalGroup (X Empty) => e.Wm Empty w.1 = e.Wm Empty (sx (EmptyEmbedding _) (x o)) ∧
      w.2 ∈ T.DiscretePathClasses (sx (EmptyEmbedding _) (x o)) w.1 ∧ umap (e.Wm Empty) w.2 = u)
      (sx (EmptyEmbedding _) (y k), discretePathClass ((p k).map (sx (EmptyEmbedding _)).continuous)) := fun k => by
    rw [b0 k]
    exact ⟨valueMap_emptyEmbedding_eq k0 e (hy k), ⟨_, rfl⟩,
      (umap_ucls_eq_ucls_map _ _).trans ((umap_ucls_eq_ucls_map _ _).symm.trans (E k))⟩
  have yo : ∀ k, (y k).1.1 = (y o).1.1 := fun k =>
    congrArg (fun z => z.1.1.1) (U.unique (w k) (w o))
  refine ⟨fun a => (p o a).1.1, fun k => ?_⟩
  let ι : C(X (K o), X (K k)) := ⟨fun z => ⟨(z.1.1, (x k).1.2), (x k).2⟩, by fun_prop⟩
  let p' : Path (x k) (y k) := ((p o).map ι.continuous).cast (Subtype.ext (Prod.ext (xo k) rfl))
    (Subtype.ext (Prod.ext (yo k) ((p k).target ▸ hp k 1)))
  refine ⟨_, ⟨y k, p', fun a => ⟨rfl, rfl⟩, hy k, rfl⟩, ?_⟩
  rw [← forget_inl_forget_sumEmptyEmbedding (profinitePathMap _ (e.w _)), profinitePathMap_forget_eq_discretePathMap_key k0, ← E o, umap_ucls_eq_ucls_map, umap_ucls_eq_ucls_map]
  exact congrArg (fun z => profinitePathMap (fg .inl) (Hat.of z))
    (ucls_eq_of_forall_eq _ _ fun s => congrArg (e.Wm Empty) (ex _ _ rfl))

end PadicSections.GrothendieckTeichmullerTheory.R
