import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.SelmerConditions.Basic

noncomputable section

open Matrix Function Module LinearMap

namespace ArtinSoluble.D.Cond
open Tate Selmer Lines

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T Z : Set (Place p)} {A k ν σ : Type} [CommRing A] [Field k]
  [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype σ] {ρ : MatRep K.toSubgroup ν k} {v : σ → Place p}
  {L : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k)} {ℓ e : Marked p → ν → k} {q : Marked p} {J W : Finset (Marked p)}
  {h b : K.toSubgroup → ν → k}

structure IsRegular (A : Type) [CommRing A] [Algebra A k] (ρ : MatRep K.toSubgroup ν k) (S Z : Set (Place p))
    (L : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k)) : Prop extends IsCond A ρ S Z L where
  rank : finrank k L + K.toSubgroup.index / 2 * Fintype.card ν = (Fintype.card σ + ∑ i, Dual.pDeg K (v i)) * Fintype.card ν
  relaxed : ∀ w ∈ S \ Z, localInv (ρ.tate A).lin w = ⊥
  inv : ρ.lin.invariants = ⊥
  inv_tate : (ρ.tate A).lin.invariants = ⊥

theorem finrank_cobd {G : Type} [Group G] (ρ : MatRep G ν k) :
    finrank k (range (cobd ρ.lin)) + finrank k ρ.lin.invariants = Fintype.card ν := by
  rw [← show ker (cobd ρ.lin) = ρ.lin.invariants by
    ext; simp only [mem_ker, funext_iff (α := G), cobd_apply, Pi.zero_apply, sub_eq_zero]; rfl,
    finrank_range_add_finrank_ker, finrank_fintype_fun_eq_card]

theorem finrank_cobd' {G : Type} [Group G] {ρ : MatRep G ν k} (h : ρ.lin.invariants = ⊥) :
    finrank k (range (cobd ρ.lin)) = Fintype.card ν := by rw [← finrank_cobd ρ, h, finrank_bot, add_zero]

variable (ρ v) in
theorem finrank_Bd : finrank k (Bd ρ v) + ∑ i, finrank k (localInv ρ.lin (v i)) = Fintype.card σ * Fintype.card ν := by
  let f : Bd ρ v ≃ₗ[k] ∀ i, ρ.localOneCoboundaries (v i) :=
    { toFun x i := ⟨x.1 i, x.2 i trivial⟩
      invFun x := ⟨fun i => x i, fun i _ => (x i).2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  rw [f.finrank_eq, finrank_pi_fintype, ← Finset.sum_add_distrib]
  exact Finset.sum_const_nat fun i _ => by rw [← invariants_loc, finrank_cobd]

theorem finrank_le_of_ker {X V V' : Type} [AddCommGroup X] [Module k X] [FiniteDimensional k X] [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] (f : X →ₗ[k] V) (g : X →ₗ[k] V') (U : Submodule k V') [FiniteDimensional k U]
    (h : ∀ x, f x = 0 → g x ∈ U ∧ (g x = 0 → x = 0)) : finrank k X ≤ finrank k (range f) + finrank k U := by
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left ((g.restrict (p := ker f) (q := U) fun x hx => (h x hx).1).finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ((h x x.2).2 (congrArg Subtype.val hx)))) _

variable [CA.IsCNL A]

theorem AreLines.sum_inv (hW : AreLines ρ S ℓ e W) (hρ : ρ.IsRep A S) :
    ∑ i, finrank k (localInv ρ.lin (Sum.elim v (fun q : W => q.1.w) i)) = ∑ i, finrank k (localInv ρ.lin (v i)) + W.card := by
  have : ∀ q : W, finrank k (localInv ρ.lin q.1.w) = 1 := fun q => by
    rw [(hW.line q q.2).localInv_eq hρ, finrank_span_singleton fun h => by simpa [h] using (hW.line q q.2).one]
  exact (Fintype.sum_sum_type _).trans (congrArg _ ((Finset.sum_const_nat fun q _ => this q).trans (by simp)))

namespace IsRegular
variable (c : IsRegular A ρ S Z L)
include c

theorem fd (W) : FiniteDimensional k (ρ.cocycles A (lev K S W)) ∧ FiniteDimensional k ((ρ.tate A).cocycles A (lev K S W)) ∧
    (∀ i, FiniteDimensional k (ρ.localOneCocycles A (v i))) ∧ FiniteDimensional k L ∧ FiniteDimensional k (Bd ρ v) :=
  have h1 : ∀ i, FiniteDimensional k (ρ.localOneCocycles A (v i)) := fun i => (c.rep.isTate (v i)).finrank_contCocycles.1
  have h2 : FiniteDimensional k L := .of_injective c.incl fun _ _ h => Subtype.ext (funext fun i => congrArg (fun x => (x i).1) h)
  ⟨finite_cocycles c.complex (Bundle.level c.level _) (c.rep.mono Set.subset_union_left),
    finite_cocycles c.complex (Bundle.level c.level _) ((c.rep.tate c.level.pPlaces_subset).mono Set.subset_union_left),
    h1, h2, Submodule.finiteDimensional_of_le c.bd⟩

theorem count (hJ : AreLines ρ S ℓ e J) : finrank k ((ρ.tate A).selmerCocyclesTrivialOn A (lev K S J) (S \ Z)) + finrank k (Bd ρ v) =
    finrank k (ρ.selmerCocyclesTrivialOn A (lev K S J) (lev K Z J)) + finrank k L + J.card := by
  obtain ⟨n, w, hw⟩ := (c.level.toIsPrimeSet.diff c.stable).exists_reps
  have := finrank_selmerCocyclesTrivialOn (S := lev K S J) (Z := lev K Z J) c.complex (Bundle.level c.level _)
    (fun g hg w => Or.imp (c.stable g hg w) ((isPrimeSet_primes _ _).stable g hg w)) (Set.union_subset_union_left _ c.subset)
    (c.rep.mono Set.subset_union_left) (hJ.reps c.stable c.subset c.reps) (v' := w) (by rwa [hJ.diff c.level.stable])
  rw [hJ.diff c.level.stable, hJ.sum_inv c.rep,
    Finset.sum_eq_zero fun i _ => Submodule.finrank_eq_zero.2 (c.relaxed _ (hw.mem i))] at this
  have hd : ∀ q : J, Dual.pDeg K q.1.w = 0 := fun q => if_neg fun h => (hJ.line q q.2).not_mem (c.level.pPlaces_subset h)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hd, Finset.sum_const_zero] at this
  linarith [c.rank, finrank_Bd ρ v]

theorem exists_dual (hJ : AreLines ρ S ℓ e J) : ∃ B ≤ (ρ.tate A).selmerCocyclesTrivialOn A (lev K S J) (S \ Z),
    finrank k (SelmerCocycles₂ A ρ S L ℓ J) ≤ finrank k B ∧ ∀ b ∈ B, (∀ x ∈ L, pr A x b = 0) ∧ co K e J J b = 0 := by
  obtain ⟨_, _, -, _, _⟩ := c.fd J
  obtain ⟨B, hB⟩ := c.exists_bilin (lev K S J) (S \ Z)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : L × (J → k) →ₗ[k] (ρ.tate A).selmerCocyclesTrivialOn A (lev K S J) (S \ Z) →ₗ[k] k,
      ∀ y b, Φ y b = B y.1 b + y.2 ⬝ᵥ co K e J J b.1 :=
    ⟨B.coprod ((dotProductBilin k k).compl₂ (co K e J J ∘ₗ Submodule.subtype _)), fun _ _ => rfl⟩
  let j : SelmerCocycles₂ A ρ S L ℓ J →ₗ[k] L := (locs v).restrict fun _ h => h.1.2
  let g : SelmerCocycles₂ A ρ S L ℓ J × Bd ρ v →ₗ[k] _ := Submodule.subtype _ ∘ₗ fst _ _ _
  obtain ⟨F, hF⟩ : ∃ F : SelmerCocycles₂ A ρ S L ℓ J × Bd ρ v →ₗ[k] L × (J → k),
      ∀ y, F y = (j y.1 + Submodule.inclusion c.bd y.2, co K ℓ ∅ J y.1.1) :=
    ⟨(j.coprod (Submodule.inclusion c.bd)).prod (co K ℓ ∅ J ∘ₗ g), fun _ => rfl⟩
  have h1 : range F ≤ ker Φ := by
    rintro _ ⟨⟨h, x⟩, rfl⟩
    refine LinearMap.ext fun b => Eq.trans ?_ (c.recip hJ h.2.1.1 b.2)
    rw [hΦ, hF, map_add, LinearMap.add_apply, hB, hB, Submodule.coe_inclusion, c.pairing_coboundary_eq_zero x.2 b.2.1, add_zero, ← J.sum_coe_sort]
    refine congrArg (pr A (locs v h.1) b.1 + ·) (Finset.sum_congr rfl fun q _ => ?_)
    simp [co_apply, atLine, co_self_eq_zero.1 h.2.2 q q.2]
  have h2 := finrank_le_of_ker F g (ρ.selmerCocyclesTrivialOn A (lev K S J) (lev K Z J)) fun ⟨h, x⟩ H => by
    rw [hF, Prod.mk_eq_zero] at H
    have e : locs v h.1 = -x.1 := eq_neg_of_add_eq_zero_left (congrArg Subtype.val H.1)
    refine ⟨⟨h.2.1.1, (mem_trivialOn_iff h.2.1.1 (hJ.reps c.stable c.subset c.reps)).2 ?_⟩, fun (h0 : h.1 = 0) =>
      Prod.ext (Subtype.ext h0) (by simpa [h0] using e)⟩
    rintro (i | q)
    · exact (e ▸ neg_mem x.2 : locs v h.1 ∈ Bd ρ v) i trivial
    · exact (hJ.line q q.2).trivial c.rep h.2.1.1 (by simpa [co_apply] using congrFun H.2 q) (co_self_eq_zero.1 h.2.2 q q.2)
  refine ⟨(ker Φ.flip).map (Submodule.subtype _), Submodule.map_subtype_le _ _, ?_, ?_⟩
  · have h3 := finrank_ker_flip Φ
    rw [finrank_prod] at h2 h3
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
    rw [Submodule.finrank_map_subtype_eq]
    linarith [c.count hJ, Submodule.finrank_mono h1]
  · rintro _ ⟨b, hb, rfl⟩
    have hb : ∀ y, Φ y b = 0 := LinearMap.congr_fun hb
    exact ⟨fun x hx => by simpa [hΦ, hB] using hb (⟨x, hx⟩, 0), funext fun q => by simpa [hΦ] using hb (0, Pi.single q 1)⟩

theorem acyclic (hW : AreLines ρ S ℓ e W) (hJ : J ⊆ W) (h0 : SelmerCocycles₂ A ρ S L ℓ J ≤ range (cobd ρ.lin)) :
    (∀ (x : ∀ i, ρ.localOneCocycles A (v i)) (y : W → k), ∃ h ∈ ρ.cocycles A (lev K S W), ∃ z ∈ L,
      (∀ i, loc (v i) h + z i = x i) ∧ co K ℓ J W h = y) ∧
    range (cobd (ρ.tate A).lin) = (ρ.tate A).selmerCocyclesTrivialOn A (lev K S W) (lev K S W) := by
  obtain ⟨_, _, _, _, -⟩ := c.fd W
  obtain ⟨n, w, hw⟩ := (c.level.toIsPrimeSet.diff c.stable).exists_reps
  have hρ' := c.rep.tate c.level.pPlaces_subset
  let g : ρ.cocycles A (lev K S W) × L →ₗ[k] _ := Submodule.subtype _ ∘ₗ fst _ _ _
  obtain ⟨F, hF⟩ : ∃ F : ρ.cocycles A (lev K S W) × L →ₗ[k] (∀ i, ρ.localOneCocycles A (v i)) × (W → k),
      ∀ y, (∀ i, loc (v i) y.1.1 + y.2.1 i = (F y).1 i) ∧ co K ℓ J W y.1.1 = (F y).2 :=
    ⟨((locAll _ A v ρ).coprod c.incl).prod (co K ℓ J W ∘ₗ g), fun _ => ⟨fun _ => rfl, rfl⟩⟩
  have h1 := finrank_le_of_ker F g (range (cobd ρ.lin)) fun ⟨h, x⟩ H => by
    have H := H ▸ hF (h, x)
    have e : locs v h.1 = -x.1 := eq_neg_of_add_eq_zero_left (funext H.1)
    exact ⟨h0 (hW.mem_Sel c.rep hJ ⟨h.2, (e ▸ neg_mem x.2 : locs v h.1 ∈ L)⟩ H.2), fun (h0 : h.1 = 0) =>
      Prod.ext (Subtype.ext h0) (by simpa [h0] using e)⟩
  rw [finrank_prod, finrank_cobd' c.inv, finrank_cocycles (S := lev K S W) c.complex (Bundle.level c.level _)
    (c.rep.mono Set.subset_union_left) (hW.reps c.level.stable le_rfl (reps_sum c.stable c.subset c.reps hw)),
    AreLines.sum_inv ⟨fun q hq => (hW.line q hq).tate A, hW.distinct⟩ hρ'] at h1
  have h2 : ∑ i, finrank k (localInv (ρ.tate A).lin (v i)) ≤ ∑ i, finrank k (localInv (ρ.tate A).lin (Sum.elim v w i)) := by
    rw [Fintype.sum_sum_type]; exact Nat.le_add_right _ _
  have h3 : finrank k ((∀ i, ρ.localOneCocycles A (v i)) × (W → k)) = ∑ i, finrank k (localInv (ρ.tate A).lin (v i)) +
      (Fintype.card σ + ∑ i, Dual.pDeg K (v i)) * Fintype.card ν + W.card := by
    have e : ∀ i, finrank k (ρ.localOneCocycles A (v i)) =
        finrank k (localInv (ρ.tate A).lin (v i)) + (1 + Dual.pDeg K (v i)) * Fintype.card ν := fun i => by
      rw [← invariants_loc]; exact (c.rep.isTate (v i)).finrank_contCocycles.2
    rw [finrank_prod, finrank_pi_fintype]
    simp [e, Finset.sum_add_distrib, ← Finset.sum_mul]
  have le := (hρ'.mono (T := lev K S W) Set.subset_union_left).range_cobd_le (lev K S W)
  have h4 := Submodule.finrank_mono le
  have h5 := finrank_cobd' c.inv_tate
  have h6 := (range F).finrank_le
  have h7 := c.rank
  refine ⟨fun x y => ?_, Submodule.eq_of_le_of_finrank_le le (by linarith)⟩
  obtain ⟨z, hz⟩ := (range_eq_top (f := F)).1 (Submodule.eq_top_of_finrank_eq (by linarith)) (x, y)
  have := hF z
  rw [hz] at this
  exact ⟨_, z.1.2, _, z.2.2, this⟩

theorem dual_trivial (hJ : AreLines ρ S ℓ e J) (h0 : SelmerCocycles₂ A ρ S L ℓ J ≤ range (cobd ρ.lin))
    (hb : b ∈ (ρ.tate A).selmerCocyclesTrivialOn A (lev K S J) (S \ Z)) (h1 : ∀ x ∈ L, pr A x b = 0) (h2 : co K e J J b = 0) :
    b ∈ range (cobd (ρ.tate A).lin) := by
  obtain ⟨sur, E⟩ := c.acyclic hJ le_rfl h0
  rw [co_self_eq_zero] at h2
  have key : ∀ x (y : J → k), pairAll c.rep v x (locAll _ A v _ ⟨b, hb.1⟩) = y ⬝ᵥ co K e ∅ J b := fun x y => by
    obtain ⟨h, hh, z, hz, ex, rfl⟩ := sur x y
    refine Eq.trans (b := pr A (locs v h) b + pr A z b) ?_ ?_
    · simp only [pairAll_apply, IsTate.form_apply, ← ex, pr, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (c.rep.isTate (v i)).pair_add (loc_mem hh _) (c.cocycle z hz i) (loc_mem hb.1 _)
    rw [h1 z hz, add_zero, eq_neg_of_add_eq_zero_left (c.recip hJ hh hb), ← Finset.sum_neg_distrib, ← J.sum_coe_sort]
    exact Finset.sum_congr rfl fun q _ => by simp [co_apply, atLine, h2 q q.2]
  have : b ∈ trivialOn (ρ.tate A).lin (lev K Z J) := by
    rw [mem_trivialOn_iff hb.1 (hJ.reps c.stable c.subset c.reps)]
    rintro (i | q)
    · exact (mem_ker_flip_pairAll c.rep).1 (mem_ker.2 (LinearMap.ext fun x => (key x 0).trans (zero_dotProduct _))) i
    · exact ((hJ.line q q.2).tate A).trivial (c.rep.tate c.level.pPlaces_subset) hb.1
        (by simpa [co_apply] using (key 0 (Pi.single q 1)).symm) (h2 q q.2)
  exact E.ge ⟨hb.1, fun w hw => (em (w ∈ lev K Z J)).elim (this w) fun h => hb.2 w ((hJ.diff c.level.stable).le ⟨hw, h⟩)⟩

theorem dual_surj (hJ : AreLines ρ S ℓ e J) (h0 : SelmerCocycles₂ A ρ S L ℓ J ≤ range (cobd ρ.lin)) {m : ℕ} {x : Fin m → _}
    (hx : Bd ρ v ⊔ Submodule.span k (Set.range x) = L) (hm : m + finrank k (Bd ρ v) ≤ finrank k L) (y : Fin m ⊕ J → k) :
    ∃ b ∈ (ρ.tate A).selmerCocyclesTrivialOn A (lev K S J) (S \ Z), Sum.elim (fun t => pr A (x t) b) (co K e J J b) = y := by
  obtain ⟨_, _, -⟩ := c.fd J
  obtain ⟨G, hG⟩ := c.exists_forms e J (lev K S J) (S \ Z) hx
  have h1 := finrank_le_of_ker G (Submodule.subtype _) (range (cobd (ρ.tate A).lin)) fun b H => by
    rw [hG] at H
    exact ⟨c.dual_trivial hJ h0 b.2 (c.pr_eq_zero_of_generators hx b.2 fun t => congrFun H (.inl t)) (funext fun q => congrFun H (.inr q)),
      fun h => Subtype.ext h⟩
  have h2 := Submodule.finrank_mono ((c.rep.mono (T := lev K S J) Set.subset_union_left).range_cobd_le (lev K Z J))
  have h3 : finrank k (Fin m ⊕ J → k) = m + J.card := by simp
  obtain ⟨b, hb⟩ := (range_eq_top (f := G)).1 (Submodule.eq_top_of_finrank_eq (by
    linarith [c.count hJ, finrank_cobd' c.inv, finrank_cobd' c.inv_tate, (range G).finrank_le])) y
  exact ⟨b, b.2, (hG b).symm.trans hb⟩

end IsRegular
end ArtinSoluble.D.Cond
