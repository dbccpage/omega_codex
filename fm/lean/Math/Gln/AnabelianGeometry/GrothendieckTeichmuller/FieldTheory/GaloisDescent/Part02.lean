import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem exists_fiber_injective_monic_separable_equation (hN : GaloisAlgebraFact7) (hS : GaloisAlgebraFact8) (S : Set ℂ) (Y : Type) [TopologicalSpace Y]
    (p : C(Y, Lf S)) (hf : S.Finite) (hp : IsFiniteCovering p) (u : Lf S) :
    ∃ (f : C(Y, ℂ)) (g : ℂ[X][X]), Set.InjOn f (p ⁻¹' {u}) ∧ g.Monic ∧
      (g.map (evalRingHom u.1)).Separable ∧ ∀ y, g.evalEval (p y).1 (f y) = 0 := by
  obtain ⟨f, hfI, hinj⟩ := hS S Y p hf hp u
  obtain ⟨g, hm, -, hg⟩ := hN S Y p hf hp ⊤ (Or.inl rfl) f hfI Set.univ isClopen_univ
  have hF : ∀ x : Lf S, g.map (evalRingHom x.1) = ∏ r ∈ (hp.2 x).toFinset, (X - C (f r)) :=
    fun x => hg x _ fun r => by simp
  refine ⟨f, g, hinj, hm, ?_, fun y => ?_⟩
  · rw [hF, separable_prod_X_sub_C_iff']
    intro a ha b hb h
    exact hinj (by simpa using ha) (by simpa using hb) h
  · rw [← map_evalRingHom_eval, hF, eval_prod]
    exact Finset.prod_eq_zero (i := y) (by simp) (by simp)

private theorem profiniteFundamentalGroup_eq_closure_map {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (φ : X ≃ₜ X')
    (u : X) {n : ℕ} (γ : Fin n → Path u u)
    (h : ProfiniteFundamentalGroup u = (Subgroup.closure (Set.range fun i => cls (γ i))).topologicalClosure) :
    ProfiniteFundamentalGroup (φ u) = (Subgroup.closure
      (Set.range fun i => cls ((γ i).map φ.continuous))).topologicalClosure := by
  apply le_antisymm
  · intro g hg
    have h1 : profinitePathMap (φ.symm : C(X', X)) g ∈ ProfiniteFundamentalGroup u := by
      have := P.map (φ.symm : C(X', X)) (mem_Pi.1 hg)
      simp only [ContinuousMap.coe_coe, Homeomorph.symm_apply_apply] at this
      exact mem_Pi.2 this
    have h2 : profinitePathMap (φ : C(X, X')) (profinitePathMap (φ.symm : C(X', X)) g) = g := by
      rw [← profinitePathMap_comp]
      have : (φ : C(X, X')).comp (φ.symm : C(X', X)) = ContinuousMap.id X' := by
        ext x; simp
      rw [this, gmap_id_apply]
    rw [h] at h1
    rw [← h2]
    refine map_mem_closure (f := profinitePathMap (φ : C(X, X'))) (profinitePathMap (φ : C(X, X'))).continuous h1 ?_
    intro a ha
    have : Subgroup.closure (Set.range fun i => cls (γ i)) ≤ (Subgroup.closure
        (Set.range fun i => cls ((γ i).map φ.continuous))).comap
          (profinitePathMap (φ : C(X, X'))).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine Subgroup.subset_closure ⟨i, ?_⟩
      exact (gmap_cls_eq_cls_map (φ : C(X, X')) (γ i)).symm
    exact this ha
  · refine Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩

private theorem exists_homeomorph_moving_punctures (hB : BumpFunctionExistence) (S K : Set ℂ) (hS : S.Finite) (hK : IsCompact K) {n : ℕ}
    (t : Fin n → ℂ) (ht : Function.Injective t) (htS : ∀ i, t i ∉ S) (htK : ∀ i, t i ∉ K) :
    ∃ η > (0 : ℝ), ∀ t' : Fin n → ℂ, (∀ i, ‖t' i - t i‖ < η) →
      ∃ φ : Lf (S ∪ Set.range t) ≃ₜ Lf (S ∪ Set.range t'), ∀ z, z.1 ∈ K → (φ z).1 = z.1 := by
  have hc : IsClosed (S ∪ K) := hS.isClosed.union hK.isClosed
  obtain ⟨ε, hε, hd⟩ : ∃ ε > (0 : ℝ), ∀ z ∈ S ∪ K, ∀ i, ε ≤ ‖z - t i‖ := by
    have hT : IsCompact (Set.range t) := (Set.finite_range t).isCompact
    obtain ⟨ε, hε, hd⟩ := hT.exists_thickening_subset_open hc.isOpen_compl (by
      rintro _ ⟨i, rfl⟩ (h | h)
      exacts [htS i h, htK i h])
    refine ⟨ε, hε, fun z hz i => ?_⟩
    by_contra hlt
    exact hd (Metric.mem_thickening_iff.2 ⟨t i, ⟨i, rfl⟩, by
      rw [dist_eq_norm]; exact not_le.1 hlt⟩) hz
  obtain ⟨η, hη, H⟩ := hB n t ht ε hε
  refine ⟨η, hη, fun t' h' => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := H t' h'
  have h3 : ∀ z ∈ S ∪ K, Φ z = z := fun z hz => h2 z (hd z hz)
  refine ⟨Φ.subtype fun z => not_congr ?_, fun z hz => h3 _ (Or.inr hz)⟩
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · rw [h3 z (Or.inl h)]; exact Or.inl h
    · exact Or.inr ⟨i, (h1 i).symm⟩
  · rintro (h | ⟨i, h⟩)
    · have : Φ z = z := Φ.injective (h3 _ (Or.inl h))
      exact Or.inl (this ▸ h)
    · exact Or.inr ⟨i, Φ.injective (by rw [h1, h])⟩

private theorem mv_of_path_lift {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p : C(Y, X))
    {x y : X} (γ : Path x y) {r s : Y} (δ : Path r s) (h : ∀ t, p (δ t) = γ t) :
    MovesInCover p (cls γ) r s :=
  ⟨cls δ, cls_mem δ, by rw [gmap_cls_eq_cls_map]; exact cls_congr _ _ h⟩

private theorem exists_path_lift_of_mv (h1 : C1) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y, X)) (hp : IsFiniteCovering p) {x y : X} (γ : Path x y) {r s : Y} (hr : p r = x) (hs : p s = y)
    (hm : MovesInCover p (cls γ) r s) : ∃ δ : Path r s, ∀ t, p (δ t) = γ t := by
  subst hr
  obtain ⟨Γ, hΓ, h0⟩ := hp.1.exists_path_lifts γ.toContinuousMap r γ.source
  have hΓ' : ∀ t, p (Γ t) = γ t := fun t => congrFun hΓ t
  let δ : Path r (Γ 1) := ⟨Γ, h0, rfl⟩
  have he : Γ 1 = s := (h1 X Y p hp r y _ (cls_mem γ)).unique
    ⟨by rw [hΓ', γ.target], mv_of_path_lift p γ δ hΓ'⟩ ⟨hs, hm⟩
  exact ⟨⟨Γ, h0, he⟩, hΓ'⟩

private theorem descent_d (h1 : C1) (h2 : C2) (hL : GaloisTopologyFact1) (hM : FibreMapExtendsToCovers) (hR : SeparableRootCover) (S T K : Set ℂ)
    (hS : S.Finite) (hT : T.Finite) (Y : Type) [TopologicalSpace Y] (p : C(Y, Lf S))
    (hp : IsFiniteCovering p) (f : C(Y, ℂ)) (g g' : ℂ[X][X]) (hf : ∀ y, g.evalEval (p y).1 (f y) = 0)
    (hg' : g'.Monic) (hsep : ∀ z ∉ S ∪ T, (g'.map (evalRingHom z)).Separable)
    (u : Lf (S ∪ T)) {n : ℕ} (γ : Fin n → Path u u)
    (hγ : ProfiniteFundamentalGroup u = (Subgroup.closure (Set.range fun i => cls (γ i))).topologicalClosure)
    (huK : u.1 ∈ K) (hγK : ∀ i s, (γ i s).1 ∈ K) (β : ℂ × ℂ → ℂ)
    (hβ : ContinuousOn β {w | w.1 ∈ K ∧ g.evalEval w.1 w.2 = 0})
    (hβ' : ∀ x ∈ K, ∀ y, g.evalEval x y = 0 → g'.evalEval x (β (x, y)) = 0)
    (r0 : Y) (hr0 : (p r0).1 = u.1) :
    ∃ f2 : C({y : Y // (p y).1 ∉ T}, ℂ), (∀ y, g'.evalEval (p y.1).1 (f2 y) = 0) ∧
      ∀ y, (p y.1).1 = u.1 → f2 y = β (u.1, f y.1) := by
  classical
  let i : C(Lf (S ∪ T), Lf S) :=
    ⟨fun z => ⟨z.1, fun h => z.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  let q : C({w : Lf (S ∪ T) × Y // i w.1 = p w.2}, Lf (S ∪ T)) :=
    ⟨fun w => w.1.1, by fun_prop⟩
  have hq : IsFiniteCovering q := (h2 _ _ _ p i hp q fun _ => rfl).1
  let z : C({w : Lf (S ∪ T) × ℂ // g'.evalEval w.1.1 w.2 = 0}, Lf (S ∪ T)) :=
    ⟨fun w => w.1.1, by fun_prop⟩
  have hz : IsFiniteCovering z := hR _ g' (hS.union hT) hg' hsep z fun _ => rfl
  obtain ⟨hn, hc⟩ := hL _ (hS.union hT)
  have e : ∀ w : {w : Lf (S ∪ T) × Y // i w.1 = p w.2}, (p w.1.2).1 = w.1.1.1 :=
    fun w => (congrArg Subtype.val w.2).symm
  have hw : ∀ w : {w : Lf (S ∪ T) × Y // i w.1 = p w.2}, g.evalEval w.1.1.1 (f w.1.2) = 0 :=
    fun w => e w ▸ hf w.1.2
  let B : {w : Lf (S ∪ T) × Y // i w.1 = p w.2} →
      {w : Lf (S ∪ T) × ℂ // g'.evalEval w.1.1 w.2 = 0} := fun w =>
    if h : w.1.1.1 ∈ K then ⟨(w.1.1, β (w.1.1.1, f w.1.2)), hβ' _ h _ (hw w)⟩
    else ⟨(u, β (u.1, f r0)), hβ' _ huK _ (hr0 ▸ hf r0)⟩
  have hB : ∀ w, w.1.1.1 ∈ K → (B w).1 = (w.1.1, β (w.1.1.1, f w.1.2)) := fun w h => by
    simp only [B, dif_pos h]
  have hu : ∀ w, q w = u → w.1.1.1 ∈ K := fun w h => by
    have : w.1.1 = u := h
    rw [this]; exact huK
  obtain ⟨k, hk1, hk2⟩ := hM _ _ _ q z u B _ hn hq hz hγ
    (fun r hr => by
      change (B r).1.1 = u
      rw [hB r (hu r hr)]; exact hr)
    (by
      rintro _ ⟨j, rfl⟩ r s hr hs hm
      obtain ⟨δ, hδ⟩ := exists_path_lift_of_mv h1 q hq (γ j) hr hs hm
      have hK : ∀ t, (δ t).1.1.1 ∈ K := fun t => by
        have : (δ t).1.1 = γ j t := hδ t
        rw [this]; exact hγK j t
      have hcont : Continuous fun t => B (δ t) := by
        refine continuous_induced_rng.2 ?_
        have : (Subtype.val ∘ fun t => B (δ t)) =
            fun t => ((δ t).1.1, β ((δ t).1.1.1, f (δ t).1.2)) := funext fun t => hB _ (hK t)
        rw [this]
        refine Continuous.prodMk (by fun_prop) ?_
        exact hβ.comp_continuous (f := fun t => ((δ t).1.1.1, f (δ t).1.2)) (by fun_prop)
          fun t => ⟨hK t, hw _⟩
      refine mv_of_path_lift z (γ j) ⟨⟨_, hcont⟩, by simp, by simp⟩ fun t => ?_
      change (B (δ t)).1.1 = _
      rw [hB _ (hK t)]; exact hδ t)
  let j : C({y : Y // (p y).1 ∉ T}, {w : Lf (S ∪ T) × Y // i w.1 = p w.2}) :=
    ⟨fun y => ⟨(⟨(p y.1).1, fun h => h.elim (p y.1).2 y.2⟩, y.1), rfl⟩, by fun_prop⟩
  refine ⟨⟨fun y => (k (j y)).1.2, by fun_prop⟩, fun y => ?_, fun y hy => ?_⟩
  · have h := (k (j y)).2
    have h' : (k (j y)).1.1 = (j y).1.1 := hk1 (j y)
    rw [h'] at h
    exact h
  · have h : q (j y) = u := Subtype.ext hy
    change (k (j y)).1.2 = _
    rw [hk2 _ h, hB _ (hu _ h), ← hy]
    rfl

theorem b1_descentOfInputs : descentOfInputs := by
  intro h1 h2 hL hF hB hM hR hN hS hE hSp hPe S Y _ p hfin hp hk u
  by_cases h0 : ∃ r0, p r0 = u
  swap
  · refine ⟨0, ⟨X, monic_X, fun i j => ?_, fun y => by simp⟩, fun r hr => (h0 ⟨r, hr⟩).elim⟩
    rw [coeff_X]
    split_ifs
    · rw [coeff_one]
      split_ifs
      exacts [one_mem _, zero_mem _]
    · exact zero_mem _
  obtain ⟨r0, hr0⟩ := h0
  obtain ⟨f, g, hinj, hgm, hgs, hf⟩ := exists_fiber_injective_monic_separable_equation hN hS S Y p hfin hp u
  obtain ⟨n, t, ht, htS, hsep, hg'⟩ := hSp S u g ⟨hfin, hk⟩ hgm hgs
  let u1 : Lf (S ∪ Set.range t) := ⟨u.1, by
    rintro (h | ⟨i, h⟩)
    exacts [u.2 h, (htS i).2 h]⟩
  obtain ⟨m, γ, hγ⟩ := hF _ (hfin.union (Set.finite_range t)) u1
  let K : Set ℂ := Subtype.val '' ({u1} ∪ ⋃ i, Set.range (γ i))
  have hK : IsCompact K := (isCompact_singleton.union
    (isCompact_iUnion fun i => isCompact_range (γ i).continuous)).image continuous_subtype_val
  have hKS : ∀ z ∈ K, z ∉ S ∪ Set.range t := by
    rintro _ ⟨z, -, rfl⟩; exact z.2
  have huK : u1.1 ∈ K := ⟨u1, Or.inl rfl, rfl⟩
  have hγK : ∀ i s, (γ i s).1 ∈ K := fun i s =>
    ⟨_, Or.inr (Set.mem_iUnion.2 ⟨i, s, rfl⟩), rfl⟩
  obtain ⟨η1, hη1, H1⟩ := hPe K g hK hgm fun z hz => hsep z (hKS z hz)
  obtain ⟨η2, hη2, H2⟩ := exists_homeomorph_moving_punctures hB S K hfin hK t ht (fun i => (htS i).1)
    fun i h => hKS _ h (Or.inr ⟨i, rfl⟩)
  obtain ⟨g', t', hnear, hcf, htt, hsep'⟩ := hg' _ (lt_min hη1 hη2)
  obtain ⟨β, hβ, hβ'⟩ := H1 g' ⟨hnear.1, fun i j =>
    ⟨(hnear.2 i j).1.trans_le (min_le_left _ _), (hnear.2 i j).2⟩⟩
  obtain ⟨φ, hφ⟩ := H2 t' fun i => (htt i).trans_le (min_le_right _ _)
  have hu : (φ u1).1 = u.1 := hφ u1 huK
  obtain ⟨f2, hf2, hf2'⟩ := descent_d h1 h2 hL hM hR S (Set.range t') K hfin (Set.finite_range t') Y p
    hp f g g' hf hnear.1 hsep' (φ u1) _ (profiniteFundamentalGroup_eq_closure_map φ u1 γ hγ) (hu ▸ huK)
    (fun i s => by
      change (φ (γ i s)).1 ∈ K
      rw [hφ _ (hγK i s)]; exact hγK i s) β hβ (fun x hx y hy => (hβ' x hx y hy).1) r0
    (by rw [hr0, hu])
  obtain ⟨F, hF1, hF2⟩ := hE S Y p hfin hp _ f2 g' (Set.finite_range t') hnear.1 hf2
  refine ⟨F, ⟨g', hnear.1, hcf, hF2⟩, ?_⟩
  have key : ∀ r, p r = u → F r = β (u.1, f r) := fun r hr => by
    have hT : (p r).1 ∉ Set.range t' := fun h => (φ u1).2 (Or.inr (by rw [hu, ← hr]; exact h))
    rw [hF1 ⟨r, hT⟩, hf2' ⟨r, hT⟩ (by rw [hu, hr]), hu]
  intro a ha b hb hab
  have ha' : p a = u := ha
  have hb' : p b = u := hb
  rw [key a ha', key b hb'] at hab
  exact hinj ha hb ((hβ' u.1 huK (f a) (ha' ▸ hf a)).2 (f b) (hb' ▸ hf b) hab)

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
