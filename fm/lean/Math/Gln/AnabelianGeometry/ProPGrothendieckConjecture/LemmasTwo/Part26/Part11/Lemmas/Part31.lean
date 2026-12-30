import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
theorem exists_layer_class_eq_comp {q : ℕ} [Fact q.Prime] {k F P N : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] [Group N] [TopologicalSpace N]
    {M Y : IntermediateField k F} {C} {h : Ge M →* P} {i : N →* P} (cv : Cv M C) (hc : Continuous h) (hs : Function.Surjective h) (hk : h.ker = NuS M C Set.univ) (ie : Topology.IsOpenEmbedding i) (le : M ≤ Y)
    (hy : ∀ s, h s ∈ i.range ↔ ∀ z ∈ Y, s.1 z = z) :
    ∃ f : Ge Y →* N, (∀ s : Ge Y, ∃ s' : Ge M, (∀ z, s'.1 z = s.1 z) ∧ i (f s) = h s') ∧ ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms q (MaxProPUnramifiedKernel Y ∅ q : Set (Ge Y)), ∃ l' ∈ AbsoluteGenusZero.PadicComplexHoms q (∅ : Set N), l = l' ∘ f := by
  have a1 := have := cv.2.2.2.1; ker_le_of_inertia_mem h hk
  have oj : IsOpen ((i.range.comap h : Subgroup _) : Set (Ge M)) := ie.isOpen_range.preimage hc
  have cy : Cv Y ∅ := cv_of_isOpen_fixing cv le (by convert oj using 1; exact Set.ext fun s => (hy s).symm)
  have := cv.2.2.2.1
  have := cy.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := Y)
  obtain ⟨j, jc, je, jr⟩ := exists_continuous_inclusion_geometricGroup le
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have rg : j.range = i.range.comap h := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => jr s ((hy s).1 m)
  have jo : Topology.IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by convert oj using 1; exact congrArg SetLike.coe rg⟩
  let f : Ge Y →* N := (MonoidHom.ofInjective ie.injective).symm.toMonoidHom.comp ((h.comp j).codRestrict _ fun s => rg.le ⟨s, rfl⟩)
  have fe : ∀ s, i (f s) = h (j s) := fun s => MonoidHom.apply_ofInjective_symm ie.injective _
  have lift : ∀ x s, h s = i x → ∃ t, j t = s ∧ f t = x := fun x s e => by
    obtain ⟨t, rfl⟩ := rg.ge (show h s ∈ i.range from ⟨x, e.symm⟩)
    exact ⟨t, rfl, ie.injective ((fe t).trans e)⟩
  have fs : Function.Surjective f := fun x => let ⟨s, e⟩ := hs (i x); let ⟨t, _, w⟩ := lift x s e; ⟨t, w⟩
  have fc : Continuous f := ie.isInducing.continuous_iff.2 (by convert hc.comp jc using 1; exact funext fe)
  have := ie.isEmbedding.t2Space
  refine ⟨f, fun s => ⟨j s, je s, fe s⟩, ?_⟩
  rintro l ⟨c, a, z⟩
  have z' : ∀ V, IsPlaceTrivialOnConstants k V → ∀ t, (∀ x ∈ V, V.valuation ((j t).1 x - x) < 1) → l t = 0 := fun V v t w =>
    z t (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v (Set.notMem_empty _) t fun x m => je t x ▸ w x m)
  have kr : ∀ t, f t = 1 → l t = 0 := fun t e => eq_zero_of_forall_norm_lt fun ε e' => by
    obtain ⟨U, -, u2, -, u⟩ := exists_open_normal_subgroup_norm_lt c a e'
    have := a1 (U.map j) (jo.isOpenMap _ u2) ?_ (show h (j t) = 1 by rw [← fe, e, map_one])
    · exact (u t).1 ((Subgroup.mem_map_iff_mem ji).1 this)
    · intro V v o s w
      obtain ⟨t, rfl, -⟩ := lift 1 s ((o.le ⟨s, w, rfl⟩).trans (map_one i).symm)
      exact ⟨t, (u t).2 (by rwa [z' V v t w, norm_zero]), rfl⟩
  have eq : ∀ s t, f s = f t → l s = l t := fun s t e => by
    rw [show s = s * t⁻¹ * t by simp, a, kr _ (by simp [e]), zero_add]
  have qe : (l ∘ Function.surjInv fs) ∘ f = l := funext fun t => eq _ _ (Function.surjInv_eq fs _)
  exact ⟨l ∘ Function.surjInv fs, ⟨(fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (qe.symm ▸ c), fun x y => (eq _ _ (by simp [Function.surjInv_eq])).trans (a _ _), fun _ m => m.elim⟩, qe.symm⟩
section
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] (ι : κ →+* Qb p)
def embeddingUnitBall : ValuationSubring κ where
  carrier := {x | ‖ι x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by rw [Set.mem_ofPred_eq, map_mul, norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by rw [Set.mem_ofPred_eq, map_add]; exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by rw [Set.mem_ofPred_eq, map_neg, norm_neg]; exact ha
  mem_or_inv_mem' := fun a => (le_total ‖ι a‖ 1).imp id fun h => by rw [Set.mem_ofPred_eq, map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h
theorem embeddingUnitBall_valuation_lt_one {x : κ} (h : ‖ι x‖ < 1) : (embeddingUnitBall ι).valuation x < 1 := by
  by_contra n
  rw [not_lt] at n
  have x0 : x ≠ 0 := by rintro rfl; simp at n
  have m : ‖ι x⁻¹‖ ≤ 1 := ((embeddingUnitBall ι).valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ n)
  rw [map_inv₀, norm_inv] at m
  exact absurd m (not_le.2 ((one_lt_inv₀ (norm_pos_iff.2 ((map_ne_zero ι).2 x0))).2 h))
theorem norm_pow_apply_sub_lt_one {σ : padicAbsGaloisGroup p} (i : ∀ x, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) (m : ℕ) : ∀ x, ‖x‖ ≤ 1 → ‖(σ ^ m) x - x‖ < 1 := by
  induction m with
  | zero => intro x _; simp
  | succ m k =>
    intro x o
    rw [pow_succ, AlgEquiv.mul_apply, ← sub_add_sub_cancel _ (σ x) x]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt (k _ ((isom_bar σ x).trans_le o)) (i x o))
end
theorem inertiaActionStatement_holds : InertiaActionStatement := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h _ _ mc K κ E _ _ _ _ _ _ _ _ _ ι j π _ _ _ _ _ lo q _ O c L uo hc ly
  obtain ⟨S, hS⟩ := lo
  obtain ⟨U, hU⟩ := uo
  have : MeasureValuedCocycles.Pf P := {}
  obtain ⟨cv, hcn, hs, hk, -, -⟩ := mc
  obtain ⟨f, fe, fl⟩ := exists_layer_class_eq_comp (q := q) (i := O.toSubgroup.subtype) cv hcn hs hk O.isOpen.isOpenEmbedding_subtypeVal ly.1 (fun s => by simpa using ly.2 s)
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
  refine ⟨S, U.toSubgroup.normalCore.index, Subgroup.FiniteIndex.index_ne_zero, fun γ σ e1 e2 e3 l hl u v uv => ?_⟩
  generalize hn : U.toSubgroup.normalCore.index = n at uv
  obtain ⟨e, ⟨g', pg, pe⟩, xr⟩ := hS γ e3 fun c => by rw [e1, σ.commutes]
  have gs : ∀ c, g' c = σ c := fun c => (algebraMap (Qb p) Ω).injective ((pg c).symm.trans (e1 c))
  have pw : ∀ m : ℕ, (∀ y, ι (π (e ^ m) y) = (σ ^ m) (ι y)) ∧ ∀ a : Ge M, ∃ b : Ge M, (∀ z, b.1 ((γ ^ m) z) = (γ ^ m) (a.1 z)) ∧ j (h b) = e ^ m * j (h a) * (e ^ m)⁻¹ := fun m => by
    induction m with
    | zero => exact ⟨fun y => by simp, fun a => ⟨a, fun z => by simp, by simp⟩⟩
    | succ m k =>
      refine ⟨fun y => ?_, fun a => ?_⟩
      · rw [pow_succ, pow_succ, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, k.1, pe, gs]
      · obtain ⟨b0, b1, b2⟩ := xr a
        obtain ⟨b, b3, b4⟩ := k.2 b0
        refine ⟨b, fun z => ?_, ?_⟩
        · rw [pow_succ, RingAut.mul_apply, RingAut.mul_apply, b3, b1]
        · rw [b4, b2, pow_succ]; group
  obtain ⟨l', hl', rfl⟩ := fl l hl
  obtain ⟨u', ue, uh⟩ := fe u
  obtain ⟨v', ve, vh⟩ := fe v
  obtain ⟨b, b1, b2⟩ := (pw n).2 u'
  obtain rfl : b = v' := Subtype.ext (AlgEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := (γ ^ n).surjective z
    rw [b1, ue, ve, uv])
  refine hU (e ^ n) (U.toSubgroup.normalCore_le (hn ▸ Subgroup.pow_index_mem _ e)) (embeddingUnitBall ι) hc (fun y m => embeddingUnitBall_valuation_lt_one ι ?_) l' hl' (f u) (f v) ?_
  · rw [map_sub, (pw n).1]
    exact norm_pow_apply_sub_lt_one e2 n _ m
  · exact (congrArg j vh).trans (b2.trans (by rw [← uh]; rfl))
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
