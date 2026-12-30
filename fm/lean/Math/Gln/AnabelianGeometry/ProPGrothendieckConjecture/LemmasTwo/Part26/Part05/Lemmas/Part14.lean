import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedGroupProP

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open IntermediateField ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.AbsoluteGenusZero
section
variable {p : ℕ} [Fact p.Prime] {k F P : Type} [Field k] [CharZero k] [Field F] [Algebra k F] [IsAlgClosed F] [Group P]
theorem ker_le_of_inertia_mem {M : IntermediateField k F} [Algebra.IsAlgebraic M F] {C : Set (ValuationSubring M)} (h : Ge M →* P) (hk : h.ker = NuS M C Set.univ) (U : Subgroup (Ge M)) (hU : IsOpen (U : Set (Ge M)))
    (hV : ∀ V, IsPlaceTrivialOnConstants k V → AbsoluteGenusZero.InertiaImage h V = {1} → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U) : h.ker ≤ U := by
  have := compactSpace_Ge M
  have : Finite (Ge M ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have ik : ∀ W : ValuationSubring F, IsPlaceTrivialOnConstants k W → W.comap (algebraMap M F) ∉ C → ∀ s : Ge M, (∀ x ∈ W, W.valuation (s.1 x - x) < 1) → s ∈ h.ker := fun W hW hC s hs => by
    rw [hk]; exact Subgroup.mem_sInf.2 fun X hX => hX.2.2.2 W hW hC s hs
  refine (hk.le.trans (sInf_le ⟨Subgroup.normalCore_normal U, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (Subgroup.isClosed_of_isOpen U hU)), fun _ _ _ => trivial,
    fun V hV' hC s hs b => ?_⟩)).trans (Subgroup.normalCore_le U)
  let σ : F ≃ₐ[M] F := b.1⁻¹
  have e1 : ∀ y, σ (b.1 y) = y := fun y => by simp [σ, AlgEquiv.aut_inv]
  have Wp : IsPlaceTrivialOnConstants k (V.comap (σ : F →+* F)) := pl_comap_algEquiv M hV' σ
  have Wc : (V.comap (σ : F →+* F)).comap (algebraMap M F) ∉ C := by rw [comap_algEquiv_comap_algebraMap_eq]; exact hC
  have Wi : ∀ x ∈ V.comap (σ : F →+* F), (V.comap (σ : F →+* F)).valuation ((b * s * b⁻¹).1 x - x) < 1 := fun x hx => by
    rw [valuation_comap_algEquiv_lt_one_iff, show σ ((b * s * b⁻¹).1 x - x) = s.1 (σ x) - σ x by rw [map_sub]; exact congrArg (· - σ x) (e1 (s.1 (σ x)))]
    exact hs _ hx
  exact hV _ Wp (Set.ext fun z => ⟨by rintro ⟨t, ht, rfl⟩; exact MonoidHom.mem_ker.1 (ik _ Wp Wc t ht), by rintro rfl; exact ⟨1, fun x _ => by simp, map_one h⟩⟩) _ Wi
end
theorem exists_curve_layer_bijOn_classes {p : ℕ} [Fact p.Prime] {k F P N : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] [Group N] [TopologicalSpace N]
    {M Y : IntermediateField k F} {C} {h : Ge M →* P} {𝓘} {i : N →* P} (mc : IsHyperbolicCurveProGroup p Set.univ 𝓘 M C h) (ie : Topology.IsOpenEmbedding i) (le : M ≤ Y) (hy : ∀ s, h s ∈ i.range ↔ ∀ z ∈ Y, s.1 z = z) :
    Cv Y ∅ ∧ ∃ f : Ge Y →* N, Function.Surjective f ∧ (∀ (s : Ge Y) (s' : Ge M), (∀ z, s.1 z = s'.1 z) → i (f s) = h s') ∧ Set.BijOn (· ∘ f) (AbsoluteGenusZero.PadicComplexHoms p {x | i x ∈ ⋃₀ 𝓘}) (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y))) := by
  have a1 := have := mc.1.2.2.2.1; ker_le_of_inertia_mem h mc.2.2.2.1
  obtain ⟨cv, hc, hs, -, -, hI⟩ := mc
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
  refine ⟨cy, f, fs, fun s s' e => (fe s).trans (congrArg h (Subtype.ext (AlgEquiv.ext fun x => (je s x).trans (e x)))), ?_, fs.injective_comp_right.injOn, ?_⟩
  · rintro l ⟨c, a, z⟩
    have a' : ∀ x y, (l ∘ f) (x * y) = (l ∘ f) x + (l ∘ f) y := fun x y => by simp [a]
    refine ⟨c.comp fc, a', fun x m => eq_zero_of_forall_norm_lt fun ε e => ?_⟩
    obtain ⟨U, u1, u2, u3, u⟩ := exists_open_normal_subgroup_norm_lt (c.comp fc) a' e
    refine (u x).1 (Subgroup.mem_sInf.1 m U ⟨u1, u2, u3, fun V v _ s w => (u s).2 ?_⟩)
    rw [Function.comp, z _ ⟨_, hI.ge ⟨V, v, rfl⟩, j s, fun x m => by rw [je]; exact w x m, (fe s).symm⟩, norm_zero]
    exact e
  · rintro l ⟨c, a, z⟩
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
    have q : (l ∘ Function.surjInv fs) ∘ f = l := funext fun t => eq _ _ (Function.surjInv_eq fs _)
    refine ⟨l ∘ Function.surjInv fs, ⟨(fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (q.symm ▸ c), fun x y => ?_, ?_⟩, q⟩
    · exact (eq _ _ (by simp [Function.surjInv_eq])).trans (a _ _)
    · rintro x ⟨_, m, r⟩
      obtain ⟨V, v, rfl⟩ := hI.le m
      obtain ⟨s, w, e⟩ := r
      obtain ⟨t, rfl, rfl⟩ := lift x s e
      exact (congrFun q t).trans (z' V v t w)
end ProPGrothendieck.MotivicMarkedExtensions.T1
