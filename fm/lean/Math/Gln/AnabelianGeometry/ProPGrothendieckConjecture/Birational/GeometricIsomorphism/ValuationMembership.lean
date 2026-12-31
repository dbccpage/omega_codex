import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part11

namespace ProPGrothendieck.Birational₂
open IntermediateField
open scoped Pointwise

theorem mem_decomposition_iff_preservesValuationSubring {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (V : ValuationSubring Ω) (g : Ω ≃ₐ[F] Ω) :
    g ∈ V.decompositionSubgroup F ↔ PreservesValuationSubring₂ V g := by
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · have := ValuationSubring.smul_mem_pointwise_smul_iff (g := g) (S := V) (x := x)
    rwa [h] at this
  · ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h]
    exact Iff.of_eq (congrArg (· ∈ V) (smul_inv_smul g x))

theorem isClosed_decompositionSubgroup_of_isAlgebraic {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (V : ValuationSubring Ω) :
    IsClosed (V.decompositionSubgroup F : Set (Ω ≃ₐ[F] Ω)) := by
  have : (V.decompositionSubgroup F : Set (Ω ≃ₐ[F] Ω)) = ⋂ z, {s | s z ∈ {w | w ∈ V ↔ z ∈ V}} := by
    ext s
    rw [SetLike.mem_coe, mem_decomposition_iff_preservesValuationSubring, Set.mem_iInter]; rfl
  rw [this]
  exact isClosed_iInter fun z => (HigherDimensionalSources.isClopen_apply_mem z {w | w ∈ V ↔ z ∈ V}).isClosed

theorem algEquiv_ke_of_ie {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {V : ValuationSubring Ω} {g : Ω ≃ₐ[F] Ω} (h : IsInertiaElement₃ V g) :
    PreservesValuationSubring₂ V g := fun x => by
  refine ⟨fun hx => by_contra fun hn => ?_, fun hx => ?_⟩
  · have h1 : V.valuation x⁻¹ < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).2 (Or.inr (by rwa [inv_inv]))
    have h2 := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 h1.le)) h1
    rw [sub_add_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at h2
    exact h2.elim (fun e => hn (e ▸ V.zero_mem)) fun e => e hx
  · have := V.add_mem _ _ ((V.valuation_le_one_iff _).1 (h x hx).le) hx
    rwa [sub_add_cancel] at this

theorem isAlgebraic_adjoin_empty (X : Fd) : Algebra.IsAlgebraic X.L (adjoin X.L ((∅ : Finset X.Ω) : Set X.Ω)) :=
  isAlgebraic_adjoin fun _ h => by simp at h

theorem al_empty_iff_isAlgebraic_base (X : Fd) (x : X.Ω) : X.IsAlgebraicOverAdjoin ∅ x ↔ IsAlgebraic X.L x :=
  have := isAlgebraic_adjoin_empty X
  ⟨fun h => IsAlgebraic.restrictScalars X.L h, fun h => h.tower_top _⟩

theorem functionFieldData_trdeg_eq (X : Fd) : Algebra.trdeg X.L X.Ω = X.d := by
  rw [← trdeg_add_eq X.L X.F (A := X.Ω), trdeg_eq_zero (R := X.F) (A := X.Ω), add_zero]; rfl

theorem inertiaMapsToGeometricGroup_of_valuation : ExistsCorrespondingValuation → ValuationIndependenceStatement → ResidueFieldValueGroupDimension → TameInertiaConjugation → DecompositionGroupOpenImage → NormalSubgroupsOfOpenImage → InertiaMapsToGeometricGroup := by
  intro wk ab rs inn sd kn p n _ X Y α cl hd V j t hV
  obtain ⟨r1, -, r3⟩ := rs X ∅ V j t hV
  have := isAlgebraic_adjoin_empty X
  rw [trdeg_eq_zero, zero_add] at r3
  rw [r3] at hd
  obtain ⟨W, t', w1, w2, -, w4⟩ := wk X ∅ V j t hV Y α p n cl (Or.inr hd)
  have : IsAlgClosed Y.kb := IsAlgClosure.isAlgClosed Y.L
  have ai : AlgebraicIndependent Y.L t' := by
    refine (ab Y.kb Y.Ω W j t' ⟨w2.1, fun c ⟨a, ha⟩ => w2.2 c ?_⟩).1.restrictScalars (algebraMap Y.L Y.kb).injective
    change W.valuation _ = 1
    rw [ha]
    refine le_antisymm ((W.valuation_le_one_iff _).2 (w1 _ a.2)) (not_lt.1 fun h => ?_)
    rcases (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ W _).1 h with h | h
    · rw [h, map_zero, map_eq_zero, Finset.prod_eq_zero_iff] at ha
      obtain ⟨i, -, hi⟩ := ha
      exact zpow_ne_zero _ (w2.1 i) hi
    · exact h (w1 _ (Y.kb.inv_mem a.2))
  have le := ai.cardinalMk_le_trdeg
  rw [functionFieldData_trdeg_eq, Cardinal.mk_fin] at le
  have tb := (ai.isTranscendenceBasis_of_trdeg_le_of_finite (by rwa [functionFieldData_trdeg_eq, Cardinal.mk_fin])).isAlgebraic_field
  have hW : Y.IsTranscendenceBasisValuation ∅ W t' := ⟨fun x hx => w1 x (mem_algebraicClosure_iff.2 ((al_empty_iff_isAlgebraic_base Y x).1 hx)), w2, by
    rwa [Finset.coe_empty, Set.empty_union]⟩
  have mt := w4 ∅ hW
  refine ⟨r3.trans (le_antisymm le hd), fun g hg => ?_⟩
  have kV : ∀ x, IsAlgebraic X.L x → x ∈ V := fun x hx => hV.1 x ((al_empty_iff_isAlgebraic_base X x).2 hx)
  have gG : g ∈ Ge X.F := (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic _ _).2 fun x hx => by
    have h1 : IsAlgebraic X.L (g x - x) := (hx.algHom (g.restrictScalars X.L : X.Ω →ₐ[X.L] X.Ω)).sub hx
    exact sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 (hg x (kV x hx))).resolve_right fun h => h (kV _ h1.inv))
  have ie : ∀ y : X.G, PreservesValuationSubring₂ V y → y ∈ Ge X.F → IsInertiaElement₃ V y := fun y h1 h2 x hx => by
    obtain ⟨c, hc, h⟩ := r1 x hx
    have e : y x - x = y (x - c) - (x - c) := by
      rw [map_sub, (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic _ _).1 h2 c ((al_empty_iff_isAlgebraic_base X c).1 hc)]; ring
    rw [e]
    exact V.valuation.map_sub_lt (by rwa [FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V y h1]) h
  have cm : ∀ d y : X.G, PreservesValuationSubring₂ V d → d ∈ Ge X.F → PreservesValuationSubring₂ V y → y ∈ Ge X.F → Commute d y := fun d y h1 h2 h3 h4 => by
    have : IsAlgClosure X.F X.Ω := ⟨inferInstance, inferInstance⟩
    have : CharZero X.F := algebraRat.charZero _
    refine (inn p X.F X.Ω V d y (fun c => kV _ ?_) h1 (ie y h3 h4)).2 fun z hz => (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic _ _).1 h2 z ?_
    · rw [← map_ratCast (algebraMap X.L X.Ω)]; exact isAlgebraic_algebraMap _
    · obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hz
      exact IsAlgebraic.of_pow hm (e ▸ isAlgebraic_one)
  by_contra hn
  let β : Y.G →* X.G := α.symm.toMulEquiv.toMonoidHom
  have := FinitelyGeneratedFields.geometricGroup_normal X.F
  obtain ⟨⟨S, hS, -, -, a, ha, b, hb, hab⟩, -⟩ := (kn p n Y (W.decompositionSubgroup Y.F)
    (W.decompositionSubgroup Y.F ⊓ (Ge X.F).comap β) ⟨cl.2.1, cl.2.2.imp (·.2) (·.2.1)⟩ (isClosed_decompositionSubgroup_of_isAlgebraic W)
    (sd Y ∅ W j t' hW).2).2 inf_le_left ((isClosed_decompositionSubgroup_of_isAlgebraic W).inter ((FinitelyGeneratedFields.isClosed_geometricGroup X.F).preimage α.symm.continuous))
    (by rw [Subgroup.inf_subgroupOf_left]; infer_instance)
    (fun h => hn (h ⟨(mem_decomposition_iff_preservesValuationSubring _ _).2 ((mt g).2 (algEquiv_ke_of_ie hg)), show α.symm (α g) ∈ Ge X.F by
      rwa [α.symm_apply_apply]⟩))
  have k : ∀ c ∈ S, PreservesValuationSubring₂ V (α.symm c) := fun c hc => (mt _).1 (by
    rw [α.apply_symm_apply]; exact (mem_decomposition_iff_preservesValuationSubring _ _).1 (hS hc).1)
  have e : α.symm a * α.symm b = α.symm b * α.symm a := cm _ _ (k a ha) (hS ha).2 (k b hb) (hS hb).2
  rw [← map_mul, ← map_mul] at e
  rw [α.symm.injective e] at hab
  exact hab (by simp)

example : OfC → ExistsCorrespondingValuation → ValuationIndependenceStatement → ResidueFieldValueGroupDimension → TameInertiaConjugation → DecompositionGroupOpenImage → NormalSubgroupsOfOpenImage → InertiaMapsToGeometricGroup := fun h a b c d e => (h.2.2.1 a b c d e).1

end ProPGrothendieck.Birational₂
