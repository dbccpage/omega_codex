import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.SourceGroup.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Topology
theorem exists_isClosed_inertia_subgroup {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (V : ValuationSubring Ω) :
    ∃ I : Subgroup (Ω ≃ₐ[L] Ω), IsClosed (I : Set (Ω ≃ₐ[L] Ω)) ∧ ∀ t, t ∈ I ↔ ∀ y ∈ V, V.valuation (t y - y) < 1 := by
  refine ⟨⟨⟨⟨{t | ∀ y ∈ V, V.valuation (t y - y) < 1}, fun {a b} ha hb y m => ?_⟩, fun y _ => by simp⟩, fun {t} h y m => ?_⟩, ?_, fun _ => .rfl⟩
  · have : b y ∈ V := by
      rw [← sub_add_cancel (b y) y]
      exact add_mem ((V.valuation_le_one_iff _).1 (hb y m).le) m
    rw [AlgEquiv.mul_apply, ← sub_add_sub_cancel _ (b y)]
    exact V.valuation.map_add_lt (ha _ this) (hb y m)
  · obtain ⟨w, rfl⟩ := t.surjective y
    have e : t⁻¹ (t w) = w := t.symm_apply_apply w
    rw [e, Valuation.map_sub_swap]
    refine h w (by_contra fun n => ?_)
    have w0 : w ≠ 0 := fun z => n (z ▸ zero_mem _)
    have a : V.valuation w⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 fun z => n ((V.valuation_le_one_iff _).1 z))
    have b := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 a.le)) a
    rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using w0))] at b
    exact b.not_ge ((V.valuation_le_one_iff _).2 m)
  · change IsClosed {t : Ω ≃ₐ[L] Ω | ∀ y ∈ V, V.valuation (t y - y) < 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => ⟨SurfaceActionWeightCriterion.isLocallyConstant_algEquiv_apply₄ y {z | V.valuation (z - y) < 1}ᶜ⟩
set_option linter.unusedVariables false in
theorem infiniteImageNonInertialCase_of_inertiaElementCriterion (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (ac2 : ClosedAbelianProcyclic) (ya : InertiaElementCriterion) (nn : NN) : InfiniteImageNonInertialCase := by
  intro p _ k K Ω E _ _ _ _ _ _ _ _ L L' C C' _ _ _ _ φ j p2 sp cv cv' jc js jk na φc φn cmp inf ni
  refine nn p k K Ω E L L' C C' φ j p2 sp cv cv' jc js jk (by_contra fun ab => ?_) φc φn cmp inf
  push Not at ab
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := cv.2.2.2.1
  have := cv'.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero L
  have := isGalois_of_isAlgClosed_of_charZero L'
  obtain ⟨ι⟩ := (gs p K K ⟨k, _, _, inferInstance, sp⟩).1
  obtain ⟨M, D, ψ, n1, n2, -, n3, -⟩ := exists_curve_over_algebraicClosure_nu_iff p cv'
  obtain ⟨h, H, -⟩ := exists_gk_hom_to_map jc jk n1 ψ n2 n3
  have mem : ∀ (a : Ω ≃ₐ[L] Ω) (b : Ω ≃ₐ[L'] Ω), (∀ x, IsAlgebraic K x → a x = b x) → φ a * (j b)⁻¹ ∈ (ProPGrothendieck.Ge L').map j := fun a b h => by
    obtain ⟨t, ht⟩ := js (φ a)
    refine ⟨t * b⁻¹, (hm_mem _).2 fun x m => ?_, by rw [map_mul, map_inv, ht]⟩
    rw [AlgEquiv.mul_apply, ← cmp a t ht.symm _ (isAlgebraic_algEquiv_apply₂ _ m), h _ (isAlgebraic_algEquiv_apply₂ _ m)]
    exact b.apply_symm_apply x
  have le : (ProPGrothendieck.Ge L).map φ ≤ (ProPGrothendieck.Ge L').map j := by
    rintro _ ⟨a, m, rfl⟩
    simpa using mem a 1 ((hm_mem a).1 m)
  have cl : IsClosed ((ProPGrothendieck.Ge L).map φ : Set E) := ((isClosed_Ge L).isCompact.image φc).isClosed
  obtain ⟨x, hx⟩ := ac2 p _ Ω _ M D h p2 ⟨ι.comp (IsAlgClosed.lift (R := K) (M := AlgebraicClosure K) (S := algebraicClosure K Ω)).toRingHom⟩ H
    (by
      obtain ⟨a, ha, b, hb, n⟩ := na
      exact ⟨⟨_, a, ha, rfl⟩, ⟨_, b, hb, rfl⟩, fun e => n (by simpa using congrArg Subtype.val e)⟩)
    (((ProPGrothendieck.Ge L).map φ).subgroupOf _) (cl.preimage continuous_subtype_val) (by
      rintro ⟨_, _⟩ ⟨a, ha, rfl⟩ ⟨_, _⟩ ⟨b, hb, rfl⟩
      exact Subtype.ext (by simpa using ab a ha b hb))
  have x1 : x.1 ∈ (ProPGrothendieck.Ge L).map φ := hx.le (subset_closure (Subgroup.mem_zpowers x))
  have x2 : (ProPGrothendieck.Ge L).map φ ≤ (Subgroup.zpowers x.1).topologicalClosure := fun a m =>
    map_mem_closure continuous_subtype_val (hx.ge (show (⟨a, le m⟩ : (ProPGrothendieck.Ge L').map j) ∈ ((ProPGrothendieck.Ge L).map φ).subgroupOf _ from m)) (by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, by simp⟩)
  have iu : HasInfiniteOuterImage₂ {p} L' C' := fun U => by
    by_contra! n
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    rw [← Subgroup.index_comap_of_surjective _ js] at inf
    refine Subgroup.index_ne_zero_of_finite (H := U.toSubgroup) (Nat.eq_zero_of_zero_dvd (inf ▸ Subgroup.index_dvd_of_le fun s m => ?_))
    obtain ⟨t, tm, h⟩ := n s m
    rw [Subgroup.mem_comap, ← inv_mul_cancel_left t s, map_mul]
    refine Subgroup.mul_mem_sup ⟨_, inv_mem tm, rfl⟩ ?_
    rintro _ ⟨u, o, rfl⟩
    have := h u o
    rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L' C' Fact.out, ← jk, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  obtain ⟨V, pl, t, ti, tx⟩ := (ya p K Ω E L' C' j p2 ⟨k, _, _, inferInstance, sp⟩ cv' jc js jk na iu x.1 x.2).2 ⟨⊤, fun e _ => by
    obtain ⟨b, rfl⟩ := js e
    obtain ⟨a, ha⟩ := (restrictionToConstantsOpenSurjective_holds K Ω L C cv).2.2.2.1 ((b.restrictScalars K).restrictNormal _)
    refine ⟨_, mem a b fun x m => (ha ⟨x, mem_algebraicClosure_iff.2 m⟩).trans ((b.restrictScalars K).restrictNormal_commutes (algebraicClosure K Ω) _), x2 ?_⟩
    obtain ⟨u, m, e⟩ := x1
    exact ⟨_, (Ge_normal₃ L).conj_mem u m a, by simp [e]⟩⟩
  obtain ⟨I, ic, hI⟩ := exists_isClosed_inertia_subgroup (L := L') V
  obtain ⟨y, m, hy⟩ := ni V pl
  obtain ⟨s, s1, s2⟩ := Subgroup.topologicalClosure_minimal (s := Subgroup.zpowers x.1) (t := I.map j) (Subgroup.zpowers_le.2 ⟨t, (hI t).2 ti, tx⟩)
    (ic.isCompact.image jc).isClosed (x2 ⟨y, m, rfl⟩)
  exact hy s ((hI s).1 s1) s2
end ProPGrothendieck.HyperbolicCurves
