import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ArithmeticGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FunctionWithOnePole
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
theorem mem_inter_pIndex_normal_of_mulEquiv {G H : Type} [Group G] [Group H] (ψ : G ≃* H) (p : ℕ) {O R : Subgroup G → Prop} {O' R' : Subgroup H → Prop}
    (o : ∀ N, O (N.comap ψ.toMonoidHom) ↔ O' N) (r : ∀ N, R (N.comap ψ.toMonoidHom) ↔ R' N) (γ : G) :
    (∀ N : Subgroup G, N.Normal → O N → (∃ e, N.index = p ^ e) → R N → γ ∈ N) ↔
      ∀ N : Subgroup H, N.Normal → O' N → (∃ e, N.index = p ^ e) → R' N → ψ γ ∈ N := by
  refine ⟨fun h N n a i u => h (N.comap ψ.toMonoidHom) (n.comap _) ((o N).2 a) ?_ ((r N).2 u), fun h N n a i u => ?_⟩
  · rwa [Subgroup.index_comap_of_surjective _ ψ.surjective]
  · have e : (N.comap ψ.symm.toMonoidHom).comap ψ.toMonoidHom = N := by
      ext x
      simp
    have := h (N.comap ψ.symm.toMonoidHom) (n.comap _) ((o _).1 (by rwa [e]))
      (by rwa [Subgroup.index_comap_of_surjective _ ψ.symm.surjective]) ((r _).1 (by rwa [e]))
    simpa using this
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (M : IntermediateField (Qb p) X.Ω)
def geometricGroupEquiv₂ : (X.Ω ≃ₐ[M] X.Ω) ≃* ProPGrothendieck.Ge M where
  toFun γ := ⟨γ, (mem_Ge_iff_fixes_algebraic M γ).2 fun x hx => by
    obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 hx
    exact γ.commutes (algebraMap (Qb p) M a)⟩
  invFun u := u.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem continuous_geometricGroupEquiv : Continuous (geometricGroupEquiv₂ M) := continuous_id.subtype_mk _
variable {M}
theorem inertia_iff_decomposition {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (γ : X.Ω ≃ₐ[M] X.Ω) : (∀ x ∈ V, V.valuation (γ x - x) < 1) ↔ ∀ z, z ∈ V ↔ γ z ∈ V := by
  refine ⟨fun h z => ⟨fun m => ?_, fun m => by_contra fun n => ?_⟩, fun h x m => ?_⟩
  · simpa using add_mem ((V.valuation_le_one_iff _).1 (h z m).le) m
  · have a : V.valuation z⁻¹ < 1 := Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr (by rwa [inv_inv]))
    have := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 a.le)) a
    rw [sub_add_cancel, Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at this
    exact this.elim (fun e => n (e ▸ zero_mem _)) fun e => e m
  · have a := valuation_sub_placeValue_lt_one v m
    have b : V.valuation (γ x - X.c (X.ev V x)) < 1 := by
      rw [← show γ (X.c (X.ev V x)) = X.c (X.ev V x) from γ.commutes (algebraMap (Qb p) M _), ← map_sub, Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀, ← h, map_eq_zero]
      exact Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 a
    simpa using V.valuation.map_sub_lt b a
variable [Algebra.IsAlgebraic M X.Ω]
theorem geometricGroupEquiv_mem_maxProPUnramifiedKernel_iff (γ : X.Ω ≃ₐ[M] X.Ω) : CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p (∅ : Finset (Place (Qb p) M)) γ ↔ geometricGroupEquiv₂ M γ ∈ MaxProPUnramifiedKernel M ∅ p := by
  simp only [MaxProPUnramifiedKernel, Subgroup.mem_sInf, Set.mem_ofPred_eq, and_imp]
  refine mem_inter_pIndex_normal_of_mulEquiv (geometricGroupEquiv₂ M) p (fun N => ⟨fun h => h.preimage continuous_subtype_val, fun h => h.preimage (continuous_geometricGroupEquiv M)⟩) (fun N => ⟨fun h V v _ s k => ?_, fun h b V δ _ k => ?_⟩) γ
  · obtain ⟨b, hb⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 (Pl_Qb_iff_Pl_padic.1 v)
    exact h b V s.1 (by simp) ⟨hb, (inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) _).1 k⟩
  · have v := (pl_iff_exists_place_comap_eq₂ (L := M) V).2 ⟨b, k.1⟩
    exact h V (Pl_Qb_iff_Pl_padic.2 v) (by simp) _ ((inertia_iff_decomposition v δ).2 k.2)
theorem algEquivMulEquivFixing_mem_of_stabilizers (γ : X.Ω ≃ₐ[M] X.Ω) : CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p (∅ : Finset (Place (Qb p) M)) γ ↔ ∀ N : Subgroup (X.PointwiseFixingSubgroup M), N.Normal →
    (∃ S : Set X.Ω, S.Finite ∧ (X.PointwiseFixingSubgroup S).subgroupOf _ ≤ N) → (∃ j, N.index = p ^ j) → (∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s : X.PointwiseFixingSubgroup M, s.1 • V = V → s ∈ N) → algEquivMulEquivFixing X M γ ∈ N := by
  refine mem_inter_pIndex_normal_of_mulEquiv (algEquivMulEquivFixing X M) p isOpen_preimage_algEquivMulEquivFixing_iff (fun N => ⟨fun h V v s k => ?_, fun h b V δ _ k => ?_⟩) γ
  · obtain ⟨b, hb⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 v
    exact h b V ((algEquivMulEquivFixing X M).symm s) (by simp) ⟨hb, fun z => (smul_valuationSubring_eq_iff₂.1 k z).symm⟩
  · exact h V ((pl_iff_exists_place_comap_eq₂ (L := M) V).2 ⟨b, k.1⟩) _ (smul_valuationSubring_eq_iff₂.2 fun z => (k.2 z).symm)
omit [Algebra.IsAlgebraic M X.Ω] in
theorem gn_of_gq {Y : ClosedProPSurfaceGroup p} {h : ProPGrothendieck.Ge M →* Y.Q} (q : IsCompleteCurveProPGroup p h) : IsFunctionFieldOfGenus (Qb p) M Y.g := by
  obtain ⟨⟨⟨s, hs⟩, d, -, al, -⟩, c, o, k⟩ := q
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (d ▸ one_ne_zero)).transcendental
  replace ht : Transcendental (Qb p) (t : X.Ω) := (transcendental_algebraMap_iff (algebraMap M X.Ω).injective).2 ht
  have := isAlgebraic_adjoin_transcendental ht
  obtain ⟨n, g⟩ := exists_genus_of_adjoin_finset _ ht s M hs t.2
  have e : ∀ γ, h (geometricGroupEquiv₂ M γ) = 1 ↔ _ := fun γ => by rw [← MonoidHom.mem_ker, k, ← geometricGroupEquiv_mem_maxProPUnramifiedKernel_iff]
  rwa [(genus_eq_iff_ker_le_unramifiedKernel ⟨RingHom.id _⟩ g (presentation_of_isProPSurfaceGroup Y.sf) (h.comp (geometricGroupEquiv₂ M).toMonoidHom) (c.comp (continuous_geometricGroupEquiv M)) (o.comp (geometricGroupEquiv₂ M).surjective)
    fun γ => (e γ).2).2 fun γ => (e γ).1]
theorem curveRestriction_T0 : T0 := fun p _ Y X M h q => by
  classical
  have g := gn_of_gq q
  obtain ⟨⟨-, -, -, al, -⟩, c, o, k⟩ := q
  obtain ⟨t, B, ht, -, -, -, hu⟩ := smallDegreeCoordinate_holds (Qb p) M Y.g ∅ g Set.finite_empty
  let ψ : X.PointwiseFixingSubgroup M ≃* ProPGrothendieck.Ge M := (algEquivMulEquivFixing X M).symm.trans (geometricGroupEquiv₂ M)
  let π : X.Au → Y.Q := fun s => if m : s ∈ X.PointwiseFixingSubgroup M then h (ψ ⟨s, m⟩) else 1
  have h1 : ∀ s : X.PointwiseFixingSubgroup M, π s = h (ψ s) := fun s => dif_pos s.2
  have h2 : ∀ (u : ProPGrothendieck.Ge M) (s : X.Au), (∀ x, s x = u.1 x) → π s = h u := fun u s e => by
    obtain ⟨s', rfl⟩ := ψ.surjective u
    obtain rfl : s = s'.1 := AlgEquiv.ext e
    exact h1 s'
  have g2 := Y.sf.1
  refine ⟨{
    X := X, t := t, B := insert 0 B, r := 0, k := 0, M := fun _ => M, π := fun _ => π, gv := fun _ => Y.g, u := 1, vx := 0
    P := fun b => b.1.elim0, e := 0, y := 1, τ := 1
    tr := (transcendental_algebraMap_iff (algebraMap M X.Ω).injective).2 ht
    fin := ⟨B.finite_toSet.insert 0, 0, by simp⟩, curveCondition := fun _ => ⟨t.2, g⟩
    mul := fun _ s a s' a' => by
      rw [h1 ⟨s, a⟩, h1 ⟨s', a'⟩, ← map_mul, ← map_mul]
      exact h1 (⟨s, a⟩ * ⟨s', a'⟩)
    con := fun _ N => by
      obtain ⟨T, f, l⟩ := (isOpen_preimage_algEquivMulEquivFixing_iff ((N.toSubgroup.comap h).comap ψ.toMonoidHom)).1 (N.isOpen.preimage (c.comp (continuous_geometricGroupEquiv M)))
      refine ⟨T, f, fun s a => ?_⟩
      have m := Fx_le_Fx_of_subset Set.subset_union_right a
      rw [h1 ⟨s, m⟩]
      exact l (x := ⟨s, m⟩) (Fx_le_Fx_of_subset Set.subset_union_left a)
    et := fun _ V v s a e => by
      obtain ⟨b, hb⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 v.1
      have u := hu b (X.ev V t) (fun m => v.2.2 (.inr m)) ((place_valuation_lt_one_iff_of_comap_eq hb _).2 (valuation_sub_placeValue_lt_one v.1 v.2.1))
      obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 a
      refine mem_fixing_of_uniformizer_of_smul_eq v.1 (fun z => u.1 (Subtype.ext z)) ((un_iff_isUnif g hb _).2 u) (mem_Fx_insert_Cs_iff.2 ⟨?_, a2⟩) e
      change s (t - X.c _) = t - X.c _
      rw [map_sub, a1, a2]
    ker := fun _ s => by
      rw [h1, ← MonoidHom.mem_ker, k]
      refine ((geometricGroupEquiv_mem_maxProPUnramifiedKernel_iff ((algEquivMulEquivFixing X M).symm s)).symm.trans (algEquivMulEquivFixing_mem_of_stabilizers _)).trans ?_
      simp only [IsEmpty.forall_iff, forall_const, MulEquiv.apply_symm_apply]
    sep := fun b => b.1.elim0, marking₂ := fun b => b.1.elim0, edge := fun i => i.elim0
    conn := fun φ _ l _ v v' f f' => by
      obtain ⟨s, e⟩ := (o.comp ψ.surjective) (f⁻¹ * f')
      have := l v f s s.2
      rw [h1, show h (ψ s) = _ from e, mul_inv_cancel_left] at this
      rw [← this, Subsingleton.elim (α := Fin 1) v v']
    cnt := by simp
    stb := fun _ => by omega
    sur := fun _ _ _ => ⟨0, fun _ => IsLocallyConstant.const _, fun _ _ _ _ => rfl, fun i => i.elim0⟩ }, AlgEquiv.refl, rfl, fun _ => Iff.rfl, fun u s e => ?_⟩
  exact h2 u s e
end ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
