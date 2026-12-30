import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.BaseChange.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GeometricAutomorphisms.InnerActionNearIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Tower

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts Topology
open scoped Pointwise
theorem Ca_of_Ca_comp {p : ℕ} [Fact p.Prime] {k K Ω Q : Type} [Field k] [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra k Ω] [IsScalarTower k K Ω]
    {X : ClosedCurveField p} {J : Ω →+* X.Ω} {M : IntermediateField K Ω} {M' : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M → Q} {κ : Q → Q} {r : ProPGrothendieck.Ge M' → ProPGrothendieck.Ge M} {Z T : Set Ω} {s : Ω ≃ₐ[k] Ω} {s' : X.Au}
    (rs : Function.Surjective r) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z)) (z2 : ∀ z ∈ Z, ∀ u : ProPGrothendieck.Ge M, u.1 z ∈ Z) (z3 : ∀ u v : ProPGrothendieck.Ge M, (∀ z ∈ Z, u.1 z = v.1 z) → h u = h v) (e : adjoin K T = M)
    (f : ∀ z ∈ T, s z = z) (a : ∀ z ∈ Z, J (s z) = s' (J z)) (b : CarriesHomTo s' (h ∘ r) (κ ∘ h ∘ r)) : CarriesHomTo s h (κ ∘ h) := fun u => by
  obtain ⟨u, rfl⟩ := rs u
  obtain ⟨v', b1, b2⟩ := b u
  obtain ⟨v, hv⟩ := exists_conj_of_mapsTo_intermediateField s.toRingEquiv (e ▸ map_mem_adjoin_of_fix_generators (K := K) (S := T) (f := s.toRingEquiv) (fun c => (AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (k := K)
    ((((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap (A := Ω)).algHom s.toAlgHom).tower_top K)).imp fun _ => Eq.symm) f) (r u)
  refine ⟨v, hv, (congrArg κ (z3 _ _ fun z m => J.injective (s'.injective ?_))).trans b2⟩
  rw [hr, ← b1, ← a z m, ← hr, ← a _ (z2 z m v)]
  exact congrArg J (hv z).symm
theorem eq_one_over_subPadic_closure (bc : GroupInvariantUnderConstantChange) (zy : NoStableCyclicSubgroupClass) {p : ℕ} [Fact p.Prime] {k K Ω Q : Type} [Field k] [Field K] [IsAlgClosed K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k K] [Algebra.IsAlgebraic k K]
    [Algebra k Ω] [IsScalarTower k K Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {M : IntermediateField K Ω} {h : ProPGrothendieck.Ge M →* Q} (hp : p ≠ 2) (i : K →+* Qb p)
    (sp : ProPGrothendieck.IsSubPadic p k) (G : GaloisHomCondition p ∅ h) (na : ∃ x y : Q, x * y ≠ y * x) {N : Subgroup (MulAut Q)} (cN : ∀ n ∈ N, Continuous n) (iN : MulAut.conj.range ≤ N) (ri : MulAut.conj.range.relIndex N = 0)
    {S : Finset Ω} (hS : ∀ (s : Ω ≃ₐ[k] Ω) (κ : MulAut Q), (∀ z ∈ S, s z = z) → CarriesHomTo s h (⇑κ⁻¹ ∘ h) → ∀ n ∈ N, κ * n * κ⁻¹ ∈ N) {y : Q}
    (H : ∀ n ∈ N, ∃ q, q * n y * q⁻¹ ∈ (Subgroup.zpowers y).topologicalClosure) : y = 1 := by
  classical
  have : CharZero K := i.charZero
  have := G.1.2.2.2.1
  have d : Algebra.trdeg K Ω = 1 := by rw [← trdeg_add_eq K M, G.1.2.1, trdeg_eq_zero, add_zero]
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (by rw [G.1.2.1]; exact one_ne_zero) : Algebra.Transcendental K M).transcendental
  replace hx : Transcendental K x.1 := fun a => hx (isAlgebraic_iff.2 a)
  obtain ⟨-, Z, z1, z2, z3⟩ := exists_countable_set_determining_hom G
  obtain ⟨T, hT⟩ := G.1.1
  obtain ⟨X, ι, J, hJ, tx, R, fR, hR⟩ := exists_embedding_near_one_descends sp i d hx (z1.union (T ∪ S).countable_toSet)
  obtain ⟨C', r, G', rs, hr, -⟩ := exists_baseChange_curve_surjective_hom hJ d tx bc hp G
  obtain ⟨l', a1, a2⟩ := bc p K Ω Q M ∅ h hp ⟨ι⟩ G (Qb p) X.Ω ι J _ ∅ ⟨.id _⟩ hJ rfl ⟨G'.1.1, G'.1.2.1, G'.1.2.2.1, G'.1.2.2.2.1, Set.finite_empty⟩ fun V _ => by simp
  have el : h.comp r = l' := MonoidHom.ext fun u => (a2 u).elim fun v o =>
    (congrArg h (Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr u z).trans (o.1 z))))).trans o.2
  rw [← el] at a1
  refine zy p X.Ω Q _ (h.comp r) N y (fR.toFinset ∪ (T ∪ S).image J) ⊤ hp a1 na cN iN ri (fun s₀ κ m b => ?_) fun n m _ => H n m
  have m' : ∀ z ∈ fR.toFinset ∪ (T ∪ S).image J, s₀.symm z = z := fun z o => s₀.symm_apply_eq.2 (m z o).symm
  obtain ⟨s, a⟩ := hR s₀.symm (mem_Fx_iff_forall_apply_eq.2 fun z o => m' z (Finset.mem_union_left _ (fR.mem_toFinset.2 o)))
  have f : ∀ z ∈ T ∪ S, s z = z := fun z y => J.injective ((a z (.inr y)).trans (m' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem J y))))
  refine hS s κ (fun z y => f z (Finset.mem_union_right _ y)) (Ca_of_Ca_comp rs hr z2 z3 hT (fun z y => f z (Finset.mem_union_left _ y)) (fun z y => a z (.inl y)) fun u => ?_)
  obtain ⟨v, b1, b2⟩ := b u
  exact ⟨v, fun z => s₀.eq_symm_apply.2 (by rw [← b1, s₀.apply_symm_apply]), κ.symm_apply_eq.2 b2⟩
theorem YB_of_BC_ZY (_hY : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ KoszulCocycleRows ∧ KernelValuesFinrank) (_gs : SubPadicGaloisFieldClass) (_sm : TrivialCentraliserInfiniteImageUp) (bc : GroupInvariantUnderConstantChange) (zy : NoStableCyclicSubgroupClass) : StableClassOverGaloisExtension := by
  rintro p _ P K Ω _ _ _ _ _ L _ _ p2 - ⟨k, _, _, _, sp⟩ fg d - ⟨x, y, ab⟩ rfl iu U z hz H
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic k (algebraicClosure K Ω) := .trans k K _
  have : IsScalarTower k (algebraicClosure K Ω) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨ι⟩ := (inH.emb p (algebraicClosure K Ω) k sp).1
  have := isGalois_of_isAlgClosed_of_charZero L
  have := compactSpace_Ge L
  obtain ⟨E, _, _, _, _, j, -, jc, js, jk, -⟩ := exists_source_group_factorization (C := (∅ : Set (ValuationSubring L))) (p := p) (φ := (1 : _ →* Ω ≃ₐ[L] Ω)) continuous_const fun _ _ => rfl
  obtain ⟨D, ρ, cv, r1, r2, e, -⟩ := exists_curve_over_closed_constants (p := p) fg d Set.finite_empty
  have := cv.2.2.2.1
  have := compactSpace_Ge (CurvesBelowTowersStatements.GeometricFunctionField L)
  let ψ := MulEquiv.ofBijective ρ ⟨fun u v o => Subtype.ext (AlgEquiv.ext fun x => by rw [← e, ← e, o]), r2⟩
  obtain ⟨h, G, hh⟩ := exists_gk_hom_to_map (D := ∅) jc jk ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, Set.finite_empty⟩ ψ r1
    (mem_nu_iff_map_mem_nu ψ r1 (r1.continuous_symm_of_equiv_compact_to_t2 (f := ψ.toEquiv)) e fun _ _ => Iff.rfl)
  have n0 := Ge_normal₃ L
  have := n0.map j js
  have cQ : IsCompact ((ProPGrothendieck.Ge L).map j : Set E) := (isCompact_iff_compactSpace.2 ‹CompactSpace (ProPGrothendieck.Ge L)›).image jc
  rw [HasInfiniteOuterImage₂] at iu
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L ∅ Fact.out] at ab
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L ∅ Fact.out, ← jk] at iu H ⊢
  set κ := (MulAut.conjNormal (H := (ProPGrothendieck.Ge L).map j)).comp j with hκ
  have na : (⟨_, x.1, x.2, rfl⟩ * ⟨_, y.1, y.2, rfl⟩ : (ProPGrothendieck.Ge L).map j) ≠ ⟨_, y.1, y.2, rfl⟩ * ⟨_, x.1, x.2, rfl⟩ := fun a => ab (by
    have : j x * j y = j y * j x := congrArg Subtype.val a
    rw [← Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective, ← jk, MonoidHom.mem_ker]
    simp [this])
  obtain ⟨S, hS⟩ := near_one_almost_commutes k fg U U.mem_nhds_one
  refine congrArg Subtype.val (eq_one_over_subPadic_closure bc zy p2 ι sp G ⟨_, _, na⟩ (N := (ProPGrothendieck.Ge L ⊔ U).map κ) (S := S) (y := ⟨_, z, hz, rfl⟩) ?_ ?_ ?_ (fun s κ' hs c => ?_) ?_)
  · rintro _ ⟨a, -, rfl⟩
    exact continuous_conjNormal₃ _ _
  · rintro _ ⟨⟨_, u, m, rfl⟩, rfl⟩
    exact ⟨u, Subgroup.mem_sup_left m, MulAut.conjNormal_val (H := (ProPGrothendieck.Ge L).map j) (h := ⟨_, u, m, rfl⟩)⟩
  · rw [← Subgroup.relIndex_comap]
    by_contra n
    let I := ((ProPGrothendieck.Ge L).map j ⊔ Subgroup.centralizer ((ProPGrothendieck.Ge L).map j : Set E)).comap j
    have le : MulAut.conj.range.comap κ ≤ I := fun a ⟨q, e⟩ => by
      rw [Subgroup.mem_comap, ← mul_inv_cancel_left q.1 (j a)]
      refine Subgroup.mul_mem_sup q.2 fun x m => ?_
      have : q.1 * x * q.1⁻¹ = j a * x * (j a)⁻¹ := congrArg (fun f : MulAut ((ProPGrothendieck.Ge L).map j) => (f ⟨x, m⟩).1) e
      rw [eq_mul_inv_iff_mul_eq] at this
      rw [mul_assoc, ← this]
      group
    have cl : IsClosed (I : Set (Ω ≃ₐ[L] Ω)) := by
      refine IsClosed.preimage jc (t := ((ProPGrothendieck.Ge L).map j ⊔ Subgroup.centralizer ((ProPGrothendieck.Ge L).map j : Set E) : Subgroup E)) ?_
      rw [Subgroup.normal_mul]
      exact (Set.isClosed_centralizer _).mul_left_of_isCompact cQ
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    have f1 : (ProPGrothendieck.Ge L ⊔ U).index ≠ 0 := fun o => Subgroup.index_ne_zero_of_finite (H := U.toSubgroup) (zero_dvd_iff.1 (o ▸ Subgroup.index_dvd_of_le le_sup_right))
    have : I.FiniteIndex := ⟨fun o => mul_ne_zero n f1 (by
      rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right]
      exact zero_dvd_iff.1 (o ▸ Subgroup.index_dvd_of_le (inf_le_left.trans le)))⟩
    obtain ⟨s, m, o⟩ := iu ⟨I, I.isOpen_of_isClosed_of_finiteIndex cl⟩
    obtain ⟨_, ⟨t, t0, rfl⟩, c, c0, e⟩ := Subgroup.mem_sup_of_normal_left.1 (show j s ∈ _ from m)
    obtain ⟨u, u0, o⟩ := o t⁻¹ (inv_mem t0)
    refine o ?_
    simp only [MonoidHom.mem_ker, map_mul, map_inv, ← e, inv_mul_cancel_left, ← c0 _ ⟨u, u0, rfl⟩]
    group
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨w, w0, w1⟩ := hS s.symm (fun z o => s.symm_apply_eq.2 (hs z o).symm) a
    refine ⟨w * a, mul_mem (Subgroup.mem_sup_right w0) m, ?_⟩
    have := conj_conjNormal_eq_conjNormal ψ e s.injective h hh c (a := w * a) (a' := a) fun x => s.symm_apply_eq.1 (by rw [← w1, s.symm_apply_apply])
    change MulAut.conjNormal (j _) = _ * MulAut.conjNormal (j _) * _
    rw [← this]
    group
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨g, g0, s, s0, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 m
    obtain ⟨t, t0, o⟩ := H s s0
    refine ⟨⟨_, t * g⁻¹, mul_mem t0 (inv_mem g0), rfl⟩, ?_⟩
    change _ ∈ closure _
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have := map_mem_closure (t := Subtype.val '' (Subgroup.zpowers (⟨_, z, hz, rfl⟩ : (ProPGrothendieck.Ge L).map j) : Set ((ProPGrothendieck.Ge L).map j))) jc o fun b hb => by
      obtain ⟨_, ⟨n, rfl⟩, c, c0, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hb
      exact ⟨_, ⟨n, rfl⟩, by simp [MonoidHom.mem_ker.1 c0]⟩
    rw [Set.mem_preimage]
    rwa [show j (t * s * z * (t * s)⁻¹) = j (t * g⁻¹) * (j (g * s) * j z * (j (g * s))⁻¹) * (j (t * g⁻¹))⁻¹ by simp [mul_assoc]] at this
end ProPGrothendieck.HyperbolicCurves
