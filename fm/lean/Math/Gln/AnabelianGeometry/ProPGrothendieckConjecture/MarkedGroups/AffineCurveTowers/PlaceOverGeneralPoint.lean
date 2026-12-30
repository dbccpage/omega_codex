import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.DiscreteValuationCase

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField ProPGrothendieck.SenTheoryCharts AlgebraicIndependent Polynomial
open scoped Pointwise
section
variable {Ω : Type} [Field Ω] [CharZero Ω]
theorem fg_mem {S : Set Ω} {z : Ω} : z ∈ (matroid ℚ Ω).closure S ↔ IsAlgebraic (Algebra.adjoin ℚ S) z := by
  rw [matroid_closure_eq]; rfl
theorem fg_cl (F : Type) [Field F] [Algebra F Ω] {z : Ω} : z ∈ (matroid ℚ Ω).closure (Set.range (algebraMap F Ω)) ↔ IsAlgebraic F z := by
  have : CharZero F := (algebraMap F Ω).charZero
  let f : F →+* Algebra.adjoin ℚ (Set.range (algebraMap F Ω)) := (algebraMap F Ω).codRestrict _ fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  have s : Function.Surjective f := fun y =>
    (Algebra.adjoin_le (S := (algebraMap F Ω).toRatAlgHom.range) (fun _ h => h) y.2).imp fun _ h => Subtype.ext h
  exact fg_mem.trans ⟨fun h => IsAlgebraic.of_ringHom_of_comp_eq f (RingHom.id Ω) h s Function.injective_id rfl, fun h => h.ringHom_of_comp_eq f (RingHom.id Ω) f.injective rfl⟩
theorem fg_map {S : Set Ω} (φ : Ω →+* Ω) (h : ∀ z ∈ S, φ z = z) {z : Ω} (m : z ∈ (matroid ℚ Ω).closure S) : φ z ∈ (matroid ℚ Ω).closure S :=
  fg_mem.2 ((fg_mem.1 m).ringHom_of_comp_eq (RingHom.id _) φ Function.injective_id (RingHom.ext fun y =>
    (Algebra.adjoin_le (S := AlgHom.equalizer φ.toRatAlgHom (.id ℚ Ω)) h y.2).symm))
theorem fg_fld (S : Set Ω) : ∃ k : Subfield Ω, k = (matroid ℚ Ω).closure S :=
  ⟨(algebraicClosure (adjoin ℚ S) Ω).toSubfield, Set.ext fun _ => mem_algebraicClosure_iff.trans (isAlgebraic_adjoin_iff.trans fg_mem.symm)⟩
theorem fg_cnt {S : Set Ω} (h : S.Countable) : ((matroid ℚ Ω).closure S).Countable := by
  have := h.to_subtype
  have : Countable (Algebra.adjoin ℚ S) := Cardinal.mk_le_aleph0_iff.1 ((Algebra.cardinalMk_adjoin_le ℚ S).trans (by simp))
  exact (Algebraic.countable (Algebra.adjoin ℚ S) Ω).mono fun _ => fg_mem.1
omit [CharZero Ω] in
theorem fg_aut {K : Type} [Field K] [Algebra K Ω] [IsAlgClosed Ω] {x y : Ω} (h : Transcendental K x) (h' : Transcendental K y) (a : Algebra.IsAlgebraic K⟮x⟯ Ω) (a' : Algebra.IsAlgebraic K⟮y⟯ Ω) :
    ∃ g : Ω ≃ₐ[K] Ω, g x = y := by
  have : IsAlgClosure K⟮x⟯ Ω := ⟨inferInstance, a⟩
  have : IsAlgClosure K⟮y⟯ Ω := ⟨inferInstance, a'⟩
  let ε := (RatFunc.algEquivOfTranscendental x h).symm.trans (RatFunc.algEquivOfTranscendental _ h')
  let g := IsAlgClosure.equivOfEquiv Ω Ω ε.toRingEquiv
  have h0 : ∀ y, g (algebraMap _ _ y) = algebraMap _ _ (ε y) := IsAlgClosure.equivOfEquiv_algebraMap _ _ _
  refine ⟨.ofRingEquiv (f := g) fun a => (h0 (algebraMap _ _ a)).trans (by rw [ε.commutes]; rfl), show g x = y from ?_⟩
  have := h0 (RatFunc.algEquivOfTranscendental x h RatFunc.X)
  simpa [ε] using this
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω}
theorem fg_in (F : Type) [Field F] [Algebra F (Qb p)] [Algebra F X.Ω] [IsScalarTower F (Qb p) X.Ω] {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) (h : Transcendental F (X.ev V t))
    {z : X.Ω} (a : IsAlgebraic F⟮t⟯ z) : z ∈ V := by
  refine ProSigmaSurfaceGroups.mem_valuationSubring_of_isAlgebraic (A := F⟮t⟯) V (fun ⟨w, hw⟩ => show w ∈ V from ?_) a
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F w).1 hw
  by_cases e : s = 0
  · simp [e]
  rw [← aeval_map_algebraMap (Qb p), ← aeval_map_algebraMap (Qb p) t s]
  exact (value_aeval_div v m _ fun o => h ⟨s, e, by rwa [eval_map_algebraMap] at o⟩).1
theorem fg_neg (h : Transcendental (Qb p) t) : ∃ V ∈ X.PP t {0}, ∃ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃, s • V = V ∧ s t = -t := by
  have h' : Transcendental (Qb p) (-t) := fun a => h (neg_neg t ▸ a.neg)
  obtain ⟨g, e⟩ := fg_aut h h' (isAlgebraic_adjoin_transcendental h) (isAlgebraic_adjoin_transcendental h')
  have c : ∀ a, g (X.c a) = X.c a := g.commutes
  let s : X.Au := g.restrictScalars ℚ_[p]
  obtain ⟨V, v⟩ := PP_singleton_nonempty h 0
  have e' : s (-t) = t := by rw [map_neg, show s t = -t from e, neg_neg]
  obtain ⟨d, hd, k⟩ := exists_smul_eq_of_mem_PP_singleton h (V := s • V) ⟨Pl_smul_valuationSubring v.1 s, e' ▸ apply_mem_smul_valuationSubring_iff.2 (neg_mem v.2.1), by
    rw [← e', ev_smul_apply_of_fixes_c v.1 c (neg_mem v.2.1), place_ev_neg v.1 v.2.1, v.2.2]; simp⟩ v
  obtain ⟨d1, d2⟩ := mem_Fx_insert_Cs_iff.1 hd
  exact ⟨V, v, d * s, mem_Fx_iff_forall_apply_eq.2 (by rintro _ ⟨a, rfl⟩; exact (congrArg d (c a)).trans (d2 a)), by rw [mul_smul, k], (congrArg d e).trans (by rw [map_neg, d1])⟩
theorem fg_holds : ExistsGeneralConstants := by
  intro p _ X hp t C n ht hC
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.Ω).injective
  let M := matroid ℚ X.Ω
  have sb : ∀ S, S ⊆ M.closure S := fun S => M.subset_closure S (Set.subset_univ _)
  obtain ⟨B, hB⟩ := M.exists_isBasis (Set.range (algebraMap ℚ_[p] X.Ω)) (Set.subset_univ _)
  have cB : M.closure B = X.ConstantField₃ := hB.closure_eq_closure.trans (Set.ext fun _ => (fg_cl _).trans isAlgebraic_padic_iff_mem_Cs)
  have tB : t ∉ M.closure B := fun h => ht (isAlgebraic_Qb_iff_mem_Cs.2 (cB ▸ h))
  have iB : M.Indep (insert t B) := hB.indep.insert_indep_iff.2 (.inl ⟨trivial, tB⟩)
  have sp : ∀ z, z ∈ M.closure (insert t B) := fun z => by
    obtain ⟨k, hk⟩ := fg_fld (insert t B)
    refine M.closure_subset_closure_of_subset_closure ?_ ((fg_cl (Qb p)⟮t⟯).2 ((isAlgebraic_adjoin_transcendental ht).isAlgebraic z))
    rintro _ ⟨y, rfl⟩
    exact hk.le ((adjoin_simple_le_iff (K := k.toIntermediateField fun a => hk.ge (M.closure_subset_closure (Set.subset_insert _ _) (cB.ge ⟨a, rfl⟩)))).2 (hk.ge (sb _ (.inl rfl))) y.2)
  choose I I1 I2 _ I3 using fun z => Matroid.exists_mem_finite_closure_of_mem_closure (sp z)
  have inf : (B \ ⋃ z ∈ C, I z).Infinite := fun f => by
    have := ((fg_cnt ((f.countable.union (hC.biUnion fun z _ => (I2 z).countable)).mono (Set.subset_sdiff_union _ _))).mono hB.subset_closure).preimage_of_injOn
      (algebraMap ℚ_[p] X.Ω).injective.injOn
    rw [Set.preimage_range, Set.countable_univ_iff, ← Cardinal.mk_le_aleph0_iff] at this
    exact this.not_gt (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]))
  let b := inf.natEmbedding
  choose a ha using fun c : Fin n => hB.subset (b c).2.1
  refine ⟨a, fun c α hα => ?_⟩
  have αB : α ∈ B \ ⋃ z ∈ C, I z := hα ▸ ha c ▸ (b c).2
  have tα : t ≠ α := fun e => tB (sb _ (e ▸ αB.1))
  obtain ⟨k, hk⟩ := fg_fld (insert t B \ {α})
  have al : ∀ z, IsAlgebraic k z → z ∈ k := fun z h => hk.ge (M.closure_subset_closure_of_subset_closure (by rintro _ ⟨y, rfl⟩; exact hk.le y.2) ((fg_cl k).2 h))
  have st : ∀ φ : X.Ω ≃ₐ[k⟮α⟯] X.Ω, ∀ z ∈ X.ConstantField₃, φ z ∈ X.ConstantField₃ := fun φ z m => cB.le (fg_map (φ : X.Ω →+* X.Ω) (fun y o => φ.commutes ⟨y, by
    by_cases e : y = α
    exacts [e ▸ mem_adjoin_simple_self k y, k⟮α⟯.algebraMap_mem ⟨y, hk.ge (sb _ ⟨.inr o, e⟩)⟩]⟩) (cB.ge m))
  refine ⟨k, hk.ge (sb _ ⟨.inl rfl, tα⟩), fun z m => hk.ge (M.closure_subset_closure (fun y o => show y ∈ insert t B \ {α} from ⟨I1 z o, fun e => αB.2 (Set.mem_biUnion m (e ▸ o))⟩) (I3 z)),
    fun d n => hk.ge (sb _ ⟨.inr (ha d ▸ (b d).2.1), fun e => n (Fin.ext (b.injective (Subtype.ext ((ha d).symm.trans (e.trans (hα.trans (ha c)))))))⟩), al,
    fun h => iB.notMem_closure_sdiff_of_mem (.inr αB.1) (hk.le (al _ h)), ?_, fun φ => ⟨φ, le_antisymm (Set.image_subset_iff.2 (st φ)) fun z m => ⟨_, st φ.symm z m, φ.apply_symm_apply z⟩, fun _ _ => rfl⟩⟩
  obtain ⟨β, rfl⟩ : α ∈ X.ConstantField₃ := cB.le (sb _ αB.1)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (X.c β - t) two_pos
  have et : t = X.c β - r ^ 2 := by rw [hr, sub_sub_cancel]
  obtain ⟨V, v, s, s1, s2, s3⟩ := fg_neg (t := r) fun h => ht (et ▸ (isAlgebraic_algebraMap β).sub (h.pow 2))
  replace s1 := mem_Fx_iff_forall_apply_eq.1 s1
  have r2 := pow_mem v.2.1 2
  have ev : X.ev V t = β := by rw [et, place_ev_sub v.1 (c_mem_valuationSubring v.1 _) r2, placeValue_const v.1, place_ev_pow v.1 v.2.1, v.2.2]; simp
  obtain ⟨k₁, hk₁⟩ := fg_fld (B \ {X.c β})
  let F := k₁.comap X.c
  let _ : Algebra F X.Ω := (X.c.comp F.subtype).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := F) (S := Qb p) (A := X.Ω) fun _ => rfl
  have kV : ∀ z ∈ k, z ∈ V := fun z m => fg_in F v.1 (et ▸ sub_mem (c_mem_valuationSubring v.1 _) r2) (fun h => hB.indep.notMem_closure_sdiff_of_mem αB.1
    (M.closure_subset_closure_of_subset_closure (by rintro _ ⟨y, rfl⟩; exact hk₁.le y.2) ((fg_cl F).2 (ev ▸ h).algebraMap))) ((fg_cl _).1 (M.closure_subset_closure (by
      rintro y ⟨rfl | o, e⟩
      · exact ⟨⟨y, mem_adjoin_simple_self F y⟩, rfl⟩
      · obtain ⟨y, rfl⟩ := cB.le (sb _ o)
        exact ⟨algebraMap F _ ⟨y, hk₁.ge (sb _ ⟨o, e⟩)⟩, rfl⟩) (hk.le m)))
  refine ⟨s, mem_Fx_iff_forall_apply_eq.2 fun z m => m.elim (fun m => ?_) (s1 z), fun y hy => ?_⟩
  · have m' : s z ∈ k := hk.ge (fg_map (s : X.Ω →+* X.Ω) (by
      rintro y ⟨rfl | o, -⟩
      · show s y = y
        rw [et, map_sub, map_pow, s3, s1 _ ⟨β, rfl⟩, neg_sq]
      · exact s1 y (cB.le (sb _ o))) (hk.le m))
    have e := ev_smul_apply_of_fixes_c v.1 (s := s) (fun a => s1 _ ⟨a, rfl⟩) (kV z m)
    rw [s2, ← sub_eq_zero, ← place_ev_sub v.1 (kV _ m') (kV _ m), ev_eq_zero_iff_valuation_lt_one v.1 (kV _ (sub_mem m' m)), Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem] at e
    exact sub_eq_zero.1 (e.resolve_right fun n => n (kV _ (inv_mem (sub_mem m' m))))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hy.trans hr.symm) with rfl | rfl
    exacts [s3, by rw [map_neg, s3]]
end ProPGrothendieck.MarkedSurfaceGroups
