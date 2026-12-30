import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.ResiduesAndForms.C.Res Matrix IntermediateField Filter Topology
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine FixesMaxProPUnramifiedExtension)
variable {p : ℕ} [Fact p.Prime]
theorem mem_hasTopPowerWeightCofinally_of_mem_span {G : Type} [Group G] [TopologicalSpace G] {S : Set G} {l : G → ℂ_[p]} (h : l ∈ Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S)) : l ∈ AbsoluteGenusZero.PadicComplexHoms p S :=
  Submodule.span_induction (fun _ h => h) ⟨continuous_const, by simp, by simp⟩ (fun _ _ _ _ a b => ⟨a.1.add b.1, fun x y => by simp [a.2.1, b.2.1, add_add_add_comm], fun x o => by simp [a.2.2 x o, b.2.2 x o]⟩)
    (fun c _ _ a => ⟨a.1.const_smul c, fun x y => by simp [a.2.1, mul_add], fun x o => by simp [a.2.2 x o]⟩) h
section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
theorem exists_algebraMap_eq_of_isAlgebraic₅ {z : F} (o : IsAlgebraic k z) : ∃ c, algebraMap k F c = z := minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral))
theorem algEquiv_mem_geometric_group {M : IntermediateField k F} (s : F ≃ₐ[M] F) : s ∈ Ge M := fun ⟨_, m⟩ => (exists_algebraMap_eq_of_isAlgebraic₅ m).elim fun c e => e ▸ s.commutes (algebraMap k M c)
variable [CharZero k] (hk : ∀ c : k, IsAlgebraic ℤ c)
include hk
theorem exists_algebraMap_eq_ringHom_algebraMap (s : F →+* F) (c : k) : ∃ d, algebraMap k F d = s (algebraMap k F c) := exists_algebraMap_eq_of_isAlgebraic₅ (((hk c).algHom (s.comp (algebraMap k F)).toIntAlgHom).extendScalars (RingHom.injective_int _))
set_option maxHeartbeats 800000 in
theorem cyclotomic_equivariant_functional_eq_zero (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) [IsAlgClosed F] {M : IntermediateField k F} (cv : Cv M ∅) (Z : Finset F) (z : ↑Z ⊆ (M : Set F)) :
    (∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)), (∀ s : F ≃+* F, (∀ y ∈ Z, s y = y) → ∀ u v : Ge M, (∀ y, v.1 (s y) = s (u.1 y)) → l v = l u) → l = 0) ∧
    ∀ μ : Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M))) →ₗ[ℂ_[p]] ℂ_[p], (∀ s : F ≃+* F, (∀ y ∈ Z, s y = y) → ∀ l l', (∀ u v : Ge M, (∀ y, v.1 (s y) = s (u.1 y)) → l'.1 v = l.1 u) →
      zC p (cyclotomicCharacter F p s : ℤ_[p]ˣ) * μ l' = μ l) → μ = 0 := by
  classical
  have := cv.2.2.2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, m, tr, a⟩ := exists_transcendental_over_algebraicClosure M cv.2.1
  have : Algebra.IsAlgebraic k⟮t⟯ F := isAlgebraic_intermediateField_of_algebraMap_mem (A := (algebraicClosure k F)⟮t⟯) _ fun a => (adjoin_simple_le_iff (F := algebraicClosure k F) (K := k⟮t⟯.toSubfield.toIntermediateField fun c =>
    let ⟨d, e⟩ := exists_algebraMap_eq_of_isAlgebraic₅ (mem_algebraicClosure_iff.1 c.2); show c.1 ∈ _ from e ▸ k⟮t⟯.algebraMap_mem d)).2 (mem_adjoin_simple_self _ t) a.2
  replace tr : Transcendental k t := fun o => tr (o.tower_top _)
  obtain ⟨A, tA, zA, rfl⟩ : ∃ A : Finset F, t ∈ A ∧ Z ⊆ A ∧ adjoin k (A : Set F) = M := cv.1.elim fun A e => ⟨insert t (Z ∪ A), by simp, fun _ o => by simp [o], le_antisymm
    (adjoin_le_iff.2 (by simpa [Set.insert_subset_iff, m, z] using adjoin_le_iff.1 e.le)) (e.ge.trans (adjoin.mono _ _ _ fun _ o => by simp [Finset.mem_coe.1 o]))⟩
  obtain ⟨_, _, _, _, -⟩ := exists_genus_of_adjoin_finset t tr A _ rfl m
  generalize hM : adjoin k (A : Set F) = M at *
  have d : Algebra.trdeg k F = 1 := (hs_tr M).symm.trans cv.2.1
  obtain ⟨L, _, _, _, _, aA, aL⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra L M) (_ : Algebra L F) (_ : IsScalarTower L M F), (∀ y ∈ A, ∃ c : L, algebraMap L F c = y) ∧ ∀ s : F →+* F, (∀ y ∈ A, s y = y) → ∀ a, s (algebraMap L F a) = algebraMap L F a :=
    ⟨Subfield.closure (Subtype.val ⁻¹' (A : Set F) : Set M), _, _, _, inferInstance, fun y o => ⟨⟨⟨y, hM.le (subset_adjoin _ _ o)⟩, Subfield.subset_closure o⟩, rfl⟩,
      fun s h a => (Subfield.closure_le (t := RingHom.eqLocusField (s.comp (algebraMap M F)) (algebraMap M F))).2 (fun y o => h _ o) a.2⟩
  have : CharZero L := (algebraMap L F).charZero
  obtain ⟨t, rfl⟩ := aA t tA
  have et := IsScalarTower.algebraMap_apply L M F t
  have : Algebra.IsAlgebraic L M := ⟨fun y => (isAlgebraic_algebraMap_iff (algebraMap M F).injective).1 (mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure L F).toSubfield.toIntermediateField fun c =>
    mem_algebraicClosure_iff.2 (((hk c).algHom (algebraMap k F).toIntAlgHom).extendScalars (RingHom.injective_int _)))).2 (fun y o => (aA y o).elim fun c e => e ▸ (algebraicClosure L F).algebraMap_mem c) (hM.ge y.2)))⟩
  have : IsAlgClosure M F := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure L F := ⟨inferInstance, .trans L M F⟩
  have : Normal L (IsScalarTower.toAlgHom L M F).fieldRange := normal_iff_forall_map_le'.2 fun s => by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨_, (adjoin_le_iff (T := (M.toSubfield.comap s.toRingEquiv.toRingHom).toIntermediateField fun c => (exists_algebraMap_eq_ringHom_algebraMap hk s.toRingEquiv.toRingHom c).elim fun d e => show s _ ∈ M from (show _ = s _ from e) ▸ M.algebraMap_mem d)).2
      (fun y o => (aA y o).elim fun c e => show s y ∈ M by rw [← e, s.commutes, IsScalarTower.algebraMap_apply L M]; exact Subtype.prop _) (hM.ge y.2)⟩, rfl⟩
  have : Normal L M := .of_algEquiv (h := this) (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom L M F)).symm
  let C : FunctionFieldGaloisData := { k := k, M := M, Ω := F, L := L, kp := fun γ c => (exists_algebraMap_eq_ringHom_algebraMap hk γ.toRingEquiv.toRingHom c).imp fun _ => Eq.symm }
  obtain ⟨⟨V, v⟩, n⟩ : ∃ V : {V : ValuationSubring M // Set.range (algebraMap k M) ⊆ V.toSubring}, algebraMap L M t ∉ V.1 := not_forall.1 fun h => tr (by
    have i : IsIntegral _ (algebraMap L M t) := iInf_valuationSubring_superset.le (Subring.mem_iInf.2 h)
    rw [show Set.range (algebraMap k M) = (algebraMap k M).range from rfl, Subring.closure_eq] at i
    exact et ▸ (isAlgebraic_iff.1 ((i.map_of_comp_eq (algebraMap k M).rangeRestrictFieldEquiv.symm.toRingHom (.id M) (RingHom.ext fun y => (congrArg Subtype.val ((algebraMap k M).rangeRestrictFieldEquiv.apply_symm_apply y) :))).isAlgebraic) :))
  obtain ⟨g, x, f, f0, f1, f2, f3⟩ := mu_action_eq_cy_mul_mu_single (p := p) C t ⟨V, fun c => v ⟨c, rfl⟩, fun e => n (e ▸ trivial)⟩ n
  have pl : ∀ W, IsPlaceTrivialOnConstants k W → ∀ s : F ≃ₐ[M] F, FinitelyGeneratedFields.In W s → ∃ V : Place k M, Ine V W s := fun W w s i => ⟨⟨W.comap (algebraMap M F), fun c => w.2 _ (isAlgebraic_algebraMap c), fun e => w.1 (top_unique fun y _ => by
    obtain ⟨q, q1, q2⟩ := Algebra.IsIntegral.isIntegral (R := M) y
    exact (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral W y from ⟨q.map ((algebraMap M F).codRestrict W fun a => e.ge (trivial : a ∈ ⊤)), q1.map _, by rw [Polynomial.eval₂_map]; exact q2⟩)).elim fun v u => u ▸ v.2)⟩,
    rfl, fun y => ((MarkedLine.stabilizes_iff_inertia d w ⟨s, algEquiv_mem_geometric_group s⟩).2 i y).symm⟩
  let ι : C.H →* Ge M := (MonoidHom.id _).codRestrict _ algEquiv_mem_geometric_group
  have ci : Continuous ι := continuous_id.subtype_mk _
  have nu : ∀ h : C.H →ₜ* Multiplicative ℤ_[p], (∀ (V : Place k M) O δ, Ine V O δ → h δ = 1) → (fun u => zC p (h u.1).toAdd) ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)) := fun h o =>
    ⟨continuous_and_injective_zC.1.comp (h.continuous.comp continuous_subtype_val), by simp, fun u i => (congrArg _ (PadicInt.ext_of_toZModPow.1 fun n => (Subgroup.mem_sInf.1 i
      ((PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp (h.toMonoidHom.comp (Ge M).subtype)).ker ⟨inferInstance, ((isLocallyConstant_toZModPow₉ n).comp_continuous (h.continuous.comp continuous_subtype_val)).isOpen_fiber 0, by
        rw [Subgroup.index_ker]; exact IsPGroup.iff_card.1 ((IsPGroup.of_card (n := n) (by simp)).to_subgroup _), fun W w _ s i => (pl W w s.1 i).elim fun V e => show PadicInt.toZModPow n (h s.1).toAdd = 0 by simp [o V W _ e]⟩).trans (map_zero (PadicInt.toZModPow n)).symm)).trans (map_zero _)⟩
  replace f2 : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)), ∀ u, l (ι u) = ∑ i, l (ι (x i)) * zC p (f i u).toAdd := fun l o => f2 (.mk' (fun u => ofAdd (l (ι u))) fun a b => (congrArg l (map_mul ..)).trans (o.2.1 ..)) (o.1.comp ci)
    fun δ i => o.2.2 _ (Subgroup.mem_sInf.2 fun U u => i (U.comap ι) (u.1.comap ι) (u.2.1.preimage ci) (by rw [Subgroup.index_comap_of_surjective _ fun s => ⟨s.1, rfl⟩]; exact u.2.2.1) fun V O y _ e =>
      have w : IsPlaceTrivialOnConstants k O := ⟨fun q => V.2.2 (e.1.symm.trans (by rw [q]; rfl)), fun a b => (exists_algebraMap_eq_of_isAlgebraic₅ b).elim fun c q => q ▸ e.1.ge (V.2.1 c)⟩
      u.2.2.2 O w id _ ((MarkedLine.stabilizes_iff_inertia d w (ι y)).1 fun a => (e.2 a).symm))
  have fc : ∀ γ (c : C.H ≃* C.H) cc, (∀ δ, geometricGaloisInclusion₃ C (c δ) = γ * geometricGaloisInclusion₃ C δ * γ⁻¹) → ∀ i, _ := fun γ c cc hc i => nu ((f i).comp ⟨c, cc⟩) fun V O δ e => (exists_carriesPlace₂ γ V).elim fun W w => (exists_inertia_conj_of_carriesPlace e w (hc δ)).elim fun _ => f1 i W _ _
  have K : ∀ y : _ → ℂ_[p], (∀ γ (c : C.H ≃* C.H), Continuous c → (∀ δ, geometricGaloisInclusion₃ C (c δ) = γ * geometricGaloisInclusion₃ C δ * γ⁻¹) → y ᵥ* (of fun i j => zC p (f i (c (x j))).toAdd) = y) → y = 0 := fun y h => funext fun j => by_contra fun n => by
    obtain ⟨ψ, e⟩ := Module.Projective.exists_dual_ne_zero ℚ_[p] n
    obtain ⟨b, w⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun i => ψ (y i)
    choose w hw using w
    let ρ : C.H →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun u => ofAdd (∑ i, w i * (f i u).toAdd)) fun _ _ => by simp [mul_add, Finset.sum_add_distrib], continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_toAdd.comp (f i).continuous))⟩
    obtain ⟨_, zp, -⟩ := padicPowersInProPGroups_holds p
    have : Algebra.IsAlgebraic ℚ k := ⟨fun c => (hk c).extendScalars (RingHom.injective_int _)⟩
    obtain ⟨s, s1, -, s2⟩ := rc k F _ M A ρ ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ k).trans (by simpa using Cardinal.aleph0_le_continuum)) hM.symm (fun q o s h => by
      subst hM
      obtain ⟨W, a, v1, v2, v3⟩ := IR.SingleIrreducibleLayer.exists_place_inertia_of_point_inertia A tA tr q o s h
      obtain ⟨V, e⟩ := pl W ⟨fun e => tr (sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 v2).resolve_right (by simp [e])) ▸ isAlgebraic_algebraMap a), fun a b => (exists_algebraMap_eq_of_isAlgebraic₅ b).elim fun c q => q ▸ v1 c⟩ s v3
      exact show ∑ i, w i * (f i s).toAdd = 0 by simp [f1 _ V W s e]) p ∅ A cv.2.1 (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨algebraicIndependent_empty, .extendScalars (algebraMap ℚ _).injective⟩) ((finite_quotients_auxiliary_lemma_holds p _ zp _).2 (isCompact_range ρ.continuous).isClosed).2
    obtain ⟨c, cc, hc⟩ := exists_conj_geometricGaloisInclusion (C := C) (.ofRingEquiv (f := s) (aL s s1))
    have q : ∀ j, ∑ i, w i * (f i (c (x j))).toAdd = w j := fun j => Subtype.val_injective (show algebraMap ℤ_[p] ℚ_[p] _ = algebraMap ℤ_[p] ℚ_[p] _ by
      rw [hw, ← congrFun (h _ c cc hc) j, map_sum, vecMul, dotProduct, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hw, smul_mul_assoc, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def _ (y i), mul_comm]; rfl)
    have := eq_one_of_bw (s2 1 fun a a' o => by
      rw [mul_one, one_mul, show a' = c a from AlgEquiv.ext (s.surjective.forall.2 fun y => (o y).trans (apply_apply_of_geometricGaloisInclusion_eq_conj (hc a) y).symm)]
      refine continuous_and_injective_zC.2 (show zC p (∑ i, w i * (f i (c a)).toAdd) = zC p (∑ i, w i * (f i a).toAdd) from ?_)
      simp only [map_sum, map_mul, show ∀ i, zC p (f i (c a)).toAdd = ∑ j, zC p (f i (c (x j))).toAdd * zC p (f j a).toAdd from fun i => f2 _ (fc _ c cc hc i) a, Finset.mul_sum]
      rw [Finset.sum_comm]; simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul (zC p) (w _), ← map_sum, q]) _ ⟨x j, rfl⟩
    exact smul_ne_zero (nonZeroDivisors.coe_ne_zero b) e (by rw [← hw, show w j = 0 by simpa [congrFun (f0 _) j, Pi.single_apply] using show ∑ i, w i * (f i (x j)).toAdd = 0 from this, map_zero])
  have fx : ∀ γ : C.G, ∀ y ∈ Z, γ y = y := fun γ y o => (aA y (zA o)).elim fun c e => e ▸ γ.commutes c
  refine ⟨fun l o h => funext fun u => (f2 l o u.1).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (congrFun (K (fun i => l (ι (x i))) fun γ c cc hc => funext fun j =>
    (f2 l o (c (x j))).symm.trans (h γ.toRingEquiv (fx γ) (ι (x j)) (ι (c (x j))) (apply_apply_of_geometricGaloisInclusion_eq_conj (hc _)))) i) _), fun μ h => ?_⟩
  let E := Fintype.linearCombination ℂ_[p] fun i => (⟨_, Submodule.subset_span (nu _ (f1 i))⟩ : Submodule.span ℂ_[p] _)
  have e : ∀ l, E (fun i => l.1 (ι (x i))) = l := fun l => Subtype.ext (funext fun u => .trans (by simp [E, Fintype.linearCombination_apply]) (f2 _ (mem_hasTopPowerWeightCofinally_of_mem_span l.2) u.1).symm)
  obtain ⟨y, y1, y2⟩ := exists_vecMul_fixed_of_similitude (μ ∘ₗ E)
  refine LinearMap.ext fun l => (congrArg μ (e l)).symm.trans (LinearMap.congr_fun (y1 (K y fun γ c cc hc => y2 _ (zC p (cy p L F γ : ℤ_[p]ˣ)) ((Units.isUnit _).map _).ne_zero (fun i j => ?_) fun i => ?_)) _)
  · simpa [SurfaceGroupOuterActions.mu, Pi.single_apply, apply_ite (zC p)] using congrArg (zC p) (f3 γ c cc hc i j)
  exact (h γ.toRingEquiv (fx γ) ⟨_, Submodule.subset_span (fc γ c cc hc i)⟩ (E (Pi.single i 1)) fun u v o => by
    rw [Fintype.linearCombination_apply_single, one_smul]; exact congrArg (zC p <| toAdd <| f i ·) (show v.1 = c u.1 from AlgEquiv.ext (γ.surjective.forall.2 fun y => (o y).trans (apply_apply_of_geometricGaloisInclusion_eq_conj (hc u.1) y).symm))).trans (congrArg μ (e ⟨_, Submodule.subset_span (fc γ c cc hc i)⟩).symm)
end
end ProPGrothendieck.MotivicMarkedExtensions
