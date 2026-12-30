import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part07

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open ProPGrothendieck.MotivicMarkedExtensions Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.ResiduesAndForms.C.Res Matrix IntermediateField Filter Topology Module
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine FixesMaxProPUnramifiedExtension)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {p : ℕ} [Fact p.Prime]
theorem wp_g {V I : Type} [AddCommGroup V] [Module ℂ_[p] V] [Fintype I] {g : I → ℕ} (ev : V ≃ₗ[ℂ_[p]] ∀ i, Fin (g i) ⊕ Fin (g i) → ℂ_[p]) (A : End ℂ_[p] V) (J : ∀ i, Matrix _ _ ℤ_[p]) (u : ℤ_[p])
    (hJ : ∀ i a b, mu (J i a) (J i b) = u * mu (Pi.single a 1) (Pi.single b 1)) (hA : ∀ l i, ev l i = ev (A l) i ᵥ* (J i).map (zC p)) :
    LinearMap.det A ^ 2 * zC p u ^ finrank ℂ_[p] V = 1 ∧ ∀ α, A.HasEigenvalue α → α ≠ 0 ∧ (∃ β : PadicAlgCl p, α = β) ∧ A.HasEigenvalue (zC p u * α)⁻¹ := by
  classical
  have := Module.Finite.equiv ev.symm
  obtain ⟨B, hB⟩ : ∃ B : ∀ g, (Fin g ⊕ Fin g → ℂ_[p]) →ₗ[ℂ_[p]] (Fin g ⊕ Fin g → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ g y z, B g y z = mu y z :=
    ⟨fun g => ∑ i, ((LinearMap.mul _ _).compl₁₂ (.proj (.inl i)) (.proj (.inr i)) - (LinearMap.mul _ _).compl₁₂ (.proj (.inr i)) (.proj (.inl i))), fun g y z => by simp [mu]⟩
  obtain ⟨ω, hω⟩ : ∃ ω : V →ₗ[ℂ_[p]] V →ₗ[ℂ_[p]] ℂ_[p], ∀ l m, ω l m = ∑ i, B _ (ev l i) (ev m i) := ⟨∑ i, (B (g i)).compl₁₂ (.proj i ∘ₗ ev.toLinearMap) (.proj i ∘ₗ ev.toLinearMap), fun l m => by simp⟩
  have h l m : zC p u * ω (A l) (A m) = ω l m := by
    rw [hω, hω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA l, hA m]
    exact LinearMap.congr_fun₂ (LinearMap.ext_basis (B := zC p u • B _) (B' := (B _).compl₁₂ ((J i).map (zC p)).vecMulLinear ((J i).map (zC p)).vecMulLinear) (Pi.basisFun _ _) (Pi.basisFun _ _) fun a b => by
      simpa [hB, mu, Pi.single_apply, apply_ite (zC p)] using congrArg (zC p) (hJ i a b).symm) _ _
  have ex l (n : l ≠ 0) : ∃ i, ev l i ≠ 0 := Function.ne_iff.1 (ev.map_ne_zero_iff.2 n)
  have nd l (n : l ≠ 0) : ∃ m, ω l m ≠ 0 := by
    obtain ⟨i, n⟩ := ex l n
    obtain ⟨a, n⟩ := Function.ne_iff.1 n
    refine ⟨ev.symm (Pi.single i (Pi.single a.swap 1)), ?_⟩
    rw [hω, ev.apply_symm_apply, Fintype.sum_eq_single i fun k o => by rw [Pi.single_eq_of_ne o, map_zero], Pi.single_eq_same, hB]
    cases a <;> simpa [mu, Pi.single_apply] using n
  refine ⟨?_, fun α o => ⟨right_ne_zero_of_mul (X.hasEigenvalue_inv_of_scaled_form A ω _ α h nd o).1, ?_, (X.hasEigenvalue_inv_of_scaled_form A ω _ α h nd o).2⟩⟩
  · let e := ω.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun l o => by_contra fun n => (nd l n).elim fun m w => w (by simp [o])) Subspace.dual_finrank_eq.symm
    have := congrArg LinearMap.det (show zC p u • ((e.symm.toLinearMap ∘ₗ A.dualMap ∘ₗ e.symm.symm.toLinearMap) * A) = 1 from LinearMap.ext fun l => (map_smul e.symm ..).symm.trans (e.symm_apply_eq.2 (LinearMap.ext (h l))))
    rwa [LinearMap.det_smul, map_mul, LinearMap.det_conj, LinearMap.det_dualMap, map_one, ← sq, mul_comm] at this
  have a0 := right_ne_zero_of_mul (X.hasEigenvalue_inv_of_scaled_form A ω _ α h nd o).1
  obtain ⟨v, o⟩ := o.exists_hasEigenvector
  obtain ⟨i, n⟩ := ex v o.2
  refine (exists_algebraMap_eq_of_isAlgebraic₅ (IsAlgebraic.inv_iff.1 ⟨_, ((J i).map (algebraMap ℤ_[p] (PadicAlgCl p))).charpoly_monic.ne_zero, ?_⟩)).imp fun _ => Eq.symm
  rw [← Polynomial.eval_map_algebraMap, ← charpoly_map, eval_charpoly]
  refine exists_vecMul_eq_zero_iff.1 ⟨_, n, ?_⟩
  have := hA v i
  rw [o.apply_eq_smul, map_smul, Pi.smul_apply, smul_vecMul, eq_comm, ← eq_inv_smul_iff₀ a0] at this
  rw [vecMul_sub, sub_eq_zero]
  exact .trans (by ext; simp [vecMul_diagonal, mul_comm]) this.symm
set_option maxHeartbeats 800000 in
theorem wp_0 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CharZero k] (hk : ∀ c : k, IsAlgebraic ℤ c) [IsAlgClosed F] {M : IntermediateField k F} (cv : Cv M ∅) :
    ∃ (Z : Finset F) (g : ℕ) (x : Fin g ⊕ Fin g → Ge M) (f : Fin g ⊕ Fin g → Ge M → ℤ_[p]), (∀ z ∈ Z, z ∈ M) ∧ (∀ i, (fun j => f i (x j)) = Pi.single i 1 ∧ (fun u => zC p (f i u)) ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M))) ∧ (∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)), ∀ u, l u = ∑ i, l (x i) * zC p (f i u)) ∧
      ∀ s : RingAut F, (∀ z ∈ Z, s z = z) → ∃ c : Ge M → Ge M, (∀ u z, (c u).1 (s z) = s (u.1 z)) ∧ ∀ a b, mu (fun k => f a (c (x k))) (fun k => f b (c (x k))) = cyclotomicCharacter F p s * mu (Pi.single a 1) (Pi.single b (1 : ℤ_[p])) := by
  classical
  have := cv.2.2.2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, m, tr, a⟩ := exists_transcendental_over_algebraicClosure M cv.2.1
  have : Algebra.IsAlgebraic k⟮t⟯ F := isAlgebraic_intermediateField_of_algebraMap_mem (A := (algebraicClosure k F)⟮t⟯) _ fun a => (adjoin_simple_le_iff (F := algebraicClosure k F) (K := k⟮t⟯.toSubfield.toIntermediateField fun c =>
    let ⟨d, e⟩ := exists_algebraMap_eq_of_isAlgebraic₅ (mem_algebraicClosure_iff.1 c.2); show c.1 ∈ _ from e ▸ k⟮t⟯.algebraMap_mem d)).2 (mem_adjoin_simple_self _ t) a.2
  replace tr : Transcendental k t := fun o => tr (o.tower_top _)
  obtain ⟨A, tA, rfl⟩ : ∃ A : Finset F, t ∈ A ∧ adjoin k (A : Set F) = M := cv.1.elim fun A e => ⟨insert t A, by simp, le_antisymm
    (adjoin_le_iff.2 (by simpa [Set.insert_subset_iff, m] using adjoin_le_iff.1 e.le)) (e.ge.trans (adjoin.mono _ _ _ fun _ o => by simp [Finset.mem_coe.1 o]))⟩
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
  replace f2 : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)), ∀ u, l (ι u) = ∑ i, l (ι (x i)) * zC p (f i u).toAdd := fun l o => f2 (.mk' (fun u => ofAdd (l (ι u))) fun a b => (congrArg l (map_mul ..)).trans (o.2.1 ..)) (o.1.comp ci)
    fun δ i => o.2.2 _ (Subgroup.mem_sInf.2 fun U u => i (U.comap ι) (u.1.comap ι) (u.2.1.preimage ci) (by rw [Subgroup.index_comap_of_surjective _ fun s => ⟨s.1, rfl⟩]; exact u.2.2.1) fun V O y _ e =>
      have w : IsPlaceTrivialOnConstants k O := ⟨fun q => V.2.2 (e.1.symm.trans (by rw [q]; rfl)), fun a b => (exists_algebraMap_eq_of_isAlgebraic₅ b).elim fun c q => q ▸ e.1.ge (V.2.1 c)⟩
      u.2.2.2 O w id _ ((MarkedLine.stabilizes_iff_inertia d w (ι y)).1 fun a => (e.2 a).symm))
  have nu : ∀ h : C.H →ₜ* Multiplicative ℤ_[p], (∀ (V : Place k M) O δ, Ine V O δ → h δ = 1) → (fun u => zC p (h u.1).toAdd) ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)) := fun h o =>
    ⟨continuous_and_injective_zC.1.comp (h.continuous.comp continuous_subtype_val), by simp, fun u i => (congrArg _ (PadicInt.ext_of_toZModPow.1 fun n => (Subgroup.mem_sInf.1 i
      ((PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp (h.toMonoidHom.comp (Ge M).subtype)).ker ⟨inferInstance, ((isLocallyConstant_toZModPow₉ n).comp_continuous (h.continuous.comp continuous_subtype_val)).isOpen_fiber 0, by
        rw [Subgroup.index_ker]; exact IsPGroup.iff_card.1 ((IsPGroup.of_card (n := n) (by simp)).to_subgroup _), fun W w _ s i => (pl W w s.1 i).elim fun V e => show PadicInt.toZModPow n (h s.1).toAdd = 0 by simp [o V W _ e]⟩).trans (map_zero (PadicInt.toZModPow n)).symm)).trans (map_zero _)⟩
  have f4 (γ : C.G) : ∃ c : Ge M → Ge M, (∀ u z, (c u).1 (γ z) = γ (u.1 z)) ∧ ∀ a b, mu (fun k => (f a (c (ι (x k))).1).toAdd) (fun k => (f b (c (ι (x k))).1).toAdd) = cyclotomicCharacter F p γ.toRingEquiv * mu (Pi.single a 1) (Pi.single b (1 : ℤ_[p])) := by
    obtain ⟨c, cc, hc⟩ := exists_conj_geometricGaloisInclusion (C := C) γ
    exact ⟨fun u => ι (c u.1), fun u => apply_apply_of_geometricGaloisInclusion_eq_conj (hc u.1), f3 γ c cc hc⟩
  refine ⟨A, g, fun i => ι (x i), fun i u => (f i u.1).toAdd, fun z m => hM.le (subset_adjoin _ _ m), fun i => ⟨f0 i, nu _ (f1 i)⟩, fun l o u => f2 l o u.1, fun s s1 => ?_⟩
  obtain ⟨γ, rfl⟩ : ∃ γ : C.G, γ.toRingEquiv = s := ⟨.ofRingEquiv (f := s) (aL s s1), rfl⟩
  exact f4 γ
theorem wp_1 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CharZero k] (hk : ∀ c : k, IsAlgebraic ℤ c) [IsAlgClosed F] {M : IntermediateField k F} (cv : Cv M ∅) :
    ∃ (Z : Finset F) (g : ℕ) (ev : Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M))) ≃ₗ[ℂ_[p]] Fin g ⊕ Fin g → ℂ_[p]), (∀ z ∈ Z, z ∈ M) ∧ ∀ s : RingAut F, (∀ z ∈ Z, s z = z) → ∃ J : Matrix _ _ ℤ_[p],
      (∀ a b, mu (J a) (J b) = cyclotomicCharacter F p s * mu (Pi.single a 1) (Pi.single b (1 : ℤ_[p]))) ∧ ∀ l l', (∀ u v : Ge M, (∀ z, v.1 (s z) = s (u.1 z)) → l'.1 v = l.1 u) → ev l = ev l' ᵥ* J.map (zC p) := by
  obtain ⟨Z, g, x, f, z, f1, f2, f3⟩ := wp_0 (p := p) hk cv
  exact ⟨Z, g, .ofBijective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ Submodule.subtype _) ⟨(injective_iff_map_eq_zero _).2 fun l o => Subtype.ext (funext fun u => (f2 _ (mem_hasTopPowerWeightCofinally_of_mem_span l.2) u).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (congrFun o i) _)),
    fun y => ⟨∑ i, y i • ⟨_, Submodule.subset_span (f1 i).2⟩, funext fun j => by simp [congrFun (f1 _).1 j, Pi.single_apply, apply_ite (zC p), -Fintype.sum_sum_type]⟩⟩, z, fun s s1 => (f3 s s1).elim fun c h =>
      ⟨of fun i j => f i (c (x j)), h.2, fun l l' o => funext fun j => (o _ _ (h.1 (x j))).symm.trans (f2 _ (mem_hasTopPowerWeightCofinally_of_mem_span l'.2) _)⟩⟩
theorem wp_holds : PairingAndCurveWeights := by
  intro p _ K Ω Ω' Γ _ _ _ _ _ _ _ _ _ _ _ r C π σ a ρ _ _ h sy
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  choose Z g ev z H using fun i => wp_1 (p := p) (isAlgebraic_int_of_algebraic_closure K) (h i).1
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in 𝓝 1, σ e i = i ∧ a e i z = z := fun i z m => ((h i).2 z m).1.mem_nhds ⟨by simp, by simpa [eq_comm] using ((h i).2 z m).2 1 1⟩
  filter_upwards [eventually_all.2 fun i => (o i 0 (zero_mem _)).and ((Z i).eventually_all.2 fun y m => o i y (z i y m))] with e w
  rintro _ rfl
  choose J j1 j2 using fun i => H i (a e i) fun y m => ((w i).2 y m).2
  have y := sy e
  rw [show σ e = 1 from Equiv.ext fun i => (w i).1.1] at y
  exact wp_g (.piCongrRight ev) (ρ e) J _ (fun i => cyclotomicCharacter_eq_cy_of_restrict (p := p) _ _ (y i).1 ▸ j1 i) fun l i => j2 i _ _ ((y i).2.2 l)
end ProPGrothendieck.MonodromyTensorLemmas.E
