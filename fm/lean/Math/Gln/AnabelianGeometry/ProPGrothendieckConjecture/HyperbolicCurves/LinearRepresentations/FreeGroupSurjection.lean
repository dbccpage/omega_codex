import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.TripodInfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.OpenLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.TripodPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GaloisExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField)
section
variable {K K' Ω Ω' : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra K' Ω'] {L : IntermediateField K Ω} {L' : IntermediateField K' Ω'}
theorem mem_nuS_of_map_mem_nuS [CharZero K'] [IsAlgClosed Ω'] [Algebra.IsAlgebraic L' Ω'] {C C'} {n : ℕ} {z : Fin n → ProPGrothendieck.Ge L} {z' : Fin n → ProPGrothendieck.Ge L'} (b : isFreeBasisUnramifiedOutside L C z) (b' : isFreeBasisUnramifiedOutside L' C' z') {r : ProPGrothendieck.Ge L' →* ProPGrothendieck.Ge L}
    (c : Continuous r) (s : Function.Surjective r) (h : ∀ u ∈ NuS L' C' .univ, r u ∈ NuS L C .univ) (P : Set ℕ) {u} (m : r u ∈ NuS L C P) : u ∈ NuS L' C' P := by
  refine Subgroup.mem_sInf.2 fun N ⟨h1, h2, h3, h4⟩ => ?_
  have := compactSpace_Ge L'
  have : Finite (ProPGrothendieck.Ge L' ⧸ N) := N.quotient_finite_of_isOpen h2
  choose T hT using fun a => (b (ProPGrothendieck.Ge L' ⧸ N) a).exists
  have k : ∀ a P, (∀ q, q.Prime → q ∣ N.index → q ∈ P) → NuS L C P ≤ (T a).ker := fun a P o => sInf_le ⟨inferInstance, (hT a).1.1, fun q x y => o q x (y.trans (by
    rw [Subgroup.index_ker]; exact Subgroup.card_subgroup_dvd_card _)), (hT a).1.2⟩
  have d : ∀ a, openKernelUnramifiedOutside L' C' ((T a).comp r) := fun a => ⟨(hT a).1.1.preimage c, fun V x y v i => k a _ (fun _ _ _ => trivial) (h v (Subgroup.mem_sInf.2 fun U o => o.2.2.2 V x y v i))⟩
  obtain ⟨a, e⟩ := Finite.surjective_of_injective (f := fun a => (T a).comp r ∘ z') (fun a a' e => by
    rw [← (hT a).2, ← (hT a').2, (MonoidHom.cancel_right s).1 ((b' _ _).unique ⟨d a, e⟩ ⟨d a', rfl⟩)]) (QuotientGroup.mk' N ∘ z')
  have := (b' _ _).unique ⟨d a, e⟩ ⟨⟨by rwa [QuotientGroup.ker_mk'], fun V x y v i => (QuotientGroup.eq_one_iff v).2 (h4 V x y v i)⟩, rfl⟩
  exact (QuotientGroup.eq_one_iff u).1 ((DFunLike.congr_fun this u).symm.trans (k a P h3 m))
theorem tripod_comparison_of_trdeg_eq_one {p : ℕ} [Fact p.Prime] [CharZero K] [CharZero K'] [IsAlgClosed Ω] [IsAlgClosed Ω'] (ι : AlgebraicClosure K' →+* PadicAlgCl p) (f : K →+* K') (J : Ω →+* Ω')
    (hJ : ∀ c, J (algebraMap K Ω c) = algebraMap K' Ω' (f c)) (d : Algebra.trdeg K Ω = 1) (d' : Algebra.trdeg K' Ω' = 1) {t : Ω} {E E'} (tp : IsThreePointSet (K := K) t E) (tq : IsThreePointSet (K := K') (J t) E')
    {P : Set ℕ} (iu : HasInfiniteOuterImage₂ P _ E') : HasInfiniteOuterImage₂ P _ E := by
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d t tp.1
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d' _ tq.1
  let k := algebraicClosure K Ω
  let k' := algebraicClosure K' Ω'
  have : CharZero k := algebraRat.charZero _
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k' := algebraRat.charZero _
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed K'
  have al : ∀ z, IsAlgebraic K z → IsAlgebraic K' (J z) := fun _ o => o.ringHom_of_comp_eq f J f.injective (RingHom.ext fun c => (hJ c).symm)
  let i : k →+* k' := (J.comp (algebraMap k Ω)).codRestrict k' fun z => mem_algebraicClosure_iff.2 (al _ (mem_algebraicClosure_iff.1 z.2))
  have jm : ∀ z ∈ K⟮t⟯, J z ∈ K'⟮J t⟯ := fun z m => by
    rw [← Set.image_singleton, ← AbsoluteGenusZero.adjoin_image_adjoin f J hJ]; exact subset_adjoin _ _ ⟨z, m, rfl⟩
  obtain ⟨r0, rc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom ((J.comp (algebraMap K⟮t⟯ Ω)).codRestrict K'⟮J t⟯ fun z => jm _ z.2) J fun _ => rfl
  let r : ProPGrothendieck.Ge K'⟮J t⟯ →* ProPGrothendieck.Ge K⟮t⟯ := (r0.comp (ProPGrothendieck.Ge _).subtype).codRestrict _ fun u => (hs_mem _).2 fun z o => J.injective ((hr _ z).trans ((hs_mem _).1 u.2 _ (al _ o)))
  have c : Continuous r := (rc.comp continuous_subtype_val).subtype_mk _
  have rs : Function.Surjective r := fun s => by
    have v : K'⟮J t⟯ ≤ (adjoin k' (J '' GeometricFunctionField K⟮t⟯)).restrictScalars K' := adjoin_simple_le_iff.2 (subset_adjoin k' _ ⟨t, subset_adjoin k _ (mem_adjoin_simple_self K t), rfl⟩)
    have := isAlgebraic_intermediateField_of_algebraMap_mem (A := K'⟮J t⟯) (adjoin k' (J '' GeometricFunctionField K⟮t⟯)) fun z => v z.2
    have := isAlgebraic_intermediateField_of_algebraMap_mem (A := K⟮t⟯) k⟮t⟯ fun z => (show K⟮t⟯ ≤ k⟮t⟯.restrictScalars K from adjoin_simple_le_iff.2 (mem_adjoin_simple_self k t)) z.2
    obtain ⟨u, hu⟩ := AbsoluteGenusZero.exists_algEquiv_extending i J (fun _ => rfl) (GeometricFunctionField K⟮t⟯) _ rfl t inferInstance (tq.1.extendScalars k') (.ofRingEquiv (f := s.1.toRingEquiv) fun z => geometricGroup_apply_eq_of_mem_constantExtension _ s z z.2)
    exact ⟨⟨.ofRingEquiv (f := u.toRingEquiv) fun z => u.commutes ⟨z, v z.2⟩, (hs_mem _).2 fun z o => u.commutes (algebraMap k' _ ⟨z, mem_algebraicClosure_iff.2 o⟩)⟩,
      Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr _ z).trans (hu z).symm))⟩
  let _ := ((algebraMap K' (AlgebraicClosure K')).comp f).toAlgebra
  obtain ⟨z, b⟩ := tripodPlaces_t p K Ω K⟮t⟯ ∅ ⟨ι.comp (IsAlgClosed.lift (R := K)).toRingHom⟩ (fg_adjoin_of_finite (Set.finite_singleton _)) ((trdeg_eq_of_isAlgebraic_intermediateField _).symm.trans d) Set.finite_empty t E tp
  obtain ⟨z', b'⟩ := tripodPlaces_t p K' Ω' K'⟮J t⟯ ∅ ⟨ι⟩ (fg_adjoin_of_finite (Set.finite_singleton _)) ((trdeg_eq_of_isAlgebraic_intermediateField _).symm.trans d') Set.finite_empty _ E' tq
  have nu := @mem_nuS_of_map_mem_nuS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b b' r c rs (fun u => map_mem_nuS_of_mem_nuS al _ c rs (fun u => hr u.1) fun V x y w => by
    rw [tq.2 V x, valuation_eq_one_iff_mem_and_inv_mem₄] at w
    rw [tp.2 _ y, valuation_eq_one_iff_mem_and_inv_mem₄]
    rwa [← map_one J, ← map_sub, ← map_mul, ← map_inv₀, map_ne_zero] at w) P
  intro U
  obtain ⟨s, m, h⟩ := iu (U.comap r0 rc)
  refine ⟨r0 s, m, fun g o => ?_⟩
  obtain ⟨g, e⟩ := rs ⟨g, o⟩
  obtain rfl : r0 g.1 = _ := congrArg Subtype.val e
  obtain ⟨u, a, n⟩ := h g.1 g.2
  have q : g.1 * s * u * (g.1 * s)⁻¹ * u⁻¹ ∈ ProPGrothendieck.Ge K'⟮J t⟯ := mul_mem ((hs_mem _).2 fun x y => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (hs_mem _).1 a ((g.1 * s)⁻¹ x) (y.algHom ((g.1 * s)⁻¹.restrictScalars K').toAlgHom), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]) (inv_mem a)
  refine ⟨r0 u, (r ⟨u, a⟩).2, fun ⟨w, x, y⟩ => n ⟨⟨_, q⟩, nu ?_, rfl⟩⟩
  rwa [show r ⟨_, q⟩ = w from Subtype.ext (.trans (by simp [r]) y.symm)]
theorem exists_ringHom_algebraicClosure_ratFunc_X_eq {F : Type} [Field F] [Algebra K F] [IsAlgClosed F] {t : F} (h : Transcendental K t) : ∃ J : AlgebraicClosure (RatFunc K) →+* F, (∀ c, J (algebraMap K _ c) = algebraMap K F c) ∧ J (algebraMap (RatFunc K) _ RatFunc.X) = t := by
  let ε := K⟮t⟯.val.comp (RatFunc.algEquivOfTranscendental t h).toAlgHom
  let _ := ε.toRingHom.toAlgebra
  let J : AlgebraicClosure (RatFunc K) →ₐ[RatFunc K] F := IsAlgClosed.lift
  exact ⟨J, fun c => (J.commutes (algebraMap K _ c)).trans (ε.commutes c), (J.commutes _).trans (RatFunc.algEquivOfTranscendental_X t h)⟩
variable (K) in
theorem trdeg_algebraicClosure_ratFunc : Algebra.trdeg K (AlgebraicClosure (RatFunc K)) = 1 := by
  have : Algebra.IsAlgebraic (Polynomial K) (RatFunc K) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  rw [← trdeg_add_eq K (RatFunc K), ← trdeg_add_eq K (Polynomial K) (A := RatFunc K), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
  simp
end
theorem freeGroupSurjection_xv_holds : TripodInfiniteImageDescends := by
  intro P K K' _ _ _ p _ gs f it E tp
  have : CharZero K' := f.charZero_iff f.injective |>.1 inferInstance
  obtain ⟨ι⟩ := (auxiliaryStatement_holds₃ p K' K' gs).1
  have h : Transcendental K' (algebraMap (RatFunc K') (AlgebraicClosure (RatFunc K')) RatFunc.X) := (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X
  have d := trdeg_algebraicClosure_ratFunc K'
  unfold HasTripodInfiniteImage at it
  generalize algebraMap (RatFunc K') (AlgebraicClosure (RatFunc K')) RatFunc.X = x at h it
  let _ := ((algebraMap K' (AlgebraicClosure (RatFunc K'))).comp f).toAlgebra
  obtain ⟨J, a, rfl⟩ := exists_ringHom_algebraicClosure_ratFunc_X_eq (K := K) (t := x) fun o => h (o.ringHom_of_comp_eq f (RingHom.id _) f.injective rfl)
  generalize algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X = t at E tp h it ⊢
  let y : K'⟮J t⟯ := ⟨J t, mem_adjoin_simple_self _ _⟩
  have tq : IsThreePointSet (K := K') (J t) {W | ¬ (J t * (1 - J t) ≠ 0 ∧ y * (1 - y) ∈ W ∧ (y * (1 - y))⁻¹ ∈ W)} := ⟨h, fun V _ => not_not.trans (valuation_eq_one_iff_mem_and_inv_mem₄ V _).symm⟩
  exact tripod_comparison_of_trdeg_eq_one ι f J a (trdeg_algebraicClosure_ratFunc K) d tp tq (it _ tq)
end ProPGrothendieck.HyperbolicCurves
