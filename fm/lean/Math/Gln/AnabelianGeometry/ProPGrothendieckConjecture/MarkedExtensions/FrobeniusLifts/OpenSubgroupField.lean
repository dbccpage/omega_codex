import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.EigenvalueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open IntermediateField Filter
theorem Fb_of_Fb_of_comap_mem {K K' Ω Ω' : Type} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] {S S'} {s : Ω ≃ₐ[K] Ω} {s' : Ω' ≃ₐ[K'] Ω'} (θ : Ω' ≃+* Ω) (h : ∀ y, θ (s' y) = s (θ y))
    (c : ∀ A : ValuationSubring Ω, (A.comap θ).comap (algebraMap K' Ω') ∈ S' → A.comap (algebraMap K Ω) ∈ S) {q} : IsFrobeniusOffSet S s q → IsFrobeniusOffSet S' s' q := fun ⟨A, a, b, d⟩ =>
  ⟨A.comap θ, fun e => a (top_unique fun y _ => by simpa using e.ge (ValuationSubring.mem_top (θ.symm y))), mt (c A) b, fun y m => by
    have := d _ m
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at this ⊢
    rwa [ValuationSubring.mem_comap, map_inv₀, ← θ.map_eq_zero_iff, RingHom.coe_coe, map_sub, map_pow, h]⟩
theorem exists_field_of_open_subgroup₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (U : Subgroup (Ω ≃ₐ[K] Ω)) (o : IsOpen (U : Set (Ω ≃ₐ[K] Ω))) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra F Ω) (_ : IsScalarTower K F Ω), FiniteDimensional K F ∧ (∀ s, s ∈ U ↔ ∀ x, s (algebraMap F Ω x) = algebraMap F Ω x) ∧
      ∀ A : ValuationSubring K, {W : ValuationSubring F | W.comap (algebraMap K F) = A}.Finite := by
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 (o.mem_nhds U.one_mem)
  let L := separableClosure K Ω
  obtain ⟨q, _⟩ := ExpChar.exists L
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap L Ω).injective q
  let b := Module.finBasis K E
  choose n y hy using fun i => IsPurelyInseparable.pow_mem L q (b i : Ω)
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L
  have rc : ∀ s (x : L), (r s x : Ω) = s x := fun s x => s.restrictNormal_commutes L x
  have u : ∀ s, (∀ i, r s (y i) = y i) → s ∈ U := fun s h => hE ((mem_fixingSubgroup_iff _ _).2 fun x m => by
    have e : s.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => (iterateFrobenius Ω q (n i)).injective (by
      show s (b i) ^ q ^ n i = b i ^ q ^ n i
      rw [← map_pow, ← hy]
      exact (rc s _).symm.trans (congrArg _ (h i)))
    exact LinearMap.congr_fun e ⟨x, m⟩)
  have oH : IsOpen (U.map r : Set (L ≃ₐ[K] L)) := Subgroup.isOpen_of_mem_nhds _ (g := 1) ((eventually_all.2 fun i => RestrictedRamification.eventually_algEquiv_apply_eq₃ 1 (y i)).mono fun g h => by
    obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := L) (F := K) Ω g
    exact ⟨s, u s h, rfl⟩)
  have e : (fixedField (U.map r)).fixingSubgroup = U.map r := InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ oH⟩
  refine ⟨fixedField (U.map r), inferInstance, inferInstance, inferInstance, inferInstance, (InfiniteGalois.isOpen_iff_finite _).1 (e.symm ▸ oH), fun s => ⟨fun m x => ?_, fun h => ?_⟩, fun A => ?_⟩
  · exact (rc s x).symm.trans (congrArg _ (x.2 ⟨_, s, m, rfl⟩))
  · obtain ⟨t, m, w⟩ := e.le ((mem_fixingSubgroup_iff _ (r s)).2 fun x m => Subtype.ext ((rc s x).trans (h ⟨x, m⟩)))
    exact (U.mul_mem_cancel_left (inv_mem m)).1 (u _ fun i => by rw [map_mul, map_inv, w, inv_mul_cancel]; rfl)
  have := (U.map r).quotient_finite_of_isOpen oH
  obtain ⟨O, rfl⟩ := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := L) A
  refine (Set.finite_range fun g : _ ⧸ U.map r => (O.comap (g.out : L →+* L)).comap (algebraMap _ L)).subset fun W m => ?_
  obtain ⟨V, rfl⟩ := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := L) W
  obtain ⟨g, e⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := K) V O m
  obtain ⟨s, v⟩ := QuotientGroup.mk_out_eq_mul (U.map r) g
  refine ⟨g, ValuationSubring.ext _ _ fun x => .trans (iff_of_eq (congrArg (· ∈ O) ?_)) (e x)⟩
  exact (DFunLike.congr_fun v x.1).trans (congrArg g (x.2 s))
theorem openSubgroupsAreCurveGroups_holds : OpenSubgroupsAreCurveGroups := by
  intro k K Ω _ _ _ _ _ _ _ S U fg d fS o
  obtain ⟨F, _, _, _, _, _, hU, fin⟩ := exists_field_of_open_subgroup₂ U o
  let _ : Algebra k F := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K F := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k K := fg_top_iff.1 fg
  have : Algebra.EssFiniteType k F := .comp k K F
  have := finite_of_isAlgebraic_of_essFiniteType k (algebraicClosure k F) F
  have : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) F⟩
  let θ := IsAlgClosure.equiv F (AlgebraicClosure F) Ω
  let e : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ≃ₜ* U :=
    { toFun s := ⟨(θ.autCongr s).restrictScalars K, (hU _).2 (θ.autCongr s).commutes⟩
      invFun u := θ.autCongr.symm (.ofRingEquiv (f := u.1.toRingEquiv) ((hU _).1 u.2))
      left_inv s := θ.autCongr.symm_apply_apply s
      right_inv u := Subtype.ext (congrArg (AlgEquiv.restrictScalars K) (θ.autCongr.apply_symm_apply _))
      map_mul' s t := Subtype.ext (congrArg (AlgEquiv.restrictScalars K) (θ.autCongr.map_mul s t))
      continuous_toFun := (RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun t z => (RestrictedRamification.eventually_algEquiv_apply_eq₃ t (θ.symm z)).mono fun s h => congrArg θ h).subtype_mk _
      continuous_invFun := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun t z => ((continuous_subtype_val.tendsto t).eventually (RestrictedRamification.eventually_algEquiv_apply_eq₃ t.1 (θ z))).mono fun s h => congrArg θ.symm h }
  have h : ∀ s y, θ (s y) = (e s).1 (θ y) := fun s y => congrArg (fun z => θ (s z)) (θ.symm_apply_apply y).symm
  have c : ∀ x : K, θ (algebraMap F _ (algebraMap K F x)) = algebraMap K Ω x := fun x => (θ.commutes _).trans (IsScalarTower.algebraMap_apply K F Ω x).symm
  refine ⟨algebraicClosure k F, F, inferInstance, Module.finite_of_finite k, inferInstance, inferInstance, algebraMap k _, {W | W.comap (algebraMap K F) ∈ S}, e,
    fg_top_iff.2 (.of_comp k _ F), ?_, algebraicClosure.algebraicClosure_eq_bot k F, (fS.biUnion fun A _ => fin A).subset fun W m => Set.mem_biUnion m rfl,
    fun s q => ⟨Fb_of_Fb_of_comap_mem θ.symm.toRingEquiv (fun y => θ.symm_apply_eq.2 ((h s _).trans (congrArg _ (θ.apply_symm_apply y))).symm) fun A m => ?_, Fb_of_Fb_of_comap_mem θ.toRingEquiv (h s) fun A m => ?_⟩,
    fun s => ⟨fun m y => ?_, fun m y => θ.injective ((h s y).trans (m ⟨θ y, θ.toMonoidHom.isOfFinOrder y.2⟩))⟩⟩
  · have := trdeg_add_eq k (algebraicClosure k F) (A := F)
    rwa [← trdeg_add_eq k K (A := F), d, trdeg_eq_zero, trdeg_eq_zero (R := K), zero_add, add_zero] at this
  · exact Set.mem_of_eq_of_mem (s := S) (ValuationSubring.ext _ _ fun x => by exact iff_of_eq (congrArg (· ∈ A) (θ.symm_apply_eq.2 (c x).symm).symm)) m
  · exact Set.mem_of_eq_of_mem (s := S) (ValuationSubring.ext _ _ fun x => by exact iff_of_eq (congrArg (· ∈ A) (c x).symm)) m
  · exact (congrArg θ (m ⟨θ.symm y, θ.symm.toMonoidHom.isOfFinOrder y.2⟩)).trans (θ.apply_symm_apply y)
end ProPGrothendieck.MarkedExtensions₂.B
