import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.ConjugatePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointsOnLines

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFalseCase
open ProPGrothendieck.SurfaceActionLimitTower.M
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω}
theorem isIntegral_algHom_of_generators_mem (ht : AlgebraicIndependent k t) {B : Type} [CommRing B] [Algebra k B] (φ : CoordinateIntegralClosure k t →ₐ[k] B) (S : Subalgebra k B)
    (h : ∀ i, φ (tA k t i) ∈ S) (a : CoordinateIntegralClosure k t) : IsIntegral S (φ a) := by
  obtain ⟨p, hp, e⟩ := isIntegral_aeval_tA ht a
  let ψ : MvPolynomial (Fin d) k →ₐ[k] S := MvPolynomial.aeval fun i => ⟨_, h i⟩
  refine ⟨p.map ψ.toRingHom, hp.map _, ?_⟩
  have E : S.val.comp ψ = φ.comp (MvPolynomial.aeval (tA k t)) := MvPolynomial.algHom_ext fun i => by simp [ψ]
  have E' : (algebraMap S B).comp ψ.toRingHom = φ.toRingHom.comp (MvPolynomial.aeval (tA k t)).toRingHom :=
    RingHom.ext fun f => DFunLike.congr_fun E f
  rw [Polynomial.eval₂_map, E']
  exact (Polynomial.hom_eval₂ p _ φ.toRingHom a).symm.trans (by rw [e, map_zero])
theorem exists_point_with_coordinates₂ [IsAlgClosed k] (h : AlgebraicIndependent k t) (y : Fin d → k) : ∃ x : RationalPoints₂ k t, ∀ i, x (tA k t i) = y i := by
  obtain ⟨x, -, hx⟩ := exists_algHom_vanishing_with_values (tA k t) (isIntegral_aeval_tA h) ⊥ y (fun f hf => by
    have : f = 0 := injective_aeval_tA h (by simpa using hf)
    simp [this])
  exact ⟨x, hx⟩
theorem exists_point_transport_by_automorphism (s : Ω →+* Ω) (σ : k ≃+* k) (h : ∀ i, s (t i) = t i) (hc : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c))
    (x : RationalPoints₂ k t) : ∃ y : RationalPoints₂ k t, ∀ a b : CoordinateIntegralClosure k t, b.1 = s a → y a = σ.symm (x b) := by
  let r : CoordinateIntegralClosure k t →+* CoordinateIntegralClosure k t := s.restrict _ _ (map_mem_coordinateIntegralClosure_of_semilinear s σ h hc)
  refine ⟨⟨(σ.symm : k →+* k).comp ((x : CoordinateIntegralClosure k t →+* k).comp r), fun c => ?_⟩, fun a b e => ?_⟩
  · have : r (algebraMap k _ c) = algebraMap k _ (σ c) := Subtype.ext (hc c)
    change σ.symm (x (r (algebraMap k _ c))) = c
    rw [this, x.commutes]; exact σ.symm_apply_apply c
  · have : r a = b := Subtype.ext e.symm
    change σ.symm (x (r a)) = _
    rw [this]
theorem exists_algEquiv_conj_points_of_coordinates_eq [CharZero k] [IsAlgClosed Ω] (ht : IsTranscendenceBasis k t) (x y : RationalPoints₂ k t) (h : tx x = tx y) :
    ∃ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) ∧ ∀ a b : CoordinateIntegralClosure k t, b.1 = s a → y b = x a := by
  have := ht.isAlgebraic_field
  obtain ⟨g, hg⟩ := OpenSubgroupCriterionThirdCase.exists_algEquiv_mapping_point_kernel ht.1 (R := (CoordinateIntegralClosure k t).toSubring) (fun _ => Iff.rfl) (x : CoordinateIntegralClosure k t →+* k) (y : CoordinateIntegralClosure k t →+* k) (point_apply_eq_of_mem_adjoin x y h)
  refine ⟨g.restrictScalars k, fun i => g.commutes ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fun a b e => ?_⟩
  have q : y (b - algebraMap k _ (x a)) = 0 := hg (a - algebraMap k (CoordinateIntegralClosure k t) (x a) :) (b - algebraMap k (CoordinateIntegralClosure k t) (x a) :) (by
    change b.1 - algebraMap k Ω (x a) = g.restrictScalars k (a.1 - algebraMap k Ω (x a))
    rw [map_sub, AlgEquiv.commutes, e]) (by
    change x (a - algebraMap k _ (x a)) = 0
    simp)
  simpa [sub_eq_zero] using q
end
section
variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {d : ℕ} {t : Fin (d + 1) → Ω}
theorem exists_stable_intermediateField_transcendenceBasis (ht : IsTranscendenceBasis k t) : ∃ (L : IntermediateField k Ω) (u : Fin d → L), IsAlgClosed L ∧ (∀ i, (u i).1 = t i.succ) ∧
    IsTranscendenceBasis k u ∧ IsTranscendenceBasis L ![t 0] ∧ ∀ g : Ω ≃ₐ[k] Ω, (∀ i, g (t i) = t i) → ∀ a ∈ L, g a ∈ L := by
  let K := IntermediateField.adjoin k (Set.range fun i : Fin d => t i.succ)
  let L := (algebraicClosure K Ω).restrictScalars k
  have mem : ∀ a, a ∈ L ↔ IsAlgebraic (Algebra.adjoin k (Set.range fun i : Fin d => t i.succ)) a := fun a =>
    (mem_algebraicClosure_iff (F := K)).trans IntermediateField.isAlgebraic_adjoin_iff
  let u : Fin d → L := fun i => ⟨t i.succ, (mem _).2 (isAlgebraic_algebraMap
    (⟨t i.succ, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range fun i : Fin d => t i.succ)))⟩
  have hu : AlgebraicIndependent k u := .of_comp L.val (ht.1.comp _ (Fin.succ_injective d))
  have tr : Transcendental L (t 0) := by
    have := ht.1.transcendental_adjoin (s := Set.range Fin.succ) (i := 0) (by simp)
    rw [← Set.range_comp] at this
    exact Transcendental.algebraicClosure (F := K) (IntermediateField.transcendental_adjoin_iff.2 this)
  have hv : AlgebraicIndependent L ![t 0] := algebraicIndependent_iff_transcendental.2 tr
  refine ⟨L, u, (algebraicClosure.isAlgClosure K Ω).isAlgClosed, fun _ => rfl, hu.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩,
    hv.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩, fun g hg a ha => ?_⟩
  · have e : (Algebra.adjoin k (Set.range u)).map L.val = Algebra.adjoin k (Set.range fun i : Fin d => t i.succ) := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    have := (mem a).1 a.2
    rw [← e] at this
    exact this.of_ringHom_of_comp_eq (Subalgebra.equivMapOfInjective _ L.val L.val.injective).toRingEquiv.toRingHom L.val.toRingHom
      (Subalgebra.equivMapOfInjective _ L.val L.val.injective).surjective L.val.injective (RingHom.ext fun _ => rfl)
  · refine (ht.isAlgebraic.isAlgebraic a).tower_top_of_subalgebra_le (B := (Algebra.adjoin L (Set.range ![t 0])).restrictScalars k) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => exact Algebra.subset_adjoin (R := L) (s := Set.range ![t 0]) ⟨0, rfl⟩
    | succ i => exact (Algebra.adjoin L (Set.range ![t 0])).algebraMap_mem (u i)
  · have f : ∀ z : Algebra.adjoin k (Set.range fun i : Fin d => t i.succ), g z = z := fun z =>
      Algebra.adjoin_le (S := AlgHom.equalizer (g : Ω →ₐ[k] Ω) (AlgHom.id k Ω)) (by rintro _ ⟨i, rfl⟩; exact hg _) z.2
    exact (mem _).2 (((mem a).1 ha).algHom ⟨(g : Ω →+* Ω), f⟩)
end
theorem py_holds : PointFactorisation := by
  intro d k Ω _ _ _ _ _ _ _ t ht x
  obtain ⟨L, u, cl, hu, bu, bv, st⟩ := exists_stable_intermediateField_transcendenceBasis ht
  obtain ⟨y₀, hy⟩ := exists_point_with_coordinates₂ bv.1 fun _ => algebraMap k L (tx x 0)
  obtain ⟨z₀, hz⟩ := exists_point_with_coordinates₂ bu.1 fun i => tx x i.succ
  have m : ∀ a : CoordinateIntegralClosure k t, a.1 ∈ CoordinateIntegralClosure L ![t 0] := isIntegral_algHom_of_generators_mem ht.1 (CoordinateIntegralClosure k t).val ((Algebra.adjoin L (Set.range ![t 0])).restrictScalars k) fun i => by
    induction i using Fin.cases with
    | zero => exact Algebra.subset_adjoin (R := L) (s := Set.range ![t 0]) ⟨0, rfl⟩
    | succ i =>
      have := (Algebra.adjoin L (Set.range ![t 0])).algebraMap_mem (u i)
      change (u i).1 ∈ _ at this
      rw [hu] at this; exact this
  let φ : CoordinateIntegralClosure k t →ₐ[k] L := ⟨(y₀ : CoordinateIntegralClosure L ![t 0] →+* L).comp ((CoordinateIntegralClosure k t).val.toRingHom.codRestrict (CoordinateIntegralClosure L ![t 0]) m), fun c => y₀.commutes (algebraMap k L c)⟩
  have φ0 : φ (tA k t 0) = algebraMap k L (tx x 0) := hy 0
  have φs : ∀ i, φ (tA k t i.succ) = u i := fun i => (congrArg y₀ (Subtype.ext (hu i).symm)).trans (y₀.commutes (u i))
  have n : ∀ a, φ a ∈ CoordinateIntegralClosure k u := isIntegral_algHom_of_generators_mem ht.1 φ _ fun i => by
    induction i using Fin.cases with
    | zero => rw [φ0]; exact Subalgebra.algebraMap_mem _ _
    | succ i => rw [φs]; exact Algebra.subset_adjoin ⟨i, rfl⟩
  obtain ⟨g, gt, hg⟩ := exists_algEquiv_conj_points_of_coordinates_eq ht x (z₀.comp (φ.codRestrict _ n)) (funext fun i => by
    induction i using Fin.cases with
    | zero => exact ((congrArg z₀ (Subtype.ext φ0)).trans (z₀.commutes _)).symm
    | succ i => exact ((congrArg z₀ (Subtype.ext (φs i))).trans (hz i)).symm)
  have gt' : ∀ i, g.symm (t i) = t i := fun i => g.symm_apply_eq.2 (gt i).symm
  let σ : L ≃+* L :=
    { toFun := fun a => ⟨g a, st g gt a a.2⟩
      invFun := fun a => ⟨g.symm a, st g.symm gt' a a.2⟩
      left_inv := fun a => Subtype.ext (g.symm_apply_apply a)
      right_inv := fun a => Subtype.ext (g.apply_symm_apply a)
      map_mul' := fun a b => Subtype.ext (map_mul g a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add g a.1 b.1) }
  have g0 : ∀ i, (g : Ω →+* Ω) (![t 0] i) = ![t 0] i := fun i => by
    rw [Subsingleton.elim i 0]; exact gt 0
  obtain ⟨y, ey⟩ := exists_point_transport_by_automorphism (g : Ω →+* Ω) σ g0 (fun _ => rfl) y₀
  obtain ⟨z, ez⟩ := exists_point_transport_by_automorphism (σ : L →+* L) (RingEquiv.refl k) (fun i => Subtype.ext (by
    change g (u i).1 = _
    rw [hu, gt])) (fun c => Subtype.ext (g.commutes c)) z₀
  refine ⟨L, u, y, z, cl, hu, bu, bv, fun a => ?_⟩
  let a' : CoordinateIntegralClosure k t := ⟨g a, map_mem_coordinateIntegralClosure_of_semilinear (g : Ω →+* Ω) id gt g.commutes a a.2⟩
  have c : σ.symm (φ a') ∈ CoordinateIntegralClosure k u := map_mem_coordinateIntegralClosure_of_semilinear (σ.symm : L →+* L) id (fun i => Subtype.ext (by
    change g.symm (u i).1 = _
    rw [hu, gt'])) (fun c => Subtype.ext (g.symm.commutes c)) _ (n a')
  refine ⟨⟨a, m a⟩, ⟨_, c⟩, rfl, (ey _ ⟨a', m a'⟩ rfl).symm, ?_⟩
  exact (hg a a' rfl).symm.trans (ez ⟨_, c⟩ ⟨_, n a'⟩ (σ.apply_symm_apply _).symm).symm
end ProPGrothendieck.OpenSubgroupCriterionFalseCase
