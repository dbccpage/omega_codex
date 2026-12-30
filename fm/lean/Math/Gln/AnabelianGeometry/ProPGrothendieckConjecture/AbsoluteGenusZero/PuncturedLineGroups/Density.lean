import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CurveGroupSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PuncturedLineGroups.ConjugatePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem conj_padic_hom_eq_of_conj_generator {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D] [Pf D] (c c' : Multiplicative ℤ_[p] →ₜ* D) {s : D} {u : ℤ_[p]}
    (h : s * c (ofAdd 1) * s⁻¹ = c' (ofAdd u)) (t : ℤ_[p]) : s * c (ofAdd t) * s⁻¹ = c' (ofAdd (u * t)) := by
  refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq ((continuous_const.mul (c.continuous.comp continuous_ofAdd)).mul continuous_const)
    (c'.continuous.comp (continuous_ofAdd.comp (continuous_const_mul u)))) fun n => ?_
  rw [mul_comm _ (n : ℤ_[p]), ← nsmul_eq_mul, ← nsmul_one, ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, ← conj_pow, h]
theorem exists_mem_iv_eq_conj {k F P E : Type} [Field k] [Field F] [Algebra k F] [Group P] [Group E] {M : IntermediateField k F} {h : Ge M →* P} {j : P → E} {i : (F ≃ₐ[M] F) →* E}
    (hj : ∀ s, j (h s) = i s.1) (s : F ≃ₐ[M] F) {V W : ValuationSubring F} (e : ∀ z, s z ∈ W ↔ z ∈ V) {q} (m : q ∈ InertiaImage h V) : ∃ q' ∈ InertiaImage h W, j q' = i s * j q * (i s)⁻¹ := by
  obtain ⟨u, m, rfl⟩ := m
  refine ⟨_, ⟨⟨s * u.1 * s⁻¹, (hs_mem _).2 fun x o => ?_⟩, fun x o => ?_, rfl⟩, by rw [hj, hj, map_mul, map_mul, map_inv]⟩
  · exact (congrArg s ((hs_mem _).1 u.2 _ (o.algHom (s.symm.restrictScalars k).toAlgHom))).trans (s.apply_symm_apply x)
  · obtain ⟨y, rfl⟩ := s.surjective x
    have := (MarkedLine.ac_lt s.toRingEquiv e _).2 (m y ((e y).1 o))
    simpa using this
section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B P E B' P' E' : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group B'] [TopologicalSpace B'] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] {χ : B →* ℤ_[p]ˣ} {X : Mx χ 0 (n + 3) P E} {r : B' →* E} (A : AddedCusp X r P' E')
omit [Pf E] [Pf P'] [Pf E'] in
theorem map_last_cusp_eq_one₂ (t) : A.φ (A.N.S.c (Fin.last _) t) = 1 := by
  have : A.φ (A.N.S.c (Fin.last _) (ofAdd 1)) = 1 := A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  simpa using conj_padic_hom_eq_of_conj_generator (A.φ.comp (A.N.S.c (Fin.last _))) 1 (s := 1) (u := 0) (by simpa using this) (toAdd t)
omit [Pf E] [Pf E'] in
theorem map_eq_one_of_normalizes_last_cusp {q : P'} {t t' : ℤ_[p]} (a : q * A.N.S.c (Fin.last _) (ofAdd 1) * q⁻¹ = A.N.S.c (Fin.last _) (ofAdd t')) (b : q * A.N.S.c (Fin.last _) (ofAdd t) * q⁻¹ = A.N.S.c (Fin.last _) (ofAdd 1)) :
    A.φ q = 1 := by
  obtain ⟨c, d, e⟩ := (unitriangular_CU_holds p 0 _ P' A.N.S (by omega)).2.2 (Fin.last _)
  have u : t * t' = 1 := (mul_comm _ _).trans (ofAdd.injective (c ((conj_padic_hom_eq_of_conj_generator _ _ a t).symm.trans b)))
  have := (e _ (Units.mkOfMulEqOne _ _ u) (isConj_iff.2 ⟨q, b⟩)).2
  obtain rfl : t = 1 := congrArg Units.val this
  obtain ⟨s, rfl⟩ := d q (mul_inv_eq_iff_eq_mul.1 b)
  exact map_last_cusp_eq_one₂ A s
omit [Pf P] [Pf E] [Pf P'] in
theorem exists_decomposition_normalizing_last_cusp (x : E') : ∃ q e, ∃ u : ℤ_[p]ˣ, x = A.N.j q * e ∧ A.f e = r (A.N.π x) ∧ ∀ t, e * A.N.j (A.N.S.c (Fin.last _) (ofAdd t)) * e⁻¹ = A.N.j (A.N.S.c (Fin.last _) (ofAdd (u * t))) := by
  obtain ⟨e, a, b, c⟩ := A.pt (A.N.π x)
  obtain ⟨q, d⟩ := (A.N.ex (x * e⁻¹)).1 (by rw [map_mul, map_inv, a, mul_inv_cancel])
  exact ⟨q, e, _, by rw [d, inv_mul_cancel_right], b, conj_padic_hom_eq_of_conj_generator (A.N.j.comp _) (A.N.j.comp _) c⟩
omit [Pf E] [Pf P'] [Pf E'] in
theorem inertia_groups_eq_image : CuspidalInertiaGroups X.S = (A.φ '' ·) '' CuspidalInertiaGroups A.N.S := by
  choose y hy using fun i => isConj_iff.1 (A.old i)
  have w : ∀ i t, A.φ (A.N.S.c i.castSucc t) = y i * X.S.c i t * (y i)⁻¹ := fun i t => by
    simpa using (conj_padic_hom_eq_of_conj_generator (X.S.c i) (A.φ.comp (A.N.S.c i.castSucc)) (u := 1) (hy i) (toAdd t)).symm
  ext H
  constructor
  · rintro (rfl | ⟨i, q, rfl⟩)
    · exact ⟨_, .inl rfl, by simp⟩
    · obtain ⟨z, e⟩ := A.onto (q * (y i)⁻¹)
      refine ⟨_, .inr ⟨i.castSucc, z, rfl⟩, (Set.range_comp _ _).symm.trans (congrArg _ (funext fun t => ?_))⟩
      simp [w, e, mul_assoc]
  · rintro ⟨_, rfl | ⟨i, q, rfl⟩, rfl⟩
    · exact .inl (by simp)
    induction i using Fin.lastCases with
    | last => exact .inl ((Set.range_comp _ _).symm.trans ((congrArg _ (funext fun t => by simp [map_last_cusp_eq_one₂])).trans Set.range_const))
    | cast i => exact .inr ⟨i, A.φ q * y i, (Set.range_comp _ _).symm.trans (congrArg _ (funext fun t => by simp [w, mul_assoc]))⟩
omit [Pf E] [Pf E'] in
theorem puncturedLineDensity_mc {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F] [IsAlgClosed F] {M : IntermediateField k F} {C} {h : Ge M →* P'} {i : (F ≃ₐ[M] F) →* E'}
    (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups A.N.S) M C h) (hj : ∀ s, A.N.j (h s) = i s.1) {V} (v : IsPlaceTrivialOnConstants k V) (e : InertiaImage h V = Set.range fun t => A.N.S.c (Fin.last _) (ofAdd t)) :
    ∃ C', IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups X.S) M C' (A.φ.toMonoidHom.comp h) := by
  obtain ⟨cv, hc, hs, hk, -, hI⟩ := mc
  have := cv.2.2.2.1
  have := compactSpace_Ge M
  let g := A.φ.toMonoidHom.comp h
  have gc : Continuous g := A.φ.continuous.comp hc
  have gs : Function.Surjective g := A.onto.comp hs
  let C' : Set (ValuationSubring M) := {W | ∃ U, IsPlaceTrivialOnConstants k U ∧ U.comap (algebraMap M F) = W ∧ ∃ s : Ge M, (∀ x ∈ U, U.valuation (s.1 x - x) < 1) ∧ g s ≠ 1}
  have le : C' ⊆ C := fun W ⟨U, a, b, s, c, d⟩ => by_contra fun o => d (by
    have : h s = 1 := hk.ge (Subgroup.mem_sInf.2 fun Y y => y.2.2.2 U a (b ▸ o) s c)
    simp [g, this])
  have nv : V.comap (algebraMap M F) ∉ C' := fun ⟨U, a, b, s, c, d⟩ => d (X.inj (by
    obtain ⟨x, u, l, m⟩ := exists_conj_inertia_of_same_place b.symm s c
    obtain ⟨t, o⟩ := e.subset ⟨u, m, rfl⟩
    have z : A.f (i u.1) = 1 := by rw [← hj, A.fj, ← o, map_last_cusp_eq_one₂, map_one]
    have l : s.1 = x * u.1 * x⁻¹ := eq_mul_inv_of_mul_eq (AlgEquiv.ext l)
    show X.j (A.φ (h s)) = _
    rw [← A.fj, hj, l]
    simp [z]))
  have ke : g.ker = NuS M C' {p} := by
    refine le_antisymm (fun s o => Subgroup.mem_sInf.2 fun U hU => ?_) fun s o => by_contra fun n => ?_
    · obtain ⟨a, b, c, d⟩ := hU
      have l : h.ker ≤ U := hk.le.trans (sInf_le ⟨a, b, c, fun W w m => d W w fun x => m (le x)⟩)
      have := a.map h hs
      have cl : IsClosed (U.map h : Set P') := (((U.isClosed_of_isOpen b).isCompact).image hc).isClosed
      obtain ⟨u, m, q⟩ := e.superset ⟨1, rfl⟩
      have : h s ∈ U.map h := closure_minimal (Subgroup.normalClosure_le_normal (N := U.map h) (Set.singleton_subset_iff.2 ⟨u, d V v nv u m, q⟩)) cl (A.ker.le o)
      rwa [← Subgroup.mem_comap, Subgroup.comap_map_eq_self l] at this
    · obtain ⟨U, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := g s)) (Ne.symm n)
      obtain ⟨m, q⟩ := X.S.pro U.toOpenSubgroup
      refine l (show g s ∈ U.toSubgroup from Subgroup.mem_sInf.1 o (U.toSubgroup.comap g) ⟨U.isNormal'.comap g, U.isOpen'.preimage gc, fun a b c => ?_, fun W w d t f => ?_⟩) rfl
      · rw [Subgroup.index_comap_of_surjective _ gs, q] at c
        exact (Nat.prime_dvd_prime_iff_eq b Fact.out).1 (b.dvd_of_dvd_pow c)
      · have : g t = 1 := by_contra fun o => d ⟨W, w, rfl, t, f, o⟩
        simp [this]
  refine ⟨C', ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, cv.2.2.2.2.subset le⟩, gc, gs, ke, ?_, ?_⟩
  · obtain ⟨a, -, b⟩ := unitriangular_CU_holds p 0 _ P X.S (by omega)
    by_contra! o
    have : X.S.c 0 (ofAdd 1) ∈ Subgroup.center P := Subgroup.mem_center_iff.2 fun y => by
      obtain ⟨y, rfl⟩ := gs y
      obtain ⟨x, f⟩ := gs (X.S.c 0 (ofAdd 1))
      have := ke.ge (o y x)
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, f, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact this
    rw [a, Subgroup.mem_bot, ← map_one (X.S.c 0)] at this
    simpa using (b 0).1 this
  · rw [inertia_groups_eq_image A, hI]
    ext H
    exact ⟨fun ⟨_, ⟨W, a, rfl⟩, b⟩ => ⟨W, a, b.symm.trans (Set.image_comp _ _ _).symm⟩, fun ⟨W, a, b⟩ => ⟨_, ⟨W, a, rfl⟩, (b.trans (Set.image_comp A.φ h _)).symm⟩⟩
end
theorem pointOfFilledCusp_holds : PointOfFilledCusp := by
  rintro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X - P' E' P'' E'' _ _ _ _ _ _ _ _ _ _ _ _ d A U α N - sd - e1 e2 e3 k κ _ _ _ ι ⟨ac, -, ⟨ε⟩, -⟩ ⟨F, _, _, _, M, θ, h, i, ⟨C, mc⟩, ic, hj, hθ⟩
  rw [e1] at mc
  rw [e2] at hj
  rw [e3] at hθ
  have : CharZero k := (ε.comp (algebraMap k κ)).charZero
  have := mc.1.2.2.2.1
  let a : Cusp₂ A.N.S := ⟨fun t => A.N.S.c (Fin.last _) (ofAdd t), Fin.last _, 1, by simp⟩
  obtain ⟨V, v, e⟩ := exists_place_inertiaImage_eq_range mc a
  have b : ∀ x, X.π (A.f x) = A.N.π x := fun x => (A.base x).trans (sd _)
  refine ⟨F, _, _, ‹_›, M, θ, A.φ.toMonoidHom.comp h, A.f.toMonoidHom.comp i, ⟨puncturedLineDensity_mc A mc hj v e, A.f.continuous.comp ic, fun s => (A.fj _).symm.trans (congrArg A.f (hj s)),
    fun s y => (congrArg (fun g : Ω ≃ₐ[K] Ω => θ (ι (g y))) (b _)).trans (hθ s y)⟩, V, v, ?_, fun s o => ?_, fun σ => ?_⟩
  · refine (Set.image_comp A.φ h _).trans ((congrArg _ e).trans ((Set.range_comp _ _).symm.trans ((congrArg _ (funext fun t => map_last_cusp_eq_one₂ A _)).trans Set.range_const)))
  · obtain ⟨q, x, u, c, f, g⟩ := exists_decomposition_normalizing_last_cusp A (i s)
    obtain ⟨_, m, l⟩ := exists_mem_iv_eq_conj hj s o (e.superset ⟨u⁻¹.1, rfl⟩)
    obtain ⟨t', rfl⟩ := e.subset m
    obtain ⟨_, m, l'⟩ := exists_mem_iv_eq_conj hj s⁻¹ (V := V) (W := V) (fun z => by rw [← o]; simp) (e.superset ⟨1, rfl⟩)
    obtain ⟨t, rfl⟩ := e.subset m
    have := map_eq_one_of_normalizes_last_cusp A (q := q) (t := u * t) (t' := t') (A.N.inj (by
      rw [map_mul, map_mul, map_inv, ← u.mul_inv, ← g]
      exact Eq.trans (by rw [c]; simp [a, mul_assoc]) l.symm)) (A.N.inj (by
      rw [map_mul, map_mul, map_inv, ← g]
      simp only [a] at l'
      rw [l', map_inv, c]; simp [mul_assoc]))
    show d (X.π (A.f (i s))) = A.f (i s)
    rw [b, ← f, c, map_mul, A.fj, this, map_one, one_mul]
  · obtain ⟨π, p1, p2, -⟩ := MarkedLine.exists_surjective_restriction_to_constants θ M mc.1.2.2.1
    obtain ⟨s, rfl⟩ := p2 σ
    obtain ⟨q, x, u, c, -, g⟩ := exists_decomposition_normalizing_last_cusp A (i s)
    obtain ⟨y, rfl⟩ := mc.2.2.1 q
    have c : i (y⁻¹.1 * s) = x := by rw [map_mul, c, ← hj, map_inv, map_inv, inv_mul_cancel_left]
    set s' := y⁻¹.1 * s with es
    have o : ∀ z, s' z ∈ V.comap (s'⁻¹ : F ≃ₐ[M] F) ↔ z ∈ V := fun z => by simp
    obtain ⟨w, l⟩ := places_conj_of_same_cusp_group θ ε mc (a := a) (pl_comap_algEquiv M v s'⁻¹) v (Set.ext fun q => ⟨fun m => by
      obtain ⟨_, m, l⟩ := exists_mem_iv_eq_conj hj s'⁻¹ (W := V) (fun z => Iff.rfl) m
      obtain ⟨t, rfl⟩ := e.subset m
      refine ⟨u * t, A.N.inj ((g t).symm.trans ?_)⟩
      simp only [a] at l
      rw [l, map_inv, c]; simp [mul_assoc], fun ⟨t, f⟩ => by
      obtain ⟨_, m, l⟩ := exists_mem_iv_eq_conj hj s' o (e.superset ⟨u⁻¹.1 * t, rfl⟩)
      simp only [a] at l f
      rw [c, g, u.mul_inv_cancel_left, f] at l
      exact A.N.inj l ▸ m⟩) e
    refine ⟨w.1 * s', fun z => (l _).trans (o z), fun z => ?_⟩
    have al : IsAlgebraic k (θ (π s z)) := (Algebra.IsAlgebraic.isAlgebraic _).algHom θ
    rw [es, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← p1, (hs_mem _).1 y⁻¹.2 _ al, (hs_mem _).1 w.2 _ al]
end ProPGrothendieck.AbsoluteGenusZero
