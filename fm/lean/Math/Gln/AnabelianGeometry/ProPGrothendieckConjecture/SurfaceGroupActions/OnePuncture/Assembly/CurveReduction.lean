import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.PointOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData totallyDisconnectedSpace_of_exact exists_continuous_conj_action_on_normal)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem cyclicClosure_conj_inv_eq_image {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] (q x : Q) : (Cyc (q * x⁻¹ * q⁻¹) : Set Q) = (q * · * q⁻¹) '' Cyc x := by
  have c : Continuous (q * · * q⁻¹) := by fun_prop
  rw [Cyc, Cyc, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, ← c.isClosedMap.closure_image_eq_of_continuous c, ← Subgroup.zpowers_inv (g := x)]
  exact congrArg (fun S : Subgroup Q => closure (S : Set Q)) ((MulAut.conj q).toMonoidHom.map_zpowers x⁻¹).symm
theorem exists_finiteDimensional_intermediateField_equiv {A K L M : Type} [Field A] [Field K] [Field L] [Field M] [Algebra A K] [Algebra K L] [Algebra A M] (ι : L ≃+* M) (h : ∀ c : A, ι (algebraMap K _ (algebraMap _ K c)) = algebraMap _ _ c)
    (k : IntermediateField A M) [FiniteDimensional A k] (m : ∀ c, ι (algebraMap K L c) ∈ k) : ∃ (k' : IntermediateField K L) (f : k ≃+* k'), FiniteDimensional K k' ∧ ∀ a, ι.symm (algebraMap k M a) = algebraMap k' L (f a) := by
  let k' : IntermediateField K L := (k.toSubfield.comap ι.toRingHom).toIntermediateField m
  let f : k ≃+* k' := .ofBijective ((ι.symm.toRingHom.comp (algebraMap k M)).codRestrict k' fun x => show ι _ ∈ k by simp) ⟨RingHom.injective _, fun y => ⟨⟨ι y, y.2⟩, Subtype.ext (ι.symm_apply_apply _)⟩⟩
  exact ⟨k', f, Module.Finite.of_surjective (σ := algebraMap A K) ⟨f.toAddMonoidHom.toAddHom, fun c x => Subtype.ext (ι.symm_apply_eq.2 (by
    show c • x.1 = ι (algebraMap A K c • ι.symm x.1)
    simp [Algebra.smul_def, h]))⟩ f.surjective, fun _ => rfl⟩
theorem onePuncture_FL1_of_curveReduction : BasePointsGroupTheoretic → LoopAndCapProperties → PuncturedWeightsAtPoint → CappedClassesNoFiniteOrbit → FibreTransport₂ → OneLegFibreIsCurve → SurfaceActionLimitTower.HyperbolicOneFibreCriterion → SurfaceActionLimitTower.OnePunctureOpenImageCriterion := by
  intro fa cp wg nc tc ln fm p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π u hp cv f1 ix cj ij cπ sπ kπ li cu u1 hu op
  obtain ⟨_, -, -, V, B, -, -, -, -, -, v, hB, -⟩ := C.fp_of wh_holds₂ p K Ω F D hp cv
  obtain ⟨r, ι, h1, h2, P⟩ := fa p K Ω F D hp cv
  replace P := P V B v hB
  have : T2Space Q := .of_injective_continuous ij cj
  have := totallyDisconnectedSpace_of_exact cj ij cπ kπ
  have : j.range.Normal := kπ ▸ inferInstance
  have hP : ProP p Q := fun U o _ => ix ⟨U, o⟩
  obtain ⟨κ, ck, i1⟩ := exists_continuous_conj_action_on_normal cj ij
  have : CharZero Ω := (((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).charZero_iff (RingHom.injective _)).1 inferInstance
  have χ : ∀ s : Ω ≃ₐ[F] Ω, cyclotomicCharacter Ω p s.toRingEquiv = padicCyclotomicChar (r s) := fun s =>
    CurvesBelowTowersStatements.chi_eq p ((algebraMap _ Ω).comp ι.symm.toRingHom) (r s).toRingEquiv _ <| ι.surjective.forall.2 fun c => by
      have := h2 s c ⟨s c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom (s.restrictScalars K).toAlgHom)⟩ rfl
      simpa using congrArg Subtype.val (ι.symm_apply_eq.2 this.symm)
  have hk : ∀ e, ∃ q, κ e (rel a b) = q * u (.ofAdd (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ)) * q⁻¹ := fun e => (hu e).imp fun q k => ij (by rw [i1, k, χ])
  have ine : ∀ e, (∃ W, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D W ∧ ∀ y ∈ W, W.valuation (π e y - y) < 1) → ∃ q, κ e = MulAut.conj q := by
    rintro e ⟨W, w, z⟩
    obtain ⟨e', x, y⟩ := li W w _ z
    obtain ⟨q, z⟩ := kπ.le (show e * e'⁻¹ ∈ π.ker by simp [x])
    exact ⟨q, MulEquiv.ext fun x => ij (by simp [i1, z, mul_assoc, ← mul_assoc (j x), ← y])⟩
  obtain ⟨ms, ur, -, c4, -⟩ := cp p Q g a b u hp hP f1 cu u1
  obtain ⟨N, hN⟩ := id op
  have W := wg p Q g a b u hp hP f1 cu u1 _ E r B _ j π κ N P cj ij cπ sπ kπ i1 ine hk fun x y z w => by
    obtain ⟨e, c, e1, e2, e3⟩ := hN x y z w
    obtain rfl : c = κ e := funext fun q => ij (by rw [e2, i1])
    exact ⟨e, AlgEquiv.ext <| ι.surjective.forall.2 fun c => (h2 _ c c ((mem_fixingSubgroup_iff _).1 e1 _ (mem_algebraicClosure_iff.1 c.2)).symm).symm, e3⟩
  have : CompactSpace (B.comap π) := isCompact_iff_compactSpace.1 (P.cl.preimage cπ).isCompact
  have j1 : ∀ q, π (j q) = 1 := fun q => kπ.ge ⟨q, rfl⟩
  obtain ⟨k, fd, kr, cm⟩ := ln p Q (B.comap π) g 1 a b _ (j.codRestrict _ fun q => show π _ ∈ B from j1 q ▸ one_mem B) (r.comp (π.comp (Subgroup.subtype _))) (κ.comp (Subgroup.subtype _)) hp hP ms
    (cj.subtype_mk _) (fun _ _ e => ij (congrArg Subtype.val e)) (P.cr.comp (cπ.comp continuous_subtype_val)) (Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
      filter_upwards [P.nb _ univ_mem]
      rintro _ ⟨s, -, m, rfl⟩
      obtain ⟨e, rfl⟩ := sπ s
      exact ⟨⟨e, m⟩, rfl⟩)) (fun e q => ⟨Subtype.ext (i1 e q), show r (π (j q)) = 1 by rw [j1, map_one]⟩) (fun e m => ine e (P.bi _ e.2 m))
    (fun _ => ⟨u.comp invMonoidHom, cu.comp continuous_inv, by simp [u1], fun e => (hk e).imp fun q k => by simp [k, mul_assoc]⟩)
    (fun O f cf => Submodule.span_mono (by exact fun ψ ⟨x, y, m, z, w⟩ => ⟨x, y, m, z, ((continuous_subtype_val.tendsto' (1 : B.comap π) 1 rfl).eventually w).mono fun e k _ => k e.2⟩) (W O f cf))
    f1.1 rfl fun _ y n U => by
      obtain ⟨S, s1, s2⟩ := isOpen_induced_iff.1 U.isOpen
      obtain ⟨U', k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s1 (s2.ge U.one_mem)
      obtain ⟨e, m, l, t⟩ := nc p K Ω Q E F D j π V hp cv ix cj ij cπ sπ kπ li v g a b u f1 cu u1 hu op y (fun o => n (Subgroup.topologicalClosure_mono (Subgroup.normalClosure_le_normal
        (Set.singleton_subset_iff.2 (inv_mem_iff.1 (Subgroup.subset_normalClosure (s := {(rel a b)⁻¹}) rfl)))) o)) U'.toOpenSubgroup
      exact ⟨⟨e, (hB _).2 l⟩, s2.le (k m), fun q o => t q ⟨_, o, i1 _ _⟩⟩
  obtain ⟨k', f, fd, hf⟩ := exists_finiteDimensional_intermediateField_equiv ι h1 k fun c => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, kr]
    rintro ⟨_, e, rfl⟩
    exact (h2 _ _ _ (((π e).restrictScalars K).commutes c).symm).symm
  refine fm p {p} K Ω Q E F D _ j π V k' hp rfl cv cj ij cπ sπ kπ li ?_ v fd ?_
  · rintro e x ⟨_, rfl | ⟨q, rfl⟩, m⟩
    · exact ⟨1, ⟨_, .inl rfl, rfl⟩, by simp [show x = 1 from m]⟩
    obtain ⟨t, rfl⟩ := m
    obtain ⟨q', l⟩ := hk e
    have := (c4 (κ e) _ _ (ck.comp (Continuous.prodMk_right e)) l).1 t.toAdd
    exact ⟨κ e _, ⟨_, .inr ⟨κ e q * q', rfl⟩, _, by rw [map_mul, map_mul, map_inv, show κ e (u t) = _ from this]; simp only [mul_assoc, mul_inv_rev]; rfl⟩, i1 _ _⟩
  · refine cast (congrArg (SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} · _) ?_) (tc p {p} Q Q _ _ _ _ (.refl Q) f ι.symm _ _ _ continuous_id hf ?_ cm)
    · simp [cyclicClosure_conj_inv_eq_image, ← ur, ← Set.range_comp, Function.comp_def]
    rintro σ σ' c h ⟨e, x, y, z⟩
    exact ⟨⟨e, (hB _).2 x⟩, funext <| ι.surjective.forall.2 fun w => (ι.symm_apply_eq.1 (h _)).trans (h2 _ _ _ (by simp [y])), funext fun q => ij ((z q).trans (i1 _ _).symm)⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
