import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.FixedCharacters

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
theorem pb_insert_image_eq_map_cv {k K C : Type} [Field k] [Field K] [Field C] [Algebra k K] [DecidableEq C] (S : Finset k) (x : K) (a : K →+* C) {b : k →+* C} (e : a.comp (algebraMap k K) = b) (n : a x ∉ b '' S) :
    pb (insert (a x) (S.image b)) = (cv S x).map a := by
  rw [pb, Finset.prod_insert (by simpa using n), Finset.prod_image b.injective.injOn, ← e]
  simp [cv, Polynomial.map_prod]
theorem isHyperbolicCurveProPGroup_curvePolynomial (pg : NormalClosedSubgroupCover) (m1 : M1) {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K] {S : Finset k} (hp : p ≠ 2) (h : 2 ≤ S.card) (ι : Nonempty (K →+* Qb p)) (x : K) :
    cv S x ≠ 0 ∧ (mq p (cv S x)).ker = PuncturedLineProPKernel p (tt K) (cv S x) ∧ Pf (GeometricProPGroup p (cv S x)) ∧ IsHyperbolicCurveProPGroup p (mq p (cv S x)) := by
  have f0 : cv S x ≠ 0 := ((monic_X_sub_C _).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)).ne_zero
  have r : ∀ a ∈ S, (cv S x).IsRoot (algebraMap k K a) := fun a m => by
    rw [IsRoot, cv, eval_mul, eval_prod, Finset.prod_eq_zero m (by simp), mul_zero]
  obtain ⟨a, m, b, n, c⟩ := Finset.one_lt_card.1 h
  have := (pg p K _ _ ∅ hp ι (transcendental_coordinate_and_isAlgebraic K).1 (transcendental_coordinate_and_isAlgebraic K).2 _ f0).1
  exact ⟨f0, (QuotientGroup.ker_mk' _).trans (normalCore_eq_self _), m1 p K _ _ _ hp ι f0 ((algebraMap k K).injective.ne c) (r a m) (r b n)⟩
theorem profinite_ker_of_continuous_galois_hom {E F C : Type} [Group E] [TopologicalSpace E] [Pf E] [Field F] [Field C] [Algebra F C] (_ : Algebra.IsAlgebraic F C) {q : E →* (C ≃ₐ[F] C)} (c : Continuous q) : Pf q.ker :=
  have : CompactSpace q.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  inferInstance
theorem generic_curve_automorphism_lift (pg : NormalClosedSubgroupCover) (gq : GaloisGroupStatement) (bc : ConstantBaseChange₂) (kb : LinearFactorRootsInTower) {p : ℕ} [Fact p.Prime] {F : Type} (C : Type) [Field F] [CharZero F] [Field C] [Algebra F C] [Algebra.IsAlgebraic F C] [IsAlgClosed C] (hp : p ≠ 2)
    (ε : Nonempty (F →+* Qb p)) {f : F[X]} (f0 : f ≠ 0) (kj : (mq p f).ker = PuncturedLineProPKernel p (tt F) f) (pf : Pf (GeometricProPGroup p f)) (hy : IsHyperbolicCurveProPGroup p (mq p f)) {f'} (e' : f' = f.map (algebraMap F C)) :
    ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (_ : Pf M) (π : M →* (C ≃ₐ[F] C)), Continuous π ∧ Function.Surjective π ∧ IsCenterFreeProPSubgroup p π.ker ∧ (∀ B, f = pb B → ∀ y ζ, IsPrimitiveRoot ζ p → π y ζ = ζ → ∀ u ∈ π.ker, y * u * y⁻¹ * u⁻¹ ∈ CharacterKernelMod p π.ker) ∧
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra C Ω) (_ : IsAlgClosed Ω) (t : Ω) (h : (Ω ≃ₐ[C⟮t⟯] Ω) →* π.ker), Transcendental C t ∧ Algebra.IsAlgebraic C⟮t⟯ Ω ∧ Continuous h ∧ Function.Surjective h ∧
        h.ker = fixingSubgroup _ (ProPTowerField p t f') ∧ ∀ y, ∃ s : Ω ≃+* Ω, (∀ c, s (algebraMap C Ω c) = algebraMap C Ω (π y c)) ∧ s t = t ∧ s '' ProPTowerField p t f' = ProPTowerField p t f' ∧
          ∀ u, ∃ v, (∀ z, v (s z) = s (u z)) ∧ (h v).1 = y * h u * y⁻¹ := by
  obtain ⟨u1, u2⟩ := transcendental_coordinate_and_isAlgebraic F
  let l : C →ₐ[F] RatFuncAlgebraicClosure₃ F := IsAlgClosed.lift
  let _ := l.toRingHom.toAlgebra
  have : IsScalarTower F C (RatFuncAlgebraicClosure₃ F) := .of_algHom l
  obtain ⟨ρ, r1, r2, r3, r4⟩ := exists_surjective_action_on_constants C u1
  let π : GeometricProPGroup p f →* (C ≃ₐ[F] C) := QuotientGroup.lift _ ρ ((normalCore_le _).trans (r3 ▸ map_subtype_le _))
  have kπ : π.ker = (Ge _).map (mq p f) := r3 ▸ QuotientGroup.ker_lift _ _ _
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_geometric_hom_ker_eq_fixingSubgroup C u1 hp ε hy.2.1 kj kπ pg bc f0 (congrArg _ e')
  have := pf.toT2Space
  refine ⟨_, _, _, pf, π, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 r1, fun σ => (r2 σ).elim fun s o => ⟨mq p _ s, o⟩, kπ ▸ gq p _ _ _ _ _ hp ε hy, fun B e y ζ hζ m => ?_,
    RatFuncAlgebraicClosure₃ F, _, _, inferInstance, tt F, h, u1.extendScalars _, isAlgebraic_adjoin_over_constants F _ _, h1, h2, h3, fun y => ?_⟩ <;> obtain ⟨s, rfl⟩ := hy.2.2.1 y
  · refine commutator_mem_kn_of_fixes_rootsOfUnity u1 hp ε hy.2.1 kj kπ kb e s fun z o => ?_
    obtain ⟨n, -, rfl⟩ := (hζ.map_of_injective (algebraMap C (RatFuncAlgebraicClosure₃ F)).injective).eq_pow_of_pow_eq_one o
    rw [map_pow, r4, show ρ s ζ = ζ from m]
  · exact ⟨s.toRingEquiv, r4 s, (algEquiv_adjoin_fixes_gen_and_constants s).1, h4 s⟩
set_option maxHeartbeats 800000 in
theorem genericCurveGroupExists_of (pg : ProPGrothendieck.ForallProSigmaSurfaceQuotients.NormalClosedSubgroupCover) (m1 : ProPGrothendieck.ForallProSigmaSurfaceQuotients.M1) (gq : ProPGrothendieck.ForallProSigmaSurfaceQuotients.GaloisGroupStatement) (bc : ProPGrothendieck.ForallProSigmaSurfaceQuotients.ConstantBaseChange₂) (kb : ProPGrothendieck.ForallProSigmaSurfaceQuotients.LinearFactorRootsInTower) (fx : ProPGrothendieck.ForallProSigmaSurfaceQuotients.FX) : ProPGrothendieck.ForallProSigmaSurfaceQuotients.GenericCurveGroupExists := by
  classical
  rintro p _ k _ _ _ S e ι q hp h2 ⟨-, i1, i2, i3, -, -⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨t1, t2⟩ := transcendental_coordinate_and_isAlgebraic k
  have ε : Nonempty (RatFuncAlgebraicClosure₃ k →+* Qb p) := (emb p (RatFuncAlgebraicClosure₃ k) k⟮tt k⟯ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p k _ ⟨k, _, inferInstance, fg_of_noetherian ⊤, ⟨.id _⟩⟩ (fg_top_iff.2 (essFiniteType_iff.2 ⟨{tt k}, by simp⟩)))).1
  have ε' : Nonempty (k⟮tt k⟯ →+* Qb p) := ε.map (·.comp (algebraMap _ _))
  have n0 : tt k ∉ algebraMap k (RatFuncAlgebraicClosure₃ k) '' S := fun ⟨c, _, o⟩ => t1 (o ▸ isAlgebraic_algebraMap c)
  obtain ⟨f0, kj, pf, hy⟩ := isHyperbolicCurveProPGroup_curvePolynomial pg m1 hp h2 ε' (AdjoinSimple.gen k (tt k))
  obtain ⟨M, _, _, pf, π, c, sj, g, kn, Ω, _, _, _, t, h, u1, u2, h1, h0, h3, h4⟩ := generic_curve_automorphism_lift pg gq bc kb (RatFuncAlgebraicClosure₃ k) hp ε' f0 kj pf hy
    (f' := pb (insert (tt k) (S.image (algebraMap k _)))) (pb_insert_image_eq_map_cv S (AdjoinSimple.gen k (tt k)) (algebraMap _ (RatFuncAlgebraicClosure₃ k)) (IsScalarTower.algebraMap_eq _ _ _).symm n0)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  refine ⟨_, _, _, pf, π, c, sj, g, fun y m => kn _ ((pb_insert_image_eq_map_cv S _ (.id _) (RingHom.id_comp _) fun ⟨c, a, o⟩ => n0 ⟨c, a, congrArg Subtype.val o⟩).trans Polynomial.map_id).symm y _ (hζ.map_of_injective ι.injective)
    ((i3 _ _).symm.trans (congrArg ι ((_root_.mem_fixingSubgroup_iff _).1 m ζ hζ.pow_eq_one))), ?_⟩
  rintro K _ _ e' x V ι' q' ee n1 ⟨v1, v2⟩ ⟨j0, j1, j2, j3, j4, j5⟩
  have : CharZero K := e'.charZero
  obtain ⟨w1, w2⟩ := transcendental_coordinate_and_isAlgebraic K
  obtain ⟨φ, a1, a2⟩ : ∃ φ : RatFuncAlgebraicClosure₃ k → Qb p, NodalCurveReduction.IsResidueMap₂ V φ ∧ ∀ x c, V.valuation (x - ι c) < 1 → x ∈ V ∧ φ x = c := by
    let _ := e.toRingHom.toAlgebra
    let _ := ι.toAlgebra
    have : IsScalarTower k (Qb p) (RatFuncAlgebraicClosure₃ k) := .of_algebraMap_eq fun c => (i2 c).symm
    have := isAlgebraic_adjoin_over_constants k (Qb p) (tt k)
    exact exists_residue_allPlacesRational₂ (tt k) (SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed v1.1 fun c => v1.2 _ ((i1 _).1 ⟨c, rfl⟩))
  have a3 := fun c => a2 (ι c) c (by simp)
  let _ := e'.toAlgebra
  let _ := ι'.toAlgebra
  have : IsScalarTower K (Qb p) (RatFuncAlgebraicClosure₃ K) := .of_algebraMap_eq fun c => (j2 c).symm
  have : Algebra.IsAlgebraic K (Qb p) := ⟨fun c => (isAlgebraic_algebraMap_iff ι'.injective).1 ((j1 _).1 ⟨c, rfl⟩)⟩
  obtain ⟨g0, kj', pf', hy'⟩ := isHyperbolicCurveProPGroup_curvePolynomial pg m1 hp h2 ⟨e'⟩ x
  obtain ⟨h', h1', h2', h3', h4'⟩ := exists_geometric_hom_ker_eq_fixingSubgroup (Qb p) w1 hp ⟨e'⟩ hy'.2.1 kj' j4 pg bc g0 (congrArg (ProPTowerField p (tt K)) (pb_insert_image_eq_map_cv S x e' ee n1))
  have b : ∀ c, algebraMap k (RatFuncAlgebraicClosure₃ k) c ∈ V ∧ φ (algebraMap k (RatFuncAlgebraicClosure₃ k) c) = e.toRingHom c := fun c => i2 c ▸ a3 _
  obtain ⟨T, T1, T2⟩ := fx p (RatFuncAlgebraicClosure₃ k) _ _ (insert (tt k) (S.image (algebraMap k _))) hp ε u1 u2 p (Qb p) _ _ (insert (e' x) (S.image e.toRingHom)) hp ⟨.id _⟩
    (w1.extendScalars _) (isAlgebraic_adjoin_over_constants K _ _) V φ rfl inferInstance inferInstance a1 (by simpa using ⟨(a2 _ _ v2).1, fun c _ => (b c).1⟩) (by
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_image, Finset.coe_image, ← (a2 _ _ v2).2]
      refine .insert ⟨?_, ?_, ?_⟩ ((a2 _ _ v2).2.symm ▸ n1)
      · rintro _ ⟨c, m, rfl⟩; exact ⟨c, m, (b c).2.symm⟩
      · rintro _ ⟨c, -, rfl⟩ _ ⟨d, -, rfl⟩ o
        rw [e.toRingHom.injective ((b c).2.symm.trans (o.trans (b d).2))]
      · rintro _ ⟨c, m, rfl⟩; exact ⟨_, ⟨c, m, rfl⟩, (b c).2⟩) (Finset.insert_nonempty _ _)
  have := profinite_ker_of_continuous_galois_hom t2 c
  have := profinite_ker_of_continuous_galois_hom inferInstance j0
  obtain ⟨i, hi⟩ := T1 _ _ h h' h1 h1' h0 h2' h3 h3'
  refine ⟨i, fun y kp m => ?_⟩
  obtain ⟨s, s1, s2, s3, s4⟩ := h4 y
  obtain ⟨s₀, c1, c2, c3⟩ := T2 s (π y).toRingEquiv 1 0 s1 kp (map_one _) (zero_mem _) (by simpa using s2) s3
  replace c1 : ∀ z, s₀ (ι' z) = ι' (q (mq p _ (π y)) z) := fun z => by
    have := c1 _ (a3 z).1
    rwa [(a3 z).2, show (π y).toRingEquiv (ι z) = _ from (i3 _ z).symm, (a3 _).2] at this
  rw [(a2 1 1 (by simp)).2, (a2 0 0 (by simp)).2, map_one, map_zero, one_mul, add_zero] at c2
  obtain ⟨s', o⟩ := exists_algEquiv_adjoin_eq_ringEquiv (K := K) s₀ (fun z => by rw [← j2, c1]; exact congrArg ι' ((_root_.mem_fixingSubgroup_iff _).1 (j5.le m) _ ⟨z, rfl⟩)) c2
  refine ⟨mq p _ s', AlgEquiv.ext fun z => ι'.injective ((j3 _ z).trans ((o _).trans (c1 z))), fun u v r => ?_⟩
  obtain ⟨u, rfl⟩ := h0 u
  obtain ⟨u', d⟩ := h2' (i (h u))
  obtain ⟨w, d1, d2⟩ := s4 u
  obtain ⟨w', d3, d4⟩ := (h4' s').2 u'
  rw [show v = h w from Subtype.ext (r.trans d2.symm), (hi w w').1 (c3 u w u' w' d1 (by simpa only [o] using d3) ((hi u u').2 d.symm)), d4, d]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
