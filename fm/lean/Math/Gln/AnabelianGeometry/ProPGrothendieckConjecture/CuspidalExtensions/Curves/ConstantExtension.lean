import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.TranscendentalEmbeddings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup Polynomial
theorem exists_continuous_galois_restriction₂ {L Ω L' Ω' : Type} [Field L] [Field Ω] [Algebra L Ω] [Normal L Ω] [Field L'] [Field Ω'] [Algebra L' Ω'] [Algebra.IsAlgebraic L' Ω'] (u : Ω →+* Ω')
    (h : ∀ c, ∃ c', algebraMap L' Ω' c' = u (algebraMap L Ω c)) : ∃ b : (Ω' ≃ₐ[L'] Ω') →* (Ω ≃ₐ[L] Ω), Continuous b ∧ ∀ γ z, u (b γ z) = γ (u z) := by
  classical
  let := u.toAlgebra
  let := (u.comp (algebraMap L Ω)).toAlgebra
  have : IsScalarTower L Ω Ω' := .of_algebraMap_eq fun _ => rfl
  choose b e using fun γ : Ω' ≃ₐ[L'] Ω' => show ∃ s : Ω ≃ₐ[L] Ω, ∀ z, u (s z) = γ (u z) from
    ⟨_, AlgEquiv.restrictNormal_commutes { γ.toRingEquiv with commutes' := fun c => let ⟨c', o⟩ := h c; (congrArg γ o.symm).trans ((γ.commutes c').trans o) } Ω⟩
  refine ⟨.mk' b fun s t => AlgEquiv.ext fun z => u.injective (by simp [e]), continuous_of_continuousAt_one _ fun U m => ?_, e⟩
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at m
  obtain ⟨S, m⟩ := m
  exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image u, fun γ o => m _ fun z w => u.injective ((e γ z).trans (o _ (Finset.mem_image_of_mem u w)))⟩
theorem valuation_map_lt_one_iff₆ {A B : Type} [Field A] [Field B] (f : A →+* B) {V : ValuationSubring A} {W : ValuationSubring B} (h : ∀ z, z ∈ V ↔ f z ∈ W) (z : A) :
    W.valuation (f z) < 1 ↔ V.valuation z < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, h, map_inv₀, map_eq_zero]
theorem eq_of_valuation_map_sub_lt_one {A B : Type} [Field A] [Field B] (f : A →+* B) {W : ValuationSubring B} (h : ∀ z, f z ∈ W) {x y : A} (o : W.valuation (f x - f y) < 1) : x = y := by
  rw [← map_sub, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero] at o
  exact sub_eq_zero.1 (o.resolve_right (not_not.2 (h _)))
theorem map_mem_valuationSubring_of_isAlgebraic {M A B : Type} [Field M] [Field A] [Algebra M A] [Algebra.IsAlgebraic M A] [Field B] (f : A →+* B) {W : ValuationSubring B} (h : ∀ z, f (algebraMap M A z) ∈ W) (z) : f z ∈ W := by
  let := ((algebraMap M A).codRestrict (W.comap f) h).toAlgebra
  have : IsScalarTower M (W.comap f) A := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := M) z).tower_top (A := W.comap f))
  exact y.2
theorem exists_fixed_subfield_normal_of_open_stabilisers {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Field M] (a : G →* RingAut M) (o : ∀ z, IsOpen {e | a e z = z}) :
    ∃ L : Subfield M, (∀ z, z ∈ L ↔ ∀ e, a e z = z) ∧ Normal L M := by
  classical
  let := MulSemiringAction.compHom M a
  refine ⟨FixedPoints.subfield G M, fun _ => .rfl, normal_iff.2 fun z => ?_⟩
  have := (MulAction.stabilizer G z).quotient_finite_of_isOpen (o z)
  have := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G z).symm
  have := Fintype.ofFinite (MulAction.orbit G z)
  have m := monic_prod_X_sub_C (fun w : MulAction.orbit G z => w.1) Finset.univ
  have s := Splits.prod (s := Finset.univ) fun (w : MulAction.orbit G z) _ => Splits.X_sub_C w.1
  have t : ∀ g : G, (∏ w : MulAction.orbit G z, (X - C w.1)).map (a g : M →+* M) = ∏ w : MulAction.orbit G z, (X - C w.1) := fun g => by
    rw [Polynomial.map_prod]
    exact Fintype.prod_equiv (MulAction.toPerm g) _ _ fun w => by rw [Polynomial.map_sub, map_X, map_C]; rfl
  have r : (∏ w : MulAction.orbit G z, (X - C w.1)).eval z = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨z, MulAction.mem_orbit_self z⟩) (by simp)
  generalize ∏ w : MulAction.orbit G z, (X - C w.1) = Q at m s t r
  obtain ⟨P, rfl, -, n⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (FixedPoints.subfield G M) M) ((lifts_iff_coeff_lifts Q).2 fun n =>
    ⟨⟨Q.coeff n, fun g => (coeff_map (a g : M →+* M) n).symm.trans (congrArg (coeff · n) (t g))⟩, rfl⟩) m
  rw [eval_map_algebraMap] at r
  exact ⟨⟨P, n, r⟩, s.of_dvd m.ne_zero (Polynomial.map_dvd _ (minpoly.dvd _ z r))⟩
variable {k k' M : Type} [Field k] [Field k'] [CharZero k] [CharZero k'] [IsAlgClosed k] [Algebra k k'] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
  [Algebra k M] [IsScalarTower k (RatFunc k) M]
theorem mem_subfield_constantExtension_of_generators (S : Subfield (AdjoinRoot (constExtMinpoly k k' M))) (h1 : ∀ c, algebraMap k' _ c ∈ S) (h2 : ∀ z, toConstantExtension₂ k k' M z ∈ S) (z) : z ∈ S := by
  obtain ⟨n, b, b', e⟩ := disj_basis (isConstExt_ruptureEmbedding k k' M)
  have x : ∀ q : k'[X], algebraMap (RatFunc k') _ (algebraMap _ _ q) ∈ S := fun q => by
    induction q using Polynomial.induction_on with
    | C c => exact h1 c
    | add _ _ u v => simpa only [map_add] using add_mem u v
    | monomial n c u =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, ← Polynomial.map_X (algebraMap k k'), ← disj_constExt_alg, ← (isConstExt_ruptureEmbedding k k' M).base, Polynomial.map_X]
      exact mul_mem u (h2 _)
  rw [← b'.sum_repr z]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, e, ← RatFunc.num_div_denom (b'.repr z i), map_div₀]
  exact mul_mem (div_mem (x _) (x _)) (h2 _)
theorem constantExtension_map_notMem_range_algebraMap [IsAlgClosed k'] {w : M} (h : w ∉ Set.range (algebraMap k M)) : toConstantExtension₂ k k' M w ∉ Set.range (algebraMap k' _) := fun ⟨c, e⟩ => by
  have := LinearIndependent.pair_iff.1 (show LinearIndependent k' ![1, toConstantExtension₂ k k' M w] by
    convert FunctionFieldAdelesRiemannRoch.linearIndependent_constExt (isConstExt_ruptureEmbedding k k' M) ![1, w] ((LinearIndependent.pair_iff' one_ne_zero).2 fun a o => h ⟨a, (Algebra.algebraMap_eq_smul_one a).trans o⟩) with i
    fin_cases i <;> simp) c (-1) (by simp [← e, Algebra.algebraMap_eq_smul_one])
  simpa using this.2
theorem exists_constantExtension_aut_of_pair [IsAlgClosed k'] (s : k' ≃+* k') (t : M ≃+* M) (h : ∀ c, ∃ c', s (algebraMap k k' c) = algebraMap k k' c' ∧ t (algebraMap k M c) = algebraMap k M c')
    (h' : ∀ c, t.symm (algebraMap k M c) ∈ Set.range (algebraMap k M)) : ∃ f : AdjoinRoot (constExtMinpoly k k' M) →+* AdjoinRoot (constExtMinpoly k k' M),
      (∀ c, f (algebraMap k' _ c) = algebraMap k' _ (s c)) ∧ ∀ z, f (toConstantExtension₂ k k' M z) = toConstantExtension₂ k k' M (t z) := by
  obtain ⟨L, _, e, -⟩ : ∃ (L : Type) (_ : Field L) (_ : L ≃+* AdjoinRoot (constExtMinpoly k k' M)), True := ⟨_, inferInstance, .refl _, trivial⟩
  let : Algebra k' L := ((e.symm.toRingHom.comp (algebraMap k' _)).comp s.toRingHom).toAlgebra
  let := ((algebraMap k' L).comp (algebraMap k k')).toAlgebra
  have : IsScalarTower k k' L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f, o⟩ := exists_algHom_extend_toConstantExtension k M k' (L := L) ⟨(e.symm.toRingHom.comp (toConstantExtension₂ k k' M)).comp t.toRingHom, fun c => let ⟨c', u, v⟩ := h c;
    congrArg e.symm ((congrArg _ v).trans (((isConstExt_ruptureEmbedding k k' M).const c').trans (congrArg _ u.symm)))⟩ fun a => by
      obtain ⟨c, w⟩ := minpoly.mem_range_of_degree_eq_one k' _ (IsAlgClosed.degree_eq_one_of_irreducible k' (minpoly.irreducible a.isIntegral))
      refine constantExtension_map_notMem_range_algebraMap (k := k) (fun ⟨d, y⟩ => ?_) ⟨s c, e.symm.injective w⟩
      obtain ⟨d, y'⟩ := h' d
      rw [y, show t.symm (t.toRingHom _) = _ from t.symm_apply_apply _, IsScalarTower.algebraMap_apply k (RatFunc k) M] at y'
      exact RatFunc.transcendental_X (K := k) ((algebraMap (RatFunc k) M).injective y' ▸ isAlgebraic_algebraMap d)
  exact ⟨e.toRingHom.comp f, fun c => (congrArg e (f.commutes c)).trans (e.apply_symm_apply _), fun z => (congrArg e (o z)).trans (e.apply_symm_apply _)⟩
theorem algebraicallyClosed_in_constantExtension {Ω Ω' : Type} [Field Ω] [Algebra M Ω] [Algebra.IsAlgebraic M Ω] [Field Ω'] (u : Ω →+* Ω') (j : AdjoinRoot (constExtMinpoly k k' M) →+* Ω')
    (h : ∀ z, u (algebraMap M Ω z) = j (toConstantExtension₂ k k' M z)) {z : Ω} (m : u z ∈ j.fieldRange) : z ∈ (⊥ : IntermediateField M Ω) := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := M) z)
  set N := IntermediateField.adjoin M {z}
  let := ((algebraMap M N).comp (algebraMap (RatFunc k) M)).toAlgebra
  have : IsScalarTower (RatFunc k) M N := .of_algebraMap_eq fun _ => rfl
  have := Module.Finite.trans (R := RatFunc k) M N
  let pb := Field.powerBasisOfFiniteOfSeparable (RatFunc k) N
  obtain ⟨w, e⟩ : u pb.gen ∈ j.fieldRange := IntermediateField.adjoin_simple_le_iff (K := (j.fieldRange.comap u).toIntermediateField fun c => ⟨_, (h c).symm⟩).2 m pb.gen.2
  have i := pb.isIntegral_gen
  have d := minpoly.natDegree_le (A := RatFunc k') w
  rw [← minpoly.eq_of_irreducible_of_monic (TowerFormsPoints.FunctionFieldLemmas.irreducible_map_constExt _ (minpoly.monic i) (minpoly.irreducible i)) (j.injective (by
    rw [aeval_def, eval₂_map, hom_eval₂, e, map_zero, ← map_zero (u.comp N.subtype), ← minpoly.aeval (RatFunc k) pb.gen, aeval_def, hom_eval₂]
    congr 1
    exact RingHom.ext fun c => ((h _).trans (congrArg j ((isConstExt_ruptureEmbedding k k' M).base c))).symm)) ((minpoly.monic i).map _), natDegree_map, pb.natDegree_minpoly, ← pb.finrank,
    (isConstExt_ruptureEmbedding k k' M).deg, ← Module.finrank_mul_finrank (RatFunc k) M N] at d
  exact IntermediateField.finrank_adjoin_simple_eq_one_iff.1 (le_antisymm (le_of_mul_le_mul_left (d.trans (mul_one _).ge) Module.finrank_pos) Module.finrank_pos)
end ProPGrothendieck.CuspidalExtension
