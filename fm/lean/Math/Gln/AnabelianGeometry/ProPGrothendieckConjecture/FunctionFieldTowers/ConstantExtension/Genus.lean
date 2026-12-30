import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LinearDisjointness

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Polynomial
variable (k k' : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']

omit [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k'] in
theorem aeval_injective_constant_extension (ι : k →+* k') (K U : Type) [Field K] [Algebra k K] [Field U] [Algebra k' U]
    (J : K →+* U) (hJ : Cx ι J) (x : K) (hx : Function.Injective (aeval (R := k) x)) :
    Function.Injective (aeval (R := k') (J x)) := by
  have h0 : LinearIndependent k (fun i : ℕ => x ^ i) := by
    have := (Polynomial.basisMonomials k).linearIndependent.map' (aeval (R := k) x).toLinearMap
      (LinearMap.ker_eq_bot.mpr hx)
    have e : (aeval (R := k) x).toLinearMap ∘ (Polynomial.basisMonomials k) = fun i : ℕ => x ^ i := by
      funext i
      simp [aeval_monomial]
    rwa [e] at this
  rw [injective_iff_map_eq_zero]
  intro q hq
  have h1 := hJ.ld (q.natDegree + 1) (fun i => x ^ (i : ℕ)) (h0.comp _ Fin.val_injective)
  rw [aeval_eq_sum_range, Finset.sum_range] at hq
  have h2 := Fintype.linearIndependent_iff.1 h1 (fun i => q.coeff i) (by simpa only [map_pow] using hq)
  exact leadingCoeff_eq_zero.1 (h2 (Fin.last _))

omit [IsAlgClosed k'] in
theorem finrank_ratFunc_constant_extension_eq [Algebra k k'] (K U : Type) [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [FiniteDimensional (RatFunc k) K] [Field U] [Algebra k' U] [Algebra (RatFunc k') U] [IsScalarTower k' (RatFunc k') U]
    (J : K →+* U) (hg : adjoin k' (Set.range J) = ⊤)
    (hcomp : (algebraMap (RatFunc k') U).comp (constExt k k') = J.comp (algebraMap (RatFunc k) K)) :
    FiniteDimensional (RatFunc k') U ∧ Module.finrank (RatFunc k') U = Module.finrank (RatFunc k) K := by
  let pb := Field.powerBasisOfFiniteOfSeparable (RatFunc k) K
  have hα : IsIntegral (RatFunc k) pb.gen := IsIntegral.of_finite _ _
  have hev : ∀ f : (RatFunc k)[X], aeval (J pb.gen) (f.map (constExt k k')) = J (aeval pb.gen f) := fun f => by
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def]
  have hroot : aeval (J pb.gen) ((minpoly (RatFunc k) pb.gen).map (constExt k k')) = 0 := by
    rw [hev, minpoly.aeval, map_zero]
  have hβ : IsIntegral (RatFunc k') (J pb.gen) := ⟨_, (minpoly.monic hα).map _, hroot⟩
  have hdvd := minpoly.dvd (RatFunc k') (J pb.gen) hroot
  let _ : Algebra (RatFunc k) (RatFunc k') := (constExt k k').toAlgebra
  have hcoef : ∀ i, (minpoly (RatFunc k') (J pb.gen)).coeff i ∈ Set.range (constExt k k') := by
    intro i
    obtain ⟨P, hP, hPc⟩ := isIntegral_coeff_of_dvd (minpoly (RatFunc k) pb.gen)
      (minpoly (RatFunc k') (J pb.gen)) (minpoly.monic hα) (minpoly.monic hβ) hdvd i
    exact disj_ratfunc _ ⟨P, hP, hPc⟩
  obtain ⟨g, hmap, hdeg, hmon⟩ :=
    lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts _).mpr hcoef) (minpoly.monic hβ)
  have hgα : aeval pb.gen g = 0 := J.injective (by rw [← hev, hmap, minpoly.aeval, map_zero])
  have hle : pb.dim ≤ (minpoly (RatFunc k') (J pb.gen)).natDegree := by
    have h1 := natDegree_le_of_dvd (minpoly.dvd _ _ hgα) hmon.ne_zero
    rwa [natDegree_eq_of_degree_eq hdeg, pb.natDegree_minpoly] at h1
  have hge : (minpoly (RatFunc k') (J pb.gen)).natDegree ≤ pb.dim := by
    have h1 := natDegree_le_of_dvd hdvd ((minpoly.monic hα).map _).ne_zero
    rwa [natDegree_map, pb.natDegree_minpoly] at h1
  have htop : adjoin (RatFunc k') {J pb.gen} = ⊤ := by
    have : adjoin k' (Set.range J) ≤ (adjoin (RatFunc k') {J pb.gen}).restrictScalars k' := by
      rw [adjoin_le_iff]
      rintro _ ⟨z, rfl⟩
      obtain ⟨f, rfl⟩ := pb.exists_eq_aeval' z
      rw [← hev]
      exact IntermediateField.algebra_adjoin_le_adjoin (RatFunc k') {J pb.gen}
        (Polynomial.aeval_mem_adjoin_singleton (RatFunc k') (J pb.gen))
    rw [hg] at this
    exact eq_top_iff.2 fun z _ => this mem_top
  have hfd := adjoin.finiteDimensional hβ
  have hfr := adjoin.finrank hβ
  rw [htop] at hfd hfr
  refine ⟨(topEquiv (F := RatFunc k') (E := U)).toLinearEquiv.finiteDimensional, ?_⟩
  rw [← finrank_top', hfr, pb.finrank]
  exact le_antisymm hge hle

theorem constantExtension_genus : ConstantExtensionGenus k k' := by
  intro ι K U _ _ _ _ J hJ n ⟨i1, i2, i3, hn⟩
  let _ : Algebra k k' := ι.toAlgebra
  let x : K := algebraMap (RatFunc k) K RatFunc.X
  have hx : ∀ q : k[X], aeval x q = algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) q) := fun q => by
    rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have hxi : Function.Injective (aeval (R := k) x) := fun q r h => by
    rw [hx, hx] at h
    exact RatFunc.algebraMap_injective k ((algebraMap (RatFunc k) K).injective h)
  have hyi := aeval_injective_constant_extension k k' ι K U J hJ x hxi
  let φ : RatFunc k' →ₐ[k'] U := RatFunc.liftAlgHom (aeval (J x))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hyi)
  let j1 : Algebra (RatFunc k') U := φ.toRingHom.toAlgebra
  have j3 : IsScalarTower k' (RatFunc k') U := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hc : J.comp (algebraMap k K) = (algebraMap k' U).comp (algebraMap k k') := RingHom.ext hJ.cst
  have hq : ∀ q : k[X], aeval (J x) (q.map (algebraMap k k')) = J (aeval x q) := fun q => by
    rw [aeval_def, eval₂_map, ← hc, ← hom_eval₂, ← aeval_def]
  have hb : ∀ g : RatFunc k, J (algebraMap (RatFunc k) K g) = algebraMap (RatFunc k') U (constExt k k' g) := fun g => by
    induction g using RatFunc.induction_on with
    | f A B _ =>
      rw [disj_constExt_div, map_div₀, map_div₀, ← hx, ← hx, ← hq, ← hq]
      exact (RatFunc.liftAlgHom_apply_div _ _ _ _).symm
  obtain ⟨j2, hd⟩ := finrank_ratFunc_constant_extension_eq k k' K U J hJ.gen (RingHom.ext fun g => (hb g).symm)
  exact ⟨j1, j2, j3, ((FunctionFieldAdelesRiemannRoch.functionField_extensionStatement_holds k K k' U J ⟨hb, hJ.cst, hd⟩).1).trans hn⟩
end ProPGrothendieck
