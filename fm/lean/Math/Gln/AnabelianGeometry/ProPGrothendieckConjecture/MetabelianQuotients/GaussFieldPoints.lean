import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaussPoints

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CrossedProductTowers.GA Polynomial
open AbsoluteGrothendieck.L0 (Qb GaussField₂)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n)
section
variable {K : Type} [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K] [IsScalarTower (Qb p) (RatFunc (Qb p)) K]
  (io : K →+* G.CC) (hio : ∀ s : Qb p, io (algebraMap (Qb p) K s) = G.io (algebraMap (Qb p) ℂ_[p] s))
include hio

theorem map_constant_mem_constants (c : Qb p) : io (algebraMap (RatFunc (Qb p)) K (algebraMap (Qb p) (RatFunc (Qb p)) c)) ∈ G.C' := by
  rw [← IsScalarTower.algebraMap_apply, hio]
  exact (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩

theorem isAlgebraicOverSubfield_map_of_isAlgebraic (hx : isAlgebraicOverSubfield G.FF (io (algebraMap (RatFunc (Qb p)) K RatFunc.X))) {z : K}
    (hz : IsAlgebraic (RatFunc (Qb p)) z) : isAlgebraicOverSubfield G.FF (io z) := by
  let K1 : IntermediateField G.FF G.CC := IntermediateField.adjoin G.FF {io (algebraMap (RatFunc (Qb p)) K RatFunc.X)}
  have : FiniteDimensional G.FF K1 := IntermediateField.adjoin.finiteDimensional (isAlgebraicOverSubfield_iff_isIntegral.mp hx)
  let ψ0 : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) K)
  have hψ : ∀ r, ψ0 r ∈ K1.toSubfield := ratFunc_map_mem_subfield_of_const_of_X ψ0 K1.toSubfield
    (fun c => K1.algebraMap_mem ⟨_, mem_gaussField_of_mem_constants G (map_constant_mem_constants G io hio c)⟩)
    (IntermediateField.mem_adjoin_simple_self G.FF _)
  let ψ : RatFunc (Qb p) →+* K1 := ψ0.codRestrict K1 hψ
  obtain ⟨P, hP0, hPz⟩ := hz
  have hQ0 : P.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).mpr hP0
  have hQz : aeval (io z) (P.map ψ) = 0 := by
    rw [aeval_def, eval₂_map]
    have e : (algebraMap K1 G.CC).comp ψ = io.comp (algebraMap (RatFunc (Qb p)) K) := rfl
    rw [e, ← Polynomial.hom_eval₂, ← aeval_def, hPz, map_zero]
  have hi1 : IsIntegral K1 (io z) := (IsAlgebraic.isIntegral ⟨_, hQ0, hQz⟩)
  exact isAlgebraicOverSubfield_iff_isIntegral.mpr (isIntegral_trans (R := G.FF) (A := K1) _ hi1)

variable [FiniteDimensional (RatFunc (Qb p)) K]

theorem logDerivation_map_chain_rule {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    {D : Fin n → G.CC → G.CC} (hx : io (xM p K) ∈ L) (hD : isLogDerivations (G.ext hL) D) (z : K) (hz : io z ∈ L) (k : Fin n) :
    D k (io z) = io (dx (Qb p) K z) * D k (io (xM p K)) := by
  have h : IsDerivationAlong₂ io (L.comap io) fun a => D k (io a) - io (dx (Qb p) K a) * D k (io (xM p K)) := by
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · have h1 : D k (io a + io b) = _ := (hD k).2.1 _ ha _ hb
      simp only [map_add, h1]; ring
    · have h1 : D k (io a * io b) = _ := (hD k).2.2.1 _ ha _ hb
      simp only [map_mul, h1, Derivation.leibniz, smul_eq_mul, map_add]; ring
  have hR : ∀ r : RatFunc (Qb p), algebraMap (RatFunc (Qb p)) K r ∈ derivationAlongKernel h := by
    refine ratFunc_map_mem_subfield_of_const_of_X _ _ (fun c => ?_) ⟨hx, ?_⟩
    · have hc := map_constant_mem_constants G io hio c
      rw [← IsScalarTower.algebraMap_apply] at hc ⊢
      refine ⟨gaussField_le_of_genOver₂ G hL (mem_gaussField_of_mem_constants G hc), ?_⟩
      have h1 : D k (io (algebraMap (Qb p) K c)) = 0 := (hD k).2.2.2.1 _ hc
      simp only [h1, Derivation.map_algebraMap, map_zero, zero_mul, sub_self]
    · show D k (io (xM p K)) - io (dx (Qb p) K (algebraMap (RatFunc (Qb p)) K RatFunc.X)) * D k (io (xM p K)) = 0
      rw [FunctionFieldAdelesRiemannRoch.dx_algebraMap_ratFunc_X, map_one, one_mul, sub_self]
  exact sub_eq_zero.mp (CrossedProductTowers.GA.derivationAlong_eq_zero_of_isIntegral h hR hz (IsIntegral.of_finite _ z))

theorem eventually_fixes_map_of_algebraic (hx : isAlgebraicOverSubfield G.FF (io (xM p K))) : G.HoldsOnOpenGaussSubgroup fun σ => ∀ c, σ.1 (io c) = io c := by
  classical
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := RatFunc (Qb p)) (M := K)
  let S : Finset G.CC := insert (io (xM p K)) (Finset.univ.image fun i => io (b i))
  have hS : finsetAlgebraicOver G.FF S := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact isAlgebraicOverSubfield_map_of_isAlgebraic G io hio hx (Algebra.IsAlgebraic.isAlgebraic (b i))
  refine ⟨S, hS, fun σ hσ => ?_⟩
  have hR : ∀ r : RatFunc (Qb p), σ.1 (io (algebraMap _ K r)) = io (algebraMap _ K r) := fun r =>
    ratFunc_map_mem_subfield_of_const_of_X (io.comp (algebraMap (RatFunc (Qb p)) K))
      (RingHom.eqLocusField (σ.1 : G.CC →+* G.CC) (RingHom.id G.CC))
      (fun c => σ.2.2 _ (mem_gaussField_of_mem_constants G (map_constant_mem_constants G io hio c))) (hσ _ (Finset.mem_insert_self _ _)) r
  let P : Submodule (RatFunc (Qb p)) K :=
    { carrier := {y | σ.1 (io y) = io y}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun r y hy => by
        simp only [Set.mem_ofPred_eq] at *
        rw [Algebra.smul_def, map_mul, map_mul, hy, hR] }
  have hle : Submodule.span (RatFunc (Qb p)) (Set.range b) ≤ P := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hσ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  intro c
  exact hle (hb ▸ Submodule.mem_top)
end

theorem exists_algEquiv_intertwining_ringAut_key {M K C : Type} [Field M] [Field K] [Field C] [Algebra M K] [hn : Normal M K] (io : K →+* C) (σ : RingAut C)
    (hσ : ∀ c : M, σ (io (algebraMap M K c)) = io (algebraMap M K c)) : ∃ γ : K ≃ₐ[M] K, ∀ z, σ (io z) = io (γ z) := by
  have hr : ∀ z, σ (io z) ∈ io.range := fun z => by
    have hP1 : (minpoly M z).map (algebraMap M K) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap M K).injective).mpr (minpoly.ne_zero (hn.isIntegral z))
    refine (hn.splits z).mem_range_of_isRoot hP1 ?_
    have hQσ : (((minpoly M z).map (algebraMap M K)).map io).map (σ : C →+* C) = ((minpoly M z).map (algebraMap M K)).map io := by
      rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact RingHom.ext fun c => hσ c
    have hQ : (((minpoly M z).map (algebraMap M K)).map io).eval (io z) = 0 := by
      rw [eval_map, Polynomial.eval₂_at_apply, eval_map, ← aeval_def, minpoly.aeval, map_zero]
    show (((minpoly M z).map (algebraMap M K)).map io).eval ((σ : C →+* C) (io z)) = 0
    rw [← hQσ, eval_map, Polynomial.eval₂_at_apply, hQ, map_zero]
  choose f hf using hr
  have inj := io.injective
  let g : K →ₐ[M] K :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf])
      commutes' := fun c => inj (by rw [hf]; exact hσ c) }
  exact ⟨AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), fun z => (hf z).symm⟩

theorem padicFunctionFieldFirstProperty_holds : padicFunctionFieldFirstProperty := by
  classical
  intro p _ M _ _ _ _ _
  have hal : Algebra.IsAlgebraic (RatFunc (Qb p)) (AlgebraicClosure M) := Algebra.IsAlgebraic.trans _ M _
  have ex : algebraMap M (AlgebraicClosure M) (xM p M) = algebraMap (RatFunc (Qb p)) (AlgebraicClosure M) RatFunc.X :=
    (IsScalarTower.algebraMap_apply _ _ _ _).symm
  refine ⟨?_, fun n G io hio hx ha => ?_⟩
  · obtain ⟨G⟩ := (W83.genusBound_hypotheses p).w.ex.2.1 1
    obtain ⟨j, hj, hjX⟩ := exists_ratFunc_ringHom_X_eq_of_not_mem_constants G (theta_not_mem_constants G 0)
    obtain ⟨io, hio⟩ := GaussFieldAbelConverse.Mx.exists_ringHom_extension_of_algebraic₂ (algebraMap (RatFunc (Qb p)) (AlgebraicClosure M))
      (fun z => hal.isAlgebraic z) (j.comp (constExt (Qb p) ℂ_[p]))
    have hx : io (algebraMap M (AlgebraicClosure M) (xM p M)) = G.θ 0 := by
      rw [ex, hio, RingHom.comp_apply, constExt_padicComplex_X, hjX]
    refine ⟨1, G, io, fun s => ?_, hx ▸ theta_not_mem_constants G 0, hx ▸ isAlgebraicOverSubfield_of_mem (theta_mem_gaussField₄ G 0)⟩
    rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) (AlgebraicClosure M), hio, RingHom.comp_apply, ext_constExt_C, hj]
  have hio' : ∀ s : Qb p, (io.comp (algebraMap M (AlgebraicClosure M))) (algebraMap (Qb p) M s) = G.io (algebraMap (Qb p) ℂ_[p] s) :=
    fun s => by rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hio]
  refine ⟨?_, fun B => ?_, fun L x0 F hL D hD hxL => ⟨?_, logDerivation_map_chain_rule G _ hio' hL hxL hD,
    fun L' x1 F' hL' D' hD' => isLogDerivations_apply_eq_of_mem G hL hL' hD hD'⟩⟩
  · obtain ⟨S, hS, h⟩ := eventually_fixes_map_of_algebraic G _ hio' ha
    have key := fun (σ : G.De) hσ => exists_algEquiv_intertwining_ringAut_key (M := M) io σ.1 (h σ hσ)
    refine ⟨fun σ => if h : (∀ s ∈ S, σ.1 s = s) then (key σ h).choose else 1, S, hS, fun σ hσ => ?_⟩
    simp only [dif_pos hσ]
    exact (key σ hσ).choose_spec
  · obtain ⟨L, x1, F, hL, hS⟩ := exists_genOver_forall_mem_of_isAlgebraic G (B.image io) (fun s hs => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hs
      exact isAlgebraicOverSubfield_map_of_isAlgebraic G io hio (ex ▸ ha) (hal.isAlgebraic z))
    obtain ⟨D, hD⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext hL)
    exact ⟨L, x1, F, hL, D, hD, fun z hz => hS _ (Finset.mem_image_of_mem _ hz)⟩
  · by_contra h
    exact hx (GaussFieldAbelConverse.Ch.derivation_kernel_constants p G.CC (G.ext hL) D hD _ hxL fun k => by_contra fun hk => h ⟨k, hk⟩)
end ProPGrothendieck.MetabelianQuotients
