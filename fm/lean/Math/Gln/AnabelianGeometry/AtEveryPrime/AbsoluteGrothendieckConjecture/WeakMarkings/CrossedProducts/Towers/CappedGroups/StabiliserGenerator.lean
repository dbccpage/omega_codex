import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.StabiliserGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.TowerAction

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem mem_cyc_iff_mem_closure_zpowers₂_atEveryPrime (hV : IsOpen (V : Set X.F)) (d : ↥(T.D ⊓ V)) (d' : X.F) :
    d' ∈ Cyc (d : X.F) ↔ ∃ e : ↥(T.D ⊓ V), (e : X.F) = d' ∧
      infToTowerGaloisGroupAtEveryPrime T V e ∈ closure (Subgroup.zpowers (infToTowerGaloisGroupAtEveryPrime T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
  have : IsGalois (T.M V) T.KK := isGalois_tower_over_fixedField₂_atEveryPrime T V
  have : CompactSpace ↥(T.D ⊓ V) := compactSpace_inf_of_isOpen₂_atEveryPrime T V hV
  have : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  have hce : Topology.IsClosedEmbedding (Subtype.val : ↥(T.D ⊓ V) → X.F) :=
    (ga_closedInf_atEveryPrime T V hV).isClosedEmbedding_subtypeVal
  have hφ : Topology.IsClosedEmbedding (infToTowerGaloisGroupAtEveryPrime T V) :=
    (continuous_infToTowerGaloisGroup_atEveryPrime T V).isClosedEmbedding (infToTowerGaloisGroup_injective_atEveryPrime T V)
  have e1 : ((Subgroup.zpowers (d : X.F) : Subgroup X.F) : Set X.F) =
      Subtype.val '' (Subgroup.zpowers d : Set ↥(T.D ⊓ V)) :=
    (image_zpowers_eq_zpowers_map (T.D ⊓ V).subtype d).symm
  have e2 := image_zpowers_eq_zpowers_map (infToTowerGaloisGroupAtEveryPrime T V) d
  unfold Cyc
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, e1, hce.closure_image_eq, ← e2,
    hφ.closure_image_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, rfl, ⟨e, he, rfl⟩⟩
  · rintro ⟨e, rfl, ⟨e', he', hee⟩⟩
    exact ⟨e, (infToTowerGaloisGroup_injective_atEveryPrime T V hee) ▸ he', rfl⟩

theorem exists_topological_generator_place_stabiliser₂_atEveryPrime (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ d : ↥(T.D ⊓ V), T.Gen V O d ∧
      ∀ σ : T.KK ≃ₐ[T.M V] T.KK, σ ∈ closure (Subgroup.zpowers (infToTowerGaloisGroupAtEveryPrime T V d) : Set (T.KK ≃ₐ[T.M V] T.KK)) ↔
        ∀ z : T.KK, z ∈ O.1 ↔ σ z ∈ O.1 := by
  have := finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV
  have := isGalois_tower_over_fixedField₂_atEveryPrime T V
  obtain ⟨t, ht, hpar⟩ := exists_uniformizer_isParameter_atEveryPrime T V hV O
  obtain ⟨νg, hν1, hν2⟩ := placeStabiliserProP_holds (Qb p) (T.M V) p T.KK (algClosureRootOfUnity p) O.1 (placeBelowInFixedFieldAtEveryPrime T V O) t
    (proP_tower_galois_group_atEveryPrime T V hV) (fun a => ⟨epsK_isPrimitiveRoot p a, epsK_succ_pow p a⟩) rfl ht
  obtain ⟨d, rfl⟩ := infToTowerGaloisGroup_surjective_atEveryPrime T V hV νg
  refine ⟨d, ⟨fun d' => ?_, fun t' s k ht' hs => ?_⟩, hν1⟩
  · rw [mem_cyc_iff_mem_closure_zpowers₂_atEveryPrime T V hV]
    constructor
    · rintro ⟨e, rfl, he⟩
      refine ⟨e.2.2, e.2.1, fun z => ?_⟩
      rw [(hν1 _).mp he z, infToTowerGaloisGroup_apply_atEveryPrime]
    · rintro ⟨hdV, hdD, hm⟩
      refine ⟨⟨d', hdD, hdV⟩, rfl, (hν1 _).mpr fun z => ?_⟩
      rw [infToTowerGaloisGroup_apply_atEveryPrime]; exact hm z
  · rw [valuation_eq_of_isParameter_atEveryPrime T V ht' hpar] at hs
    have := hν2 s k hs
    rwa [infToTowerGaloisGroup_apply_atEveryPrime] at this

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem exists_finrank_galois_subextension_eq_pow_atEveryPrime (hV : IsOpen (V : Set X.F)) (E : IntermediateField (T.M V) T.KK)
    [FiniteDimensional (T.M V) E] [IsGalois (T.M V) E] : ∃ n, Module.finrank (T.M V) E = p ^ n := by
  have := isGalois_tower_over_fixedField₂_atEveryPrime T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index]
  exact proP_tower_galois_group_atEveryPrime T V hV _ (IntermediateField.fixingSubgroup_isOpen E)
    ((InfiniteGalois.normal_iff_isGalois E).mpr inferInstance)

theorem generator_mem_inf_and_stabilises_atEveryPrime {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) :
    ν ∈ T.D ⊓ V ∧ ∀ z, z ∈ O.1 ↔ T.a ν z ∈ O.1 := by
  obtain ⟨hv, hd, hm⟩ := (h.1 ν).mp (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))
  exact ⟨⟨hd, hv⟩, hm⟩

theorem stabiliser_generator_unique_atEveryPrime (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) {ν1 ν2 : X.F}
    (h1 : T.Gen V O ν1) (h2 : T.Gen V O ν2) : ν1 = ν2 := by
  have := finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV
  have := isGalois_tower_over_fixedField₂_atEveryPrime T V
  obtain ⟨t, ht, hpar⟩ := exists_uniformizer_isParameter_atEveryPrime T V hV O
  obtain ⟨m1, s1⟩ := generator_mem_inf_and_stabilises_atEveryPrime T V h1
  obtain ⟨m2, s2⟩ := generator_mem_inf_and_stabilises_atEveryPrime T V h2
  set σ1 := infToTowerGaloisGroupAtEveryPrime T V ⟨ν1, m1⟩
  set σ2 := infToTowerGaloisGroupAtEveryPrime T V ⟨ν2, m2⟩
  have hk : ∀ c : Qb p, algebraMap (Qb p) T.KK c ∈ O.1 := O.2.1
  have hst1 : stabilisesValuationRing O.1 σ1 := fun z => by rw [infToTowerGaloisGroup_apply_atEveryPrime]; exact s1 z
  have hst2 : stabilisesValuationRing O.1 σ2 := fun z => by rw [infToTowerGaloisGroup_apply_atEveryPrime]; exact s2 z
  have hfix : ∀ z, (σ1⁻¹ * σ2) z = z := by
    intro z
    let E := FiniteGaloisIntermediateField.adjoin (T.M V) {z}
    obtain ⟨s, e, -, hs0, -, hediv, hval, -, -, -, hf, -⟩ :=
      stabiliser_action_finite_level (O := O.1) (V := placeBelowInFixedFieldAtEveryPrime T V O) rfl ht E.toIntermediateField
    obtain ⟨n, hn⟩ := exists_finrank_galois_subextension_eq_pow_atEveryPrime T V hV E.toIntermediateField
    rw [hn] at hediv
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hediv
    have a1 : actsByConstant O.1 σ1 s (algClosureRootOfUnity p a) := by
      have := h1.2 _ s a hpar hval.symm
      unfold actsByConstant congruentToConstant; rwa [infToTowerGaloisGroup_apply_atEveryPrime]
    have a2 : actsByConstant O.1 σ2 s (algClosureRootOfUnity p a) := by
      have := h2.2 _ s a hpar hval.symm
      unfold actsByConstant congruentToConstant; rwa [infToTowerGaloisGroup_apply_atEveryPrime]
    have a3 := acts_comp hk (stabilisesValuationRing_inv hst1) hs0 (actsByConstant_inv hk hst1 hs0 (epsK_ne_zero p a) a1) a2
    rw [inv_mul_cancel₀ (epsK_ne_zero p a)] at a3
    exact hf _ (stabilisesValuationRing_mul (stabilisesValuationRing_inv hst1) hst2) a3 z
      (FiniteGaloisIntermediateField.subset_adjoin (T.M V) {z} rfl)
  have e : σ1 = σ2 := by
    have : σ1⁻¹ * σ2 = 1 := AlgEquiv.ext hfix
    exact (inv_mul_eq_one.mp this)
  exact congrArg Subtype.val (infToTowerGaloisGroup_injective_atEveryPrime T V e)

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem embedding_const_mem_gauss_subfield_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (c : Qb p) :
    io (algebraMap (RatFunc (Qb p)) T.KK (algebraMap (Qb p) (RatFunc (Qb p)) c)) ∈ G.FF := by
  rw [← IsScalarTower.algebraMap_apply, hio]
  exact mem_gaussField_of_mem_constants G ((G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)

theorem isAlgebraicOverSubfield_embedding_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : isAlgebraicOverSubfield G.FF (io T.x)) {z : T.KK} (hz : IsAlgebraic (RatFunc (Qb p)) z) : isAlgebraicOverSubfield G.FF (io z) := by
  let K1 : IntermediateField G.FF G.CC := IntermediateField.adjoin G.FF {io T.x}
  have hix : IsIntegral G.FF (io T.x) := isAlgebraicOverSubfield_iff_isIntegral.mp hx
  have : FiniteDimensional G.FF K1 := IntermediateField.adjoin.finiteDimensional hix
  let ψ0 : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hψ : ∀ r, ψ0 r ∈ K1.toSubfield := ratFunc_map_mem_subfield_of_const_of_X ψ0 K1.toSubfield
    (fun c => K1.algebraMap_mem ⟨_, embedding_const_mem_gauss_subfield_atEveryPrime T G io hio c⟩)
    (IntermediateField.mem_adjoin_simple_self G.FF (io T.x))
  let ψ : RatFunc (Qb p) →+* K1 := ψ0.codRestrict K1 hψ
  obtain ⟨P, hP0, hPz⟩ := hz
  have hQ0 : P.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).mpr hP0
  have hQz : aeval (io z) (P.map ψ) = 0 := by
    rw [aeval_def, eval₂_map]
    have e : (algebraMap K1 G.CC).comp ψ = io.comp (algebraMap (RatFunc (Qb p)) T.KK) := rfl
    rw [e, ← Polynomial.hom_eval₂, ← aeval_def, hPz, map_zero]
  have hi1 : IsIntegral K1 (io z) := (IsAlgebraic.isIntegral ⟨_, hQ0, hQz⟩)
  exact isAlgebraicOverSubfield_iff_isIntegral.mpr (isIntegral_trans (R := G.FF) (A := K1) _ hi1)

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem aut_embedding_mem_range_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (hσ : ∀ c : T.M V, σ (io c) = io c) (z : T.KK) : σ (io z) ∈ io.range := by
  have hn := normal_tower_over_fixedField₂_atEveryPrime T V
  set P0 := minpoly (T.M V) z
  have hP0 : P0 ≠ 0 := minpoly.ne_zero (hn.isIntegral z)
  set P1 := P0.map (algebraMap (T.M V) T.KK)
  have hsp : P1.Splits := hn.splits z
  have hP1 : P1 ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (T.M V) T.KK).injective).mpr hP0
  refine hsp.mem_range_of_isRoot hP1 ?_
  set Q := P1.map io
  have hQσ : Q.map (σ : G.CC →+* G.CC) = Q := by
    show ((P0.map (algebraMap (T.M V) T.KK)).map io).map (σ : G.CC →+* G.CC) =
      (P0.map (algebraMap (T.M V) T.KK)).map io
    rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun c => hσ c
  have hQ : Q.eval (io z) = 0 := by
    rw [eval_map, Polynomial.eval₂_at_apply, eval_map, ← aeval_def, minpoly.aeval, map_zero]
  show Q.eval ((σ : G.CC →+* G.CC) (io z)) = 0
  rw [← hQσ, eval_map, Polynomial.eval₂_at_apply, hQ, map_zero]

theorem exists_mem_inf_action_eq_ringAut_key_atEveryPrime (hV : IsOpen (V : Set X.F)) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (hσ : ∀ c : T.M V, σ (io c) = io c) : ∃ d, d ∈ T.D ⊓ V ∧ ∀ z, σ (io z) = io (T.a d z) := by
  have hr := aut_embedding_mem_range_atEveryPrime T V G io σ hσ
  choose f hf using hr
  have inj := io.injective
  let g : T.KK →ₐ[T.M V] T.KK :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf])
      commutes' := fun c => inj (by rw [hf]; exact hσ c) }
  have : Algebra.IsAlgebraic (T.M V) T.KK := (normal_tower_over_fixedField₂_atEveryPrime T V).toIsAlgebraic
  let γ := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  obtain ⟨d, ⟨hd, hγ⟩, -⟩ := existsUnique_mem_inf_act_eq_algEquiv_atEveryPrime T V hV γ
  refine ⟨d, hd, fun z => ?_⟩
  rw [← hγ z, ← hf z]
  rfl

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem exists_eventually_aut_embedding_eq_act_atEveryPrime (hV : IsOpen (V : Set X.F)) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : isAlgebraicOverSubfield G.FF (io T.x)) :
    ∃ q : G.De → X.F, G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z) := by
  classical
  have := finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := RatFunc (Qb p)) (M := T.M V)
  let S : Finset G.CC := insert (io T.x) (Finset.univ.image fun i => io (b i : T.KK))
  have hS : finsetAlgebraicOver G.FF S := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact isAlgebraicOverSubfield_embedding_atEveryPrime T G io hio hx
        ((IntermediateField.isAlgebraic_iff).mp (Algebra.IsAlgebraic.isAlgebraic (b i)))
  have hfixM : ∀ σ : G.De, (∀ s ∈ S, σ.1 s = s) → ∀ c : T.M V, σ.1 (io c) = io c := by
    intro σ hσ
    have hR : ∀ r : RatFunc (Qb p), σ.1 (io (algebraMap _ T.KK r)) = io (algebraMap _ T.KK r) := fun r =>
      ratFunc_map_mem_subfield_of_const_of_X (io.comp (algebraMap (RatFunc (Qb p)) T.KK))
        (RingHom.eqLocusField (σ.1 : G.CC →+* G.CC) (RingHom.id G.CC))
        (fun c => σ.2.2 _ (embedding_const_mem_gauss_subfield_atEveryPrime T G io hio c)) (hσ _ (Finset.mem_insert_self _ _)) r
    let P : Submodule (RatFunc (Qb p)) (T.M V) :=
      { carrier := {y | σ.1 (io y) = io y}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq, IntermediateField.coe_add, map_add] at *
          rw [ha, hb]
        zero_mem' := by simp
        smul_mem' := fun r y hy => by
          simp only [Set.mem_setOf_eq] at *
          rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, map_mul, hy, hR] }
    have hle : Submodule.span (RatFunc (Qb p)) (Set.range b) ≤ P := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hσ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    intro c
    exact hle (hb ▸ Submodule.mem_top)
  have key := fun (σ : G.De) hσ => exists_mem_inf_action_eq_ringAut_key_atEveryPrime T V hV G io σ.1 (hfixM σ hσ)
  refine ⟨fun σ => if h : (∀ s ∈ S, σ.1 s = s) then (key σ h).choose else 1, S, hS, fun σ hσ => ?_⟩
  simp only [dif_pos hσ]
  exact (key σ hσ).choose_spec
variable (p)

theorem gal_main_atEveryPrime : GaloisTheoryStatementAtEveryPrime p := by
  intro X A T V hV
  have := finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV
  refine ⟨finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV, isGalois_tower_over_fixedField₂_atEveryPrime T V, existsUnique_mem_inf_act_eq_algEquiv_atEveryPrime T V hV, fun V' hV' h => finrank_fixedField_eq_relIndex_mul₄_atEveryPrime T hV V' hV' h, exists_open_mem_fixedField₂_atEveryPrime T,
    fun O => ?_, fun O O' => same_trace_iff_exists_moves₂_atEveryPrime T V hV O O', fun n G io hio hx => exists_eventually_aut_embedding_eq_act_atEveryPrime T V hV G io hio hx⟩
  obtain ⟨t, -, ht⟩ := exists_uniformizer_isParameter_atEveryPrime T V hV O
  obtain ⟨d, hd, -⟩ := exists_topological_generator_place_stabiliser₂_atEveryPrime T V hV O
  exact ⟨⟨_, ht⟩, ⟨d, hd, fun ν hν => stabiliser_generator_unique_atEveryPrime T V hV O hν hd⟩⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n)
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem pn_towerIntegral_atEveryPrime (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨V, hV, hz⟩ := exists_open_mem_fixedField₂_atEveryPrime T z
  have := finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV
  exact (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : T.M V))).mp (IsIntegral.of_finite _ _)

theorem derivation_embedding_chain_rule₃_atEveryPrime (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    {D : Fin n → G.CC → G.CC} (hx : io T.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) (z : T.KK) (hz : io z ∈ L) (k : Fin n) :
    D k (io z) = io (Dx z) * D k (io T.x) := by
  have h : IsDerivationAlong₂ io (L.comap io) fun a => D k (io a) - io (Dx a) * D k (io T.x) := by
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · have h1 : D k (io a + io b) = _ := (hD k).2.1 _ ha _ hb
      simp only [map_add, h1]; ring
    · have h1 : D k (io a * io b) = _ := (hD k).2.2.1 _ ha _ hb
      simp only [map_mul, h1, Derivation.leibniz, smul_eq_mul, map_add]; ring
  have hR : ∀ r : RatFunc (Qb p), algebraMap (RatFunc (Qb p)) T.KK r ∈ derivationAlongKernel h := by
    refine ratFunc_map_mem_subfield_of_const_of_X _ _ (fun c => ?_) ⟨hx, ?_⟩
    · rw [← IsScalarTower.algebraMap_apply]
      have hc : io (algebraMap (Qb p) T.KK c) ∈ G.C' := by rw [hio]; exact (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
      refine ⟨gaussField_le_of_genOver₂ G hL (mem_gaussField_of_mem_constants G hc), ?_⟩
      have h1 : D k (io (algebraMap (Qb p) T.KK c)) = 0 := (hD k).2.2.2.1 _ hc
      simp only [h1, Derivation.map_algebraMap, map_zero, zero_mul, sub_self]
    · show D k (io T.x) - io (Dx T.x) * D k (io T.x) = 0
      rw [hDx, map_one, one_mul, sub_self]
  exact sub_eq_zero.mp (derivationAlong_eq_zero_of_isIntegral h hR hz (pn_towerIntegral_atEveryPrime T z))

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem exists_open_forall_mem_fixedField₂_atEveryPrime {m : ℕ} (g : Fin m → T.KK) : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ ∀ i, g i ∈ T.M V := by
  obtain ⟨N, hN, h⟩ := ga_fixOpenSubgroup_atEveryPrime T g
  exact ⟨N, hN, fun i d hd => h d hd i⟩

theorem coeff_eq_zero_of_sum_embedding_eq_zero₂_atEveryPrime (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (hx : io T.x ∉ G.C')
    (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK) (hg : LinearIndependent (Qb p) g)
    (h : ∑ i, G.io (a i) * io (g i) = 0) : a = 0 := by
  obtain ⟨V, hV, hgV⟩ := exists_open_forall_mem_fixedField₂_atEveryPrime T g
  have := finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV
  obtain ⟨j, hj, hjX⟩ := exists_ratFunc_ringHom_X_eq_of_not_mem_constants G hx
  refine coeff_eq_zero_of_linearIndependent_constExt₂ (k := Qb p) (F := T.M V) (io.comp (algebraMap (T.M V) T.KK)) j ?_ a (fun i => ⟨g i, hgV i⟩) ?_ ?_
  · refine AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂.ratFunc_ringHom_ext₂ _ _ (fun c => ?_) ?_
    · rw [RingHom.comp_apply, ext_constExt_C, hj, ← hio, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
      rfl
    · rw [RingHom.comp_apply, constExt_padicComplex_X, hjX]
      rfl
  · exact LinearIndependent.of_comp (IsScalarTower.toAlgHom (Qb p) (T.M V) T.KK).toLinearMap hg
  · simp only [hj]
    exact h

theorem exists_embedding_coordinate_eq_theta₂_atEveryPrime : ∀ G : GaussField₂ p 1, ∃ io : T.KK →+* G.CC,
    (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) ∧ io T.x = G.θ 0 := by
  intro G
  obtain ⟨j, hj, hjX⟩ := exists_ratFunc_ringHom_X_eq_of_not_mem_constants G (theta_not_mem_constants G 0)
  obtain ⟨io, hio⟩ := GaussFieldAbelConverse.Mx.exists_ringHom_extension_of_algebraic₂ (algebraMap (RatFunc (Qb p)) T.KK)
    (fun z => by
      obtain ⟨q, hq, hz⟩ := pn_towerIntegral_atEveryPrime T z
      exact ⟨q, hq.ne_zero, hz⟩) (j.comp (constExt (Qb p) ℂ_[p]))
  refine ⟨io, fun s => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK, hio, RingHom.comp_apply, ext_constExt_C, hj]
  · rw [Pre0AtEveryPrime.x, hio, RingHom.comp_apply, constExt_padicComplex_X, hjX]
variable (p)

theorem points_exist_of_nonempty_gaussField₂_atEveryPrime (hG : Nonempty (GaussField₂ p 1)) : Pnt_Cut_atEveryPrime p := by
  classical
  intro X A T
  refine ⟨fun V hV => ?_, fun n G io hio hx => ⟨coeff_eq_zero_of_sum_embedding_eq_zero₂_atEveryPrime G T io hio hx, fun L x0 F hL D hxL hD =>
    ⟨?_, fun B => ?_, fun L' x1 F' hL' D' hD' => isLogDerivations_apply_eq_of_mem G hL hL' hD hD', derivation_embedding_chain_rule₃_atEveryPrime G T io hio hL hxL hD⟩⟩⟩
  · obtain ⟨G⟩ := hG
    obtain ⟨io, hio, hx⟩ := exists_embedding_coordinate_eq_theta₂_atEveryPrime T G
    have hF : io T.x ∈ G.FF := hx ▸ theta_mem_gaussField₄ G 0
    obtain ⟨q, hq⟩ := exists_eventually_aut_embedding_eq_act_atEveryPrime T V hV G io hio (isAlgebraicOverSubfield_of_mem hF)
    obtain ⟨D, hD⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext (genOver_gaussField_self G))
    exact ⟨1, G, io, q, _, _, _, genOver_gaussField_self G, D, hio, hx ▸ theta_not_mem_constants G 0, hF, hD, hq⟩
  · by_contra h
    exact hx (GaussFieldAbelConverse.Ch.derivation_kernel_constants p G.CC (G.ext hL) D hD _ hxL fun k => by_contra fun hk => h ⟨k, hk⟩)
  · obtain ⟨L', x1, F', hL', hS⟩ := exists_genOver_forall_mem_of_isAlgebraic G (insert x0 (B.image io)) (fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact isAlgebraicOverSubfield_iff_isIntegral.mpr (GaussFieldAbelConverse.KummerKrasner.isIntegral_of_genOver hL)
      · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hs
        exact isAlgebraicOverSubfield_embedding_atEveryPrime T G io hio (isAlgebraicOverSubfield_of_genOver₃ G hL hxL) (pn_towerIntegral_atEveryPrime T z).isAlgebraic)
    have hle : L ≤ L' := by
      rw [hL.2.2.2.2, Subfield.closure_le]
      rintro a (ha | rfl)
      · exact gaussField_le_of_genOver₂ G hL' ha
      · exact hS _ (Finset.mem_insert_self _ _)
    obtain ⟨D', hD'⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext hL')
    exact ⟨L', x1, F', hL', D', hle, fun z hz => hS _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz)),
      hD', fun k s hs => isLogDerivations_apply_eq_of_mem G hL hL' hD hD' k s hs (hle hs)⟩

theorem points_exist_of_gaussField_existence₂_atEveryPrime (hE : GaussFieldDataExistenceAtEveryPrime p) : Pnt_Cut_atEveryPrime p := points_exist_of_nonempty_gaussField₂_atEveryPrime p (hE.2.1 1)

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

end
