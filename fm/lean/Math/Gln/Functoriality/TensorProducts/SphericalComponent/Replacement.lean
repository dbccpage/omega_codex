import Gln.Functoriality.TensorProducts.SphericalComponent.SphericalProjection
open NumberField Filter Complex Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory
namespace CuspidalAverages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer (rt IntegralGLSubgroup PrincipalCongruenceSubgroupGL integralGLSubgroup_compact integralGLSubgroup_open)
open SymplecticTransfer.LB (fx pi_mul)
open LocalHarmonicAnalysis.Jac (Inv EqOn sub)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule AtI Fin' HasAdelicLeviComponent InIndI HasSubquotientSatakeParameter)
open AutomorphicRepComparison.V (vr)
open AutomorphicRepComparison.ScalarSubquotient (Stab IsIrreducibleSubquotient Line)
open InducedModule (AdelicLeviFunction AdelicLevi slc finiteVectorTensor globalInducedModule finitePlaceProjection leviBlockDiagonalHom adelicBlockDiagonal₂ dlt)
open InducedModule.IsotypicModuleQuotient (SmV localRightTranslationRep)
open InducedModule.SphericalLine₃ (rt_rt_eq_rt_mul p_j p_j' finite_place_commute_of_proj_eq_one rt_mem_of_stb_of_fst_eq_one)
open RamanujanSelberg (GK Pl)
open FontaineMazurTheory.CompactSubgroupAverage
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ}
theorem rightTranslate_finiteInclusion_mem_operators {u v : Pl K} (h : v ≠ u) (g : GLv (Fin n) v) : (rt (finitePlaceEmbeddingGL v g) : Fa K n → Fa K n) ∈ OperatorsAwayFrom n u :=
  .inr (.inr (.inr (.inr ⟨_, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst v g, p_j' h.symm g, rfl⟩)))
theorem ops_K (u : Pl K) {x : GK K n} (a : x ∈ StandardMaximalCompactAdelic K n) (b : x.2 = 1) : (rt x : Fa K n → Fa K n) ∈ OperatorsAwayFrom n u :=
  .inr (.inr (.inr (.inl ⟨x.1, (mem_KA'.1 a).1, by rw [show x = (x.1, 1) from Prod.ext rfl b]⟩)))
theorem carry {O : Set (Fa K n → Fa K n)} {V₀ V₁ V₀' V₁' : Submodule ℂ (Fa K n)} (s : Stab O V₁) (l : V₀ ≤ V₁) {D : Fa K n →ₗ[ℂ] Fa K n}
    (hD : ∀ f ∈ V₁, D f ∈ V₁' ∧ (f ∈ V₀ → D f ∈ V₀') ∧ ∀ A ∈ O, D (A f) - A (D f) ∈ V₀') {a b : Fa K n} {A} (o : A ∈ O) (hb : b ∈ V₁)
    (e : a - A b ∈ V₀) : D a - A (D b) ∈ V₀' := by
  have := V₀'.add_mem ((hD _ (l e)).2.1 e) ((hD b hb).2.2 A o)
  rwa [map_sub, sub_add_sub_cancel] at this
set_option maxHeartbeats 1000000 in
theorem asMend : SphericalReplacementOfAbstract := by
  intro hFD hM hT hB K _ _ r m h π u V₀ V₁ su irr hin
  have I0 := InducedModule.ind0 K r m h π
  have st := InducedModule.indSt K r m h π
  have iv := inv_of st u
  have fi := ind_fin (h := h) (π := π)
  have sm := InducedModule.IsotypicModuleQuotient.smV (v := u) InducedModule.placeStructure_holds fi
  have le : V₁ ≤ globalInducedModule π := fun f p => Submodule.subset_span (hin f p)
  obtain ⟨f₀, f1, f0⟩ := SetLike.exists_of_lt irr.2.2.1
  obtain ⟨c, -, hc⟩ := SymplecticTransfer.principalCongruenceSubgroupGL_basis.mem_iff.1 (sm (le f1))
  obtain ⟨tsm, tiv, tav⟩ := hT K r m h π u
  obtain ⟨tA, tB⟩ := tav su
  obtain ⟨β, hβ⟩ := hB K r m h π u
  let L := PrincipalCongruenceSubgroupGL u (Fin (∑ i, m i)) c
  let ι : ∀ i, GLv (Fin (m i)) u →* GLv (Fin (∑ i, m i)) u := fun i => leviBlockDiagonalHom.comp (MonoidHom.mulSingle (fun i => GLv (Fin (m i)) u) i)
  obtain ⟨s, hs⟩ := tA (fun i => L.comap (ι i)) fun i =>
    (SymplecticTransfer.principalCongruenceSubgroupGL_open c).preimage (InducedModule.Grp.continuous_leviMatrix₂.comp (continuous_mulSingle (A := fun i => GLv (Fin (m i)) u) i))
  obtain ⟨T, T1, T2⟩ := (integralGLSubgroup_compact (v := u) (ι := Fin (∑ i, m i))).elim_nhds_subcover (fun t => {g | t⁻¹ * g ∈ L}) fun t _ =>
    ((SymplecticTransfer.principalCongruenceSubgroupGL_open c).preimage (continuous_const.mul continuous_id)).mem_nhds (by
      show t⁻¹ * t ∈ L
      rw [inv_mul_cancel]; exact one_mem _)
  have hg : ∀ i, (InducedModule.locR π h u i).Good := fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (LocalHarmonicAnalysis.locAll.1 K (m i) (π i) u).1.1
  have fdL := InducedModule.IsotypicModuleQuotient.finiteDimensional_fixed_smoothInduction (β := InducedModule.blks h) hg L (SymplecticTransfer.principalCongruenceSubgroupGL_open c)
  obtain ⟨V₀', V₁', le', irr', ⟨y₀, y1, y0, yK⟩, hD⟩ := hM _ _ (localRightTranslationRep u) (OperatorsAwayFrom _ u) (globalInducedModule π) V₀ V₁ (IntegralGLSubgroup u _) L integralGLSubgroup_compact (SymplecticTransfer.principalCongruenceSubgroupGL_compact c)
    (T × ∀ i, s i) (fun j => β ∘ₗ localRightTranslationRep u (leviBlockDiagonalHom (fun i => (j.2 i).1) * j.1.1)) sm iv (fun φ p A a => ops_mem st a p)
    (line_operatorsAwayFrom u fun φ p => (fi φ p).sm) (fun A a g φ _ => operatorsAwayFrom_comm a g φ) le ((irreducible_iff_operatorsAwayFrom u).1 irr) ⟨f₀, f1, f0, fun l hl => hc hl⟩
    (hFD _ _ _ (localRightTranslationRep u) _ L L (SymplecticTransfer.principalCongruenceSubgroupGL_compact c) (SymplecticTransfer.principalCongruenceSubgroupGL_compact c) (globalInducedModule π) (InducedModule.IsotypicModuleQuotient.smooth_of InducedModule.IsotypicModuleQuotient.invariant_smoothInduction InducedModule.IsotypicModuleQuotient.smoothInduction_le_smoothVectors) fdL fdL
      ((InducedModule.finSp K r m h π u).trans (Submodule.span_mono (by
        rintro _ ⟨α, a, F, hF, rfl⟩
        exact ⟨α ∘ₗ Submodule.subtype _, fun g y => (a y.1 y.2).2 g, ⟨F, hF⟩, rfl⟩))))
    (fun j φ p => ⟨(hβ _ (iv _ φ p)).1, (hβ _ (iv _ φ p)).2.1, fun A a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (hβ _ (iv _ φ p)).2.2.1 A a]
      exact congrArg β (operatorsAwayFrom_comm a _ φ).symm⟩)
    (fun φ p f z => eq_zero_of_slc_rt_eq_zero (h := h) (u := u) p fun k hk k1 κ hκ => by
      obtain ⟨t, ht, e⟩ := Set.mem_iUnion₂.1 (T2 hκ)
      have e1 : rt (finitePlaceEmbeddingGL u κ) φ = localRightTranslationRep u t φ := by
        show localRightTranslationRep u κ φ = _
        rw [← mul_inv_cancel_left t κ, pi_mul, f _ e]
      have p' := iv t φ p
      rw [e1]
      refine hs _ (slc_rt_mem_tenS (h := h) p' hk) (fun i l hl => ?_) fun y hy => ?_
      · rw [← slc_rt_jF_of_levi_of_integral (h := h) p' hk k1 (InducedModule.Grp.levi_leviMatrix₂ (Pi.mulSingle i l)) (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ c hl)]
        show slc (rt k (localRightTranslationRep u (ι i l) (localRightTranslationRep u t φ))) = _
        have := SymplecticTransfer.principalCongruenceSubgroupGL_conj (inv_mem (T1 t ht)) hl
        rw [← pi_mul, show ι i l * t = t * (t⁻¹ * ι i l * t⁻¹⁻¹) by group, pi_mul, f _ this]
      · have := (hβ _ (iv (leviBlockDiagonalHom y * t) φ p)).2.2.2 k hk k1
        rw [show β (localRightTranslationRep u (leviBlockDiagonalHom y * t) φ) = 0 from z (⟨t, ht⟩, fun i => ⟨y i, hy i⟩), pi_mul] at this
        have e2 := slc_rt_jF_of_levi (h := h) p' hk k1 (InducedModule.Grp.levi_leviMatrix₂ y)
        rw [show localRightTranslationRep u (leviBlockDiagonalHom y) (localRightTranslationRep u t φ) = rt (finitePlaceEmbeddingGL u (leviBlockDiagonalHom y)) (localRightTranslationRep u t φ) from rfl, e2, map_smul,
          show rt k (0 : Fa K (∑ i, m i)) = 0 from rfl, map_zero] at this
        exact (smul_eq_zero.1 this.symm).resolve_left ((InducedModule.grp K r m).2.2.1 _ 1).2.2)
    (fun g φ p f => by
      have p' := iv g φ p
      obtain ⟨l, t, e⟩ := exists_compactAverage_eq_finite_average (τ := localRightTranslationRep u) (C := IntegralGLSubgroup u _) integralGLSubgroup_compact (sm p')
      choose y hy using fun a => kap_P (m := m) u ((t a).1 * g)
      choose c hc using tB
      have pψ : av (localRightTranslationRep u) (C := IntegralGLSubgroup u _) integralGLSubgroup_compact (localRightTranslationRep u g φ) ∈ globalInducedModule π := compactAverage_mem _ (sm p') fun c _ => iv c _ p'
      have fM : ∀ ψ ∈ globalInducedModule π, (∀ k ∈ IntegralGLSubgroup u _, localRightTranslationRep u k ψ = ψ) → ∀ k ∈ StandardMaximalCompactAdelic K _, finitePlaceProjection u k = 1 → ∀ x ∈ IntegralLeviSubgroup₂ m u,
          leviRightTranslation m u x (slc (rt k ψ)) = slc (rt k ψ) := fun ψ q fψ k hk k1 x hx => by
        have c1 := InducedModule.Grp.levM_integralGLSubgroup (mem_integralLeviSubgroup.1 hx)
        rw [← slc_rt_jF_of_levi_of_integral (h := h) q hk k1 (InducedModule.Grp.levi_leviMatrix₂ x) c1]
        exact congrArg (fun z => slc (rt k z)) (fψ _ c1)
      refine ⟨((l + 1 : ℕ) : ℂ)⁻¹ * ∑ a, dlt (jM m u (y a)) * c (y a), sub_eq_zero.1 (eq_zero_of_slc_rt_eq_zero (h := h) (u := u)
        (sub_mem pψ (Submodule.smul_mem _ _ p)) fun k hk k1 κ hκ => ?_)⟩
      show (slc ∘ₗ SymplecticTransfer.rtL k) (localRightTranslationRep u κ (_ - _)) = 0
      rw [map_sub, map_smul, apply_av_of_mem _ _ hκ, f κ hκ, map_sub, map_smul, sub_eq_zero]
      have a1 := compactAverage_eq_self_of_fixed (isCompact_KM₂ m u) (tsm (slc_rt_mem_tenS (h := h) pψ hk)) (fM _ pψ (fun k hk => apply_av_of_mem _ _ hk) k hk k1)
      refine a1.symm.trans ?_
      show av (leviRightTranslation m u) (isCompact_KM₂ m u) ((slc ∘ₗ SymplecticTransfer.rtL k) (av (localRightTranslationRep u) (C := IntegralGLSubgroup u _) integralGLSubgroup_compact (localRightTranslationRep u g φ))) = _
      rw [e, map_smul, map_smul, map_sum, map_sum, mul_smul, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have e3 : localRightTranslationRep u (t a).1 (localRightTranslationRep u g φ) = rt (finitePlaceEmbeddingGL u ((t a).1 * g * (kap m u ((t a).1 * g))⁻¹)) φ := by
        show _ = localRightTranslationRep u _ φ
        rw [pi_mul, f _ (inv_mem (kap_K u _)), pi_mul]
      rw [e3]
      show av (leviRightTranslation m u) (isCompact_KM₂ m u) (slc (rt k _)) = _ • slc (rt k φ)
      rw [slc_rt_jF_of_levi (h := h) p hk k1 (hy a), map_smul, hc _ _ (slc_rt_mem_tenS (h := h) p hk) (fM φ p f k hk k1), smul_smul])
  have s1 : Stab (OperatorsAwayFrom _ u) V₁ := fun φ p A a => ops_mem irr.2.1 a p
  have l01 := irr.2.2.1.le
  refine ⟨V₀', V₁', (irreducible_iff_operatorsAwayFrom u).2 irr', fun f p => (I0.1 f).1 (le' p), ?_, fun v hv σ g ⟨T, ⟨y, ty⟩, hT⟩ => ?_, ?_⟩
  · obtain ⟨hc, he⟩ := IsobaricSumTheory.inducedHeckeEigenvalues_all K r m π h u su
    refine ⟨hc, y₀, y1, y0, fun k hk => yK k ((RamanujanSelberg.hkL K _ u).1 ▸ hk), fun ϖ hϖ i hi => ?_⟩
    rw [he y₀ ((I0.1 _).1 (le' y1)) yK ϖ hϖ i hi, sub_self]
    exact zero_mem _
  · obtain ⟨D, d0, d⟩ := hD _ (hT y).1 ty
    exact ⟨D ∘ₗ T, ⟨y, d0⟩, fun y => ⟨(d _ (hT y).1).1, fun g => carry s1 l01 d (rightTranslate_finiteInclusion_mem_operators hv g) (hT y).1 ((hT y).2 g)⟩⟩
  · refine ⟨fun w P _ ⟨T, ⟨f, hf, tf⟩, hT⟩ => ?_, fun w P _ ⟨T, ⟨f, hf, tf⟩, hT⟩ => ?_⟩
    · obtain ⟨D, d0, d⟩ := hD _ (hT f hf).1 tf
      exact ⟨D ∘ₗ T, ⟨f, hf, d0⟩, fun f hf => ⟨(d _ (hT f hf).1).1,
        fun k hk => carry s1 l01 d (ops_K u ((((InducedModule.placeStructure_holds K).1.1 w).kJ _ k hk)) rfl) (hT f hf).1 ((hT f hf).2.1 k hk),
        fun X => carry s1 l01 d (.inl ⟨w, X, rfl⟩) (hT f hf).1 ((hT f hf).2.2 X)⟩⟩
    · obtain ⟨D, d0, d⟩ := hD _ (hT f hf).1 tf
      exact ⟨D ∘ₗ T, ⟨f, hf, d0⟩, fun f hf => ⟨(d _ (hT f hf).1).1,
        fun k hk => carry s1 l01 d (ops_K u ((((InducedModule.placeStructure_holds K).1.2 w).kJ _ k hk)) rfl) (hT f hf).1 ((hT f hf).2.1 k hk),
        fun X => carry s1 l01 d (.inr (.inl ⟨w, X, rfl⟩)) (hT f hf).1 ((hT f hf).2.2 X)⟩⟩
end CuspidalAverages
theorem asMend : SphericalReplacementOfAbstract := CuspidalAverages.asMend
theorem sphericalComponentReplacement_of_productAveraging (a : IdempotentOperatorsFiniteSpan) (b : ProductAveraging) (c : AbstractComponentReplacement) : SphericalComponentReplacement :=
  have t := tensorAveragingOfProductCuspidal_holds b (cuspidalAveragingOfFiniteDim_holds a)
  asMend a c t (betaOfTensorAveraging_holds t)
end FontaineMazurTheory
