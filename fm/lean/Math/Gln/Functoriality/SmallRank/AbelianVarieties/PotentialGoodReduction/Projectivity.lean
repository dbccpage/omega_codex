import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.ProperIdentityComponent
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfAdicComplete
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.FiniteDomainIsLocal
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.AbelianQuotient
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
noncomputable section
namespace Crystallinity
namespace PotentialGoodReduction
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.GoodReductionCriterion₂

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem inj0 {O : Type} [CommRing O] [IsDomain O] [CharZero O] (s : 𝓞 k →+* O) : Function.Injective s := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h0
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
  have h1 : ((Ideal.absNorm (Ideal.span {a}) : ℕ) : O) = 0 := by
    have := congrArg s hb
    rwa [map_mul, ha, mul_zero, map_natCast, eq_comm] at this
  refine (Ideal.absNorm_eq_zero_iff.not.2 ?_) (Nat.cast_eq_zero.1 h1)
  simpa using h0

theorem over_comp_localHom {w : FinitePlace₂ k} (l : Loc D w) {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
    (φ : R →+* R') [IsLocalHom φ] {s : 𝓞 k →+* R} (h : l.LiesOverPlace₃ s) : l.LiesOverPlace₃ (φ.comp s) := fun x hx => by
  have := h x hx
  rw [mem_maximalIdeal, mem_nonunits_iff] at this ⊢
  exact fun hu => this (isUnit_of_map_unit φ _ hu)

theorem unit_ell {w : FinitePlace₂ k} (l : Loc D w) {O : Type} [CommRing O] [IsLocalRing O] {s : 𝓞 k →+* O} (h : l.LiesOverPlace₃ s)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : ℓ ≠ l.p) : IsUnit (ℓ : O) := by
  by_contra hu
  have hm : (ℓ : O) ∈ maximalIdeal O := (mem_maximalIdeal _).2 hu
  have hp : (l.p : O) ∈ maximalIdeal O := by simpa using h _ l.p_mem
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hℓ l.prime).2 hne)
  have h1 : (a : O) * ℓ + b * l.p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → O) hab
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ add_mem (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hp)))

theorem goodRedE' (hT : TateModuleUnipotence) (hI : InertLift) (hKol : Kol) (hNT : NeronEtaleOnSmoothModelOfKottwitzCondition) (hSP : SPp) (hOB : ModuliObjectBaseChange) (bc : AbelianSchemeBaseChangeExists)
    (bh : HomBaseChange) : GoodRedE := by
  intro k _ _ D w l c O _ _ _ _ _ _ K Ω _ _ _ _ _ _ s₀ X ι hdv het hov hkt
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  haveI := HenselianLocalRing.of_isAdicComplete_maximalIdeal O
  haveI := X.bundle.proper
  obtain ⟨ℓ, hℓ1, hℓ⟩ := Nat.exists_infinite_primes (l.p + 1)
  have hne : ℓ ≠ l.p := by omega
  haveI := Fact.mk hℓ
  have hl : IsUnit (ℓ : O) := unit_ell l hov hℓ hne
  haveI : Finite {x : X.Pt (spm (algebraMap K Ω)) // ℓ ^ 2 • x = 0} := Nat.finite_of_card_ne_zero (by
    rw [LevelStructurePoints.card_tors X _ _ (pow_ne_zero _ hℓ.ne_zero)]; exact pow_ne_zero _ (pow_ne_zero _ hℓ.ne_zero))
  choose L z hL hz _ _ using fun x : {x : X.Pt (spm (algebraMap K Ω)) // ℓ ^ 2 • x = 0} =>
    ptField X.f x.1.1 x.1.2
  let K' : IntermediateField K Ω := ⨆ x, L x
  haveI : FiniteDimensional K K' := IntermediateField.finiteDimensional_iSup_of_finite
  letI : Algebra O K' := ((algebraMap K K').comp (algebraMap O K)).toAlgebra
  haveI : IsScalarTower O K K' := .of_algebraMap_eq fun _ => rfl
  let S := integralClosure O K'
  haveI : IsFractionRing S K' := integralClosure.isFractionRing_of_finite_extension K K'
  haveI : Module.Finite O S := IsIntegralClosure.finite O K K' _
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain O K K'
  haveI : IsLocalRing S := HenselianLocalRing.isLocalRing_of_isDomain_of_moduleFinite (R := O)
  haveI : FaithfulSMul O K' := (faithfulSMul_iff_algebraMap_injective O K').2
    ((algebraMap K K').injective.comp (IsFractionRing.injective O K))
  haveI : IsLocalHom (algebraMap O S) := inferInstance
  haveI : IsDiscreteValuationRing S := by
    have hnf : ¬IsField S := fun h => IsDiscreteValuationRing.not_isField O
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective O S) h)
    exact ((IsDiscreteValuationRing.TFAE S hnf).out 3 1).1 (inferInstance : IsDedekindDomain S)
  haveI : HenselianLocalRing S := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := O)
  haveI : Finite (ResidueField S) := Module.finite_of_finite (ResidueField O)
  haveI : IsAlgClosure K' Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨X', gX, hb⟩ := bc K K' (algebraMap K K') _ X
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bh hb
  have ht : spm (algebraMap K' Ω) ≫ spm (algebraMap K K') = spm (algebraMap K Ω) := by
    rw [← GoodReductionCriterion₂.specMap_comp₁₂, ← IsScalarTower.algebraMap_eq]
  let θ : X'.P Ω ≃+ X.P Ω := AddEquiv.ofBijective _ ⟨Obj.pushforwardPoint_injective hb _ _ ht, Obj.exists_pu_eq hb _ _ _⟩
  have hθ : ∀ x, (θ x).1 = x.1 ≫ gX := fun _ => rfl
  have hdis : IsUnit (((algebraMap O K).comp s₀) D.dis) := by
    refine IsUnit.mk0 _ fun h => l.dis_notMem ?_
    have h0 : D.dis = 0 := ((IsFractionRing.injective O K).comp (inj0 s₀)) (by simpa using h)
    rw [h0]; exact Ideal.zero_mem _
  have hkt' := ((hOB k D K K' (algebraMap K K')).2.2 X X' gX ι (e.comp ι) hb fun b => he (ι b)).1 _ hdis hkt
  obtain ⟨Y, gY, hY⟩ := exists_goodReduction_of_torsion_fixed hT hI hKol hNT hSP l hdv het (R := S) ((algebraMap O S).comp s₀)
    (over_comp_localHom l (algebraMap O S) hov) X' (e.comp ι) hkt' ℓ (by simpa using hl.map (algebraMap O S))
    (fun σ x hx => by
      let x₀ : {x : X.Pt (spm (algebraMap K Ω)) // ℓ ^ 2 • x = 0} := ⟨θ x, by rw [← map_nsmul, hx, map_zero]⟩
      refine hb.pb.hom_ext ?_ ?_
      · rw [Category.assoc, ← hθ, show (θ x).1 = _ from (hz x₀).symm, ← Category.assoc, ← GoodReductionCriterion₂.specMap_comp₁₂]
        congr 2
        ext a
        exact σ.commutes ⟨a.1, le_iSup L x₀ a.2⟩
      · rw [Category.assoc, x.2, ← GoodReductionCriterion₂.specMap_comp₁₂]
        congr 1
        ext a
        exact σ.commutes a)
  exact ⟨K', inferInstance, S.toSubring, inferInstanceAs (IsDiscreteValuationRing S),
    inferInstanceAs (IsFractionRing S K'), algebraMap O S, inferInstanceAs (IsLocalHom (algebraMap O S)),
    Y, X', gX, gY, rfl, hb, hY⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem key_exists_point_over_extension (hGR : GoodRedE) (hEO : ExtObj) (hOB : ModuliObjectBaseChange) (hLv : LevelStructureCalculus) (hDI : DescInj)
    {w : FinitePlace₂ k} (l : Loc D w) {c : D.Z} (hdv : IsDivisionOrderCompletion D l.p c) (het : l.EtC c)
    {i : Lev D} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Finite (ResidueField O)] {s₀ : 𝓞 k →+* O} (hov : l.LiesOverPlace₃ s₀) (S : Sh i s₀) (hok : i.Ok s₀)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [CharZero O']
    [Finite (ResidueField O')] [IsAdicComplete (maximalIdeal O') O'] (φ : O →+* O') [IsLocalHom φ]
    (x : Sp (FractionRing O') ⟶ S.X) (hx : x ≫ S.f = spm ((algebraMap O' _).comp φ)) :
    ∃ (O'' : Type) (_ : CommRing O'') (_ : IsDomain O'') (_ : IsLocalRing O'') (ψ : O' →+* O'')
      (_ : IsLocalHom ψ) (χ : FractionRing O' →+* FractionRing O'') (y : Sp O'' ⟶ S.M),
      χ.comp (algebraMap O' _) = (algebraMap O'' _).comp ψ ∧ y ≫ S.π = spm (ψ.comp φ) ∧
      spm (algebraMap O'' (FractionRing O'')) ≫ y = spm χ ≫ x ≫ S.c := by
  set K' := FractionRing O'
  set sK := (algebraMap O' K').comp φ
  have hinjK : Function.Injective sK := (IsFractionRing.injective O' K').comp (ShimuraModelExistence.inj_charZero φ)
  obtain ⟨u, hu⟩ := S.pt_surj sK (x ≫ S.c) (by rw [Category.assoc]; exact hx)
  have KK := ShimuraModelExistence.kott_and_kEq_of_point hDI hOB hLv S sK hinjK (ShimuraModelExistence.level_ok_comp sK hok) u x hu.symm
  set Ω := AlgebraicClosure K'
  obtain ⟨K'', hfin, O'', hdvr, hfr, φ₂, hloc, Y, X', gX, gY, hcomp, hbcX, hbcY⟩ :=
    hGR k D w l c O' K' Ω (φ.comp s₀) u.X u.ι hdv het (over_comp_localHom l φ hov) KK.1
  obtain ⟨u'', g'', hbc''⟩ := (hOB k D K' K'' (algebraMap K' K'')).1 i u
  obtain ⟨gY', hbcY'⟩ := ShimuraModelExistence.exists_isBaseChange_transfer (algebraMap K' K'') O''.subtype u.X u''.X X' Y g'' gX gY hbc''.1 hbcX hbcY
  have : CharZero K'' := RingHom.charZero (algebraMap K'' Ω)
  have : CharZero O'' := RingHom.charZero O''.subtype
  have KK'' := ShimuraModelExistence.kott_and_kEq_of_point hDI hOB hLv S ((algebraMap K' K'').comp sK) ((algebraMap K' K'').injective.comp hinjK)
    (ShimuraModelExistence.level_ok_comp _ hok) u'' (spm (algebraMap K' K'') ≫ x)
    (by rw [S.pt_bc sK _ u u'' g'' hbc'', hu, Category.assoc])
  obtain ⟨O₃, K₃, _, _, _, _, _, _, φ₃, _, χ₃, v, u₃, g₁, g₂, hχ, hbc1, hbc2⟩ :=
    hEO k D i O'' K'' u'' Y gY' (by simpa using hok.1.map (φ₂.comp φ)) (by simpa using hok.2.1.map (φ₂.comp φ))
      hbcY' KK''.2
  have eq0 : χ₃.comp ((algebraMap K' K'').comp (algebraMap O' K')) = (algebraMap O₃ K₃).comp (φ₃.comp φ₂) := by
    ext a
    have h1 : algebraMap K' K'' (algebraMap O' K' a) = algebraMap O'' K'' (φ₂ a) :=
      (RingHom.congr_fun hcomp a).symm
    simp only [RingHom.comp_apply]
    rw [h1]; exact RingHom.congr_fun hχ (φ₂ a)
  let e := (IsLocalization.algEquiv (nonZeroDivisors O₃) K₃ (FractionRing O₃)).toRingEquiv.toRingHom
  have he : e.comp (algebraMap O₃ K₃) = algebraMap O₃ (FractionRing O₃) := by
    ext a; exact (IsLocalization.algEquiv (nonZeroDivisors O₃) K₃ (FractionRing O₃)).commutes a
  refine ⟨O₃, inferInstance, inferInstance, inferInstance, φ₃.comp φ₂, inferInstance,
    e.comp (χ₃.comp (algebraMap K' K'')), S.pt ((φ₃.comp φ₂).comp φ) v, ?_, S.pt_over _ _, ?_⟩
  · rw [← he]; ext a; exact congrArg e (RingHom.congr_fun eq0 a)
  · have eq1 : (algebraMap O₃ K₃).comp ((φ₃.comp φ₂).comp φ) = χ₃.comp ((algebraMap K' K'').comp sK) :=
      RingHom.ext fun a => (RingHom.congr_fun eq0 (φ a)).symm
    rw [← he, ShimuraModelExistence.specMap_comp₁₃ (algebraMap O₃ K₃) e, Category.assoc,
      ← S.pt_bc ((φ₃.comp φ₂).comp φ) (algebraMap O₃ K₃) v u₃ g₂ hbc2, eq1,
      S.pt_bc ((algebraMap K' K'').comp sK) χ₃ u'' u₃ g₁ hbc1, S.pt_bc sK (algebraMap K' K'') u u'' g'' hbc'', hu,
      ShimuraModelExistence.specMap_comp₁₃ (χ₃.comp (algebraMap K' K'')) e, ShimuraModelExistence.specMap_comp₁₃ (algebraMap K' K'') χ₃]
    simp only [Category.assoc]
end PotentialGoodReduction

theorem goodRedE (h1 : Kol) (h2 : NeronEtaleOnSmoothModelOfKottwitzCondition) (h3 : SPp) : GoodRedE :=
  PotentialGoodReduction.goodRedE' (fun g _ ha hf _ hm _ hn =>
      TateModule.sub_one_pow_rep_eq_zero_of_pow_sub_one_pow_eq_zero_of_forall_torsionBy_smul_eq g ha hf hm hn)
    (fun _ _ _ _ _ _ M _ A τ h => ValuationSubring.exists_mem_inertiaSubgroupIn_restrictNormal_eq M A τ h)
    h1 h2 h3 UnitaryShimuraModels.Done.moduliObjectBaseChange_holds UnitaryShimuraModels.bcEx_holds UnitaryShimuraModels.bcHom_holds

theorem shProjE (h : GoodRedE) : ShProjE := by
  intro k _ _ D w l c i O _ _ _ _ _ s₀ S _ hok hdv het hov
  haveI := S.cl
  refine UnitaryShimuraModels.val_holds₂ O S.X S.f (UnitaryShimuraModels.ShimuraModelExistence.qproj_closedImmersion_comp S.c S.π S.qp) S.flat fun O' _ _ _ _ _ _ φ _ x hx => ?_
  obtain ⟨O'', _, _, _, ψ, _, χ, y, h1, h2, h3⟩ := PotentialGoodReduction.key_exists_point_over_extension h UnitaryShimuraModels.objectExtension_holds UnitaryShimuraModels.Done.moduliObjectBaseChange_holds UnitaryShimuraModels.Done.levelStructureCalculus_holds₂
    UnitaryShimuraModels.injectiveDescent_holds l hdv het hov S hok O' φ x hx
  obtain ⟨y', hy'⟩ := UnitaryShimuraModels.ShimuraModelExistence.factor_closed S.c y (UnitaryShimuraModels.spm χ ≫ x) (by rw [Category.assoc, h3])
  refine ⟨O'', inferInstance, inferInstance, inferInstance, ψ, inferInstance, χ, y', h1, ?_, ?_⟩
  · show y' ≫ S.c ≫ S.π = _
    rw [← Category.assoc, hy', h2]
  · rw [← cancel_mono S.c, Category.assoc, hy', h3, Category.assoc]
end Crystallinity
end
end
section
namespace Crystallinity
theorem shProj : ShProjE := shProjE (goodRedE etaleIsogeny_auxiliary_statement nerTan (sPp etKer tanLift cnt))
end Crystallinity
end
