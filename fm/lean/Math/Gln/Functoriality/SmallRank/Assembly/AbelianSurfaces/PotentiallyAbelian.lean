import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.EndomorphismDegree
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.Frobenius
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.FiniteField
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.PRankBound
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.SpreadingOut
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.TorsionReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.OpenSubgroups
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.EndomorphismReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.DualityAndDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.JordanHolder
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.CharacterWeights
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CharacterLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.SumsAndInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.TensorProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.RationalProjectiveTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.CliffordTheory
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.OrdinaryPieces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.IsobaricTransport
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.Specialisation
import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.RealEndomorphisms
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.QuasiProjective
section
namespace AbelianSurfaceModularity.L
theorem fin : T.AbelianFiniteFieldFacts := AbelianSurfaceModularity.fin deg bas frb weilBoundAbelianVariety_holds
theorem sys : T.SystemFromGeometry := AbelianSurfaceModularity.sys bas fin prk abelianSpreadingOut_holds (red bas) opn (erd opn bas) frb
theorem nilpotentGivesRealProjector_holds : T.NilpotentGivesRealProjector := AbelianSurfaceModularity.nilpotentGivesRealProjector_of_projector bas (prj bas)
theorem groupObjectToAbelianVariety_holds : T.GroupObjectToAbelianVariety := AbelianSurfaceModularity.groupObjectToAbelianVariety_of_baseChange bas
theorem pa : T.PotentiallyAbelianCase := AbelianSurfaceModularity.pa jh (clf wt unramifiedAtLFiniteOrder_holds) psi unramifiedAtLFiniteOrder_holds m1 modularSumInduction_holds mt ma sol (rational_projective_traces_of_weights unramifiedAtLFiniteOrder_holds wt)
theorem i3 : T.I3 := AbelianSurfaceModularity.i3 ok2 ordinaryDistinguishedPrimes_holds ord pac pa
end AbelianSurfaceModularity.L
end
section
theorem AbelianSurfaceModularity.s3 : AbelianSurfaceModularity.S3 := AbelianSurfaceModularity.e3 AbelianSurfaceModularity.L.sys AbelianSurfaceModularity.L.groupObjectToAbelianVariety_holds AbelianSurfaceModularity.L.nilpotentGivesRealProjector_holds AbelianSurfaceModularity.bas AbelianSurfaceModularity.L.i3
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw
open scoped MonObj TensorProduct
noncomputable section
namespace AbelianSurfaceModularity
namespace RelativeGroupLawSpecialization
open SystemToSurfaceStatement (toQ gr av)
attribute [local instance] gr
variable {A : Over (Spec (.of ℚ))} [GrpObj A] (hA : IsAbelianSurface A) (M : A.left.Modules)
  (h1 : Scheme.Modules.IsInvertible M) (h2 : Scheme.Modules.ClosedImmersionBySections M A.hom)
  (L : Type) [Field L] [Algebra ℚ L]

def pe : Additive (ob L ⟶ A) ≃+ (av hA M h1 h2).Pt L where
  toFun x := AlgPoints.ofPoint (overHomToSchemeHomOver (g := (ob L).hom) (f := A.hom) x.toMul)
  invFun y := .ofMul (schemeHomOverToOverHom (AlgPoints.toPoint y))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem one_left {t t' : Spec (.of L) ⟶ Spec (.of ℚ)} (h : t = t') :
    (1 : Over.mk t ⟶ Over.mk A.hom).left = (1 : Over.mk t' ⟶ Over.mk A.hom).left := by
  subst h; rfl

theorem tors (n : ℕ) (X : ob L ⟶ A) : n • pe hA M h1 h2 L (.ofMul X) = 0 ↔ X ^ n = 1 := by
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]; rfl

variable [IsAlgClosed L] [CharZero L] {L}

theorem alg (v : TT A L ⟶ A) (hv : lf 1 (𝟙 _) ≫ v = 1) : ∃ φ, (av hA M h1 h2).IsAlg L φ ∧
    ∀ X, φ (pe hA M h1 h2 L (.ofMul X)) = pe hA M h1 h2 L (.ofMul (lf X (𝟙 _) ≫ v)) := by
  obtain ⟨-, ab, -, -, -, -, -, hind, -⟩ := bas ℚ 2 (av hA M h1 h2) L
  obtain ⟨y, hy⟩ : ∃ y, y = ((av hA M h1 h2).BaseChangedGroupLaw L).one (𝟙 _) := ⟨_, rfl⟩
  have hf : y.1 ≫ pullback.fst _ _ = (1 : ob L ⟶ A).left := by
    rw [hy]
    exact (pullback.lift_fst _ _ _).trans (one_left L (Subsingleton.elim _ _))
  have ho : NeronModelInfra.schemeHomOverComp y (mk v) = y := Subtype.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((mk_sec v _ y.2 1 hf).trans (by rw [hv, hf])))
    ((Category.assoc _ _ _).trans (congrArg _ (mk v).2)))
  have hb : IsHomE ((av hA M h1 h2).BaseChangedGroupLaw L) (mk v) := fun t x z =>
    ab.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one ab _ _ _ (hy ▸ ho) t x z
  obtain ⟨φ, hφ⟩ := hind _ hb
  refine ⟨φ, ⟨_, hb, hφ⟩, fun X => AlgPoints.toPoint_injective (Subtype.ext ?_)⟩
  exact (hφ _ (lf X (𝟙 _)).left (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)).symm.trans
    (mk_sec v _ (pullback.lift_snd _ _ _) X (pullback.lift_fst _ _ _))

include hA h1 h2 in
theorem ext_t (v v' : TT A L ⟶ A) (h : ∀ (n : ℕ) (X : ob L ⟶ A), X ^ 2 ^ n = 1 → lf X (𝟙 _) ≫ v = lf X (𝟙 _) ≫ v') :
    v = v' := by
  obtain ⟨hc, ab, -⟩ := bas ℚ 2 (av hA M h1 h2) L
  have hb : mk v = mk v' := RelativeGroupLaw.eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq L _
    ((av hA M h1 h2).BaseChangedGroupLaw L) hc ab 2 Nat.prime_two (by norm_num) _ _ fun n x hx => by
      obtain ⟨X, hX⟩ := (pe hA M h1 h2 L).surjective (EndomorphismCompositionBasics.dn _ L x)
      have hf : x.1 ≫ pullback.fst _ _ = X.toMul.left := by
        rw [← EndomorphismCompositionBasics.up_dn x, EndomorphismCompositionBasics.up_fst, ← hX]; rfl
      have ht : X.toMul ^ 2 ^ n = 1 := (tors hA M h1 h2 L _ _).1 ((EndomorphismCompositionBasics.tors_iff _ _).2 (by
        rwa [ofMul_toMul, hX, EndomorphismCompositionBasics.up_dn]))
      exact Subtype.ext (pullback.hom_ext ((Category.assoc _ _ _).trans ((mk_sec v _ x.2 _ hf).trans (by
        rw [h n _ ht]; exact ((Category.assoc _ _ _).trans (mk_sec v' _ x.2 _ hf)).symm)))
        (((Category.assoc _ _ _).trans (congrArg _ (mk v).2)).trans
          ((Category.assoc _ _ _).trans (congrArg _ (mk v').2)).symm))
  exact Over.OverMorphism.ext (by rw [← mk_fst, ← mk_fst v', hb])

include hA h1 h2 in
theorem sur (j : L →+* ℂ) (n : ℕ) (Y : ob ℂ ⟶ A) (hY : Y ^ 2 ^ n = 1) :
    ∃ X : ob L ⟶ A, X ^ 2 ^ n = 1 ∧ mp j ≫ X = Y := by
  have := SystemToSurfaceStatement.proper hA
  have e : ∀ (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K] [CharZero K],
      Nat.card {X : ob K ⟶ A // X ^ 2 ^ n = 1} = (2 ^ n) ^ 4 := fun K _ _ _ _ =>
    (Nat.card_congr ((Additive.ofMul.trans (pe hA M h1 h2 K).toEquiv).subtypeEquiv fun X =>
      (tors hA M h1 h2 K _ X).symm.trans (by rw [Submodule.mem_torsionBy_iff, natCast_zsmul]; rfl))).trans
      ((bas ℚ 2 (av hA M h1 h2) K).2.2.2.2.1 2 Nat.prime_two (by norm_num) n)
  let f : {X : ob L ⟶ A // X ^ 2 ^ n = 1} → {X : ob ℂ ⟶ A // X ^ 2 ^ n = 1} := fun X =>
    ⟨mp j ≫ X.1, by rw [← MonObj.comp_pow, X.2, MonObj.comp_one]⟩
  have : Finite {X : ob ℂ ⟶ A // X ^ 2 ^ n = 1} := Nat.finite_of_card_ne_zero (by rw [e]; positivity)
  obtain ⟨X, hX⟩ := (Nat.bijective_iff_injective_and_card f).2 ⟨fun a b h =>
    Subtype.ext (cancel j j.injective (congrArg Subtype.val h)), (e L).trans (e ℂ).symm⟩ |>.2 ⟨Y, hY⟩
  exact ⟨X.1, X.2, congrArg Subtype.val hX⟩

theorem real (hE : EndRealNeInt A) : ∃ c φ, EllipticTateModule.IsComplexConjugation₄ c ∧ (av hA M h1 h2).IsAlg Qb φ ∧
    φ * (av hA M h1 h2).act c = (av hA M h1 h2).act c * φ ∧ ∀ m : ℤ, φ ≠ m := by
  obtain ⟨u, hu1, hu2⟩ := hE
  have := SystemToSurfaceStatement.proper hA
  have := (SystemToSurfaceStatement.bundle hA).smooth
  obtain ⟨-, c, ⟨j, hj⟩, -⟩ := SystemToSurfaceStatement.exists_conj ℚ (algebraMap ℚ ℝ)
  obtain ⟨T, hT, w, hw⟩ := desc (prod.lift (pr (R := ℝ)) qq ≫ u)
  have := (Subalgebra.fg_iff_finiteType T).1 hT
  let ρ : T →+* ℂ := Complex.ofRealHom.comp T.val.toRingHom
  obtain ⟨κ, hκ⟩ := spec ρ j w
  have hb : ∀ {K : Type} [Field K] [Algebra ℚ K] (a : T →+* K) (X : ob K ⟶ A),
      lf X (𝟙 _) ≫ bc a ≫ w = lf X (mp a) ≫ w := fun a X => by rw [lf_comp_bc_assoc, Category.id_comp]
  have ho : lf (1 : ob ℂ ⟶ A) (mp ρ) ≫ w = 1 := by
    rw [← mp_mp, ← lf_comp_bc_assoc, hw, prod.comp_lift_assoc, familyLift_comp_proj, lf_comp_qq]
    simpa only [prod.comp_lift_assoc, MonObj.comp_one, Category.comp_id] using congrArg (mp Complex.ofRealHom ≫ ·) hu1
  obtain ⟨ψ, -, hψ⟩ := alg hA M h1 h2 (bc ρ ≫ w) (by rw [hb, ho])
  obtain ⟨φ, aφ, hφ⟩ := alg hA M h1 h2 (bc κ ≫ w) (by
    rw [hb]; exact hκ 1 1 (by rw [MonObj.comp_one, ho]))
  simp only [hb] at hψ hφ
  have ht : ∀ (n : ℕ) (X : ob Qb ⟶ A), X ^ 2 ^ n = 1 → lf (mp j ≫ X) (mp ρ) ≫ w = mp j ≫ lf X (mp κ) ≫ w := fun n X hX => by
    obtain ⟨Y, -, hY⟩ := sur hA M h1 h2 j n (lf (mp j ≫ X) (mp ρ) ≫ w) (by
      rw [← tors hA M h1 h2, ← hψ, ← map_nsmul, (tors hA M h1 h2 _ _ _).2 (by
        rw [← MonObj.comp_pow, hX, MonObj.comp_one]), map_zero])
    rw [hκ X Y hY.symm, hY]
  refine ⟨c, φ, ⟨j, hj⟩, aφ, ?_, fun m hm => hu2 m ?_⟩
  · obtain ⟨-, -, -, -, -, ⟨E, hE⟩, hf, -, hcj, -⟩ := bas ℚ 2 (av hA M h1 h2) Qb
    have hc : mp j ≫ mp (c : Qb →+* Qb) = mp (starRingEnd ℂ) ≫ mp j := by
      rw [mp_mp, mp_mp]; exact congrArg mp (RingHom.ext hj)
    have hr : mp (starRingEnd ℂ) ≫ mp ρ = mp ρ := by
      rw [mp_mp]; exact congrArg mp (RingHom.ext fun x => Complex.conj_ofReal _)
    have hp : ∀ (g : G) X, (av hA M h1 h2).act g (pe hA M h1 h2 Qb (.ofMul X)) =
      pe hA M h1 h2 Qb (.ofMul (mp (g : Qb →+* Qb) ≫ X)) := fun _ _ => rfl
    have hi : ∀ X : ob Qb ⟶ A, mp (c.symm : Qb →+* Qb) ≫ mp (c : Qb →+* Qb) ≫ X = X := fun X => by
      rw [← Category.assoc, mp_mp, show (c.symm : Qb →+* Qb).comp c = .id _ from RingHom.ext c.symm_apply_apply, mp_id,
        Category.id_comp]
    have h0 := hf 2 ((av hA M h1 h2).act c.symm * φ * (av hA M h1 h2).act c - φ) Nat.prime_two (by norm_num)
      ((hE _).1 (E.sub_mem ((hE _).2 (hcj c.symm φ aφ)) ((hE _).2 aφ))) fun n x hx => by
        obtain ⟨X, rfl⟩ := (pe hA M h1 h2 Qb).surjective x
        have hX := (tors hA M h1 h2 Qb _ X.toMul).1 hx
        have := hκ (mp (c : Qb →+* Qb) ≫ X.toMul) (mp (c : Qb →+* Qb) ≫ lf X.toMul (mp κ) ≫ w) (by
          rw [reassoc_of% hc, reassoc_of% hc, ← ht n _ hX, comp_familyLift_assoc, hr])
        rw [← ofMul_toMul X, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hp, hφ, hφ, hp, this, hi,
          sub_self]
    have h3 : (av hA M h1 h2).act c * (av hA M h1 h2).act c.symm = 1 := LinearMap.ext fun x => by
      obtain ⟨X, rfl⟩ := (pe hA M h1 h2 Qb).surjective x
      rw [← ofMul_toMul X, Module.End.mul_apply, hp, hp, ← Category.assoc, mp_mp,
        show (c : Qb →+* Qb).comp c.symm = .id _ from RingHom.ext c.apply_symm_apply, mp_id, Category.id_comp]
      rfl
    conv_rhs => rw [← sub_eq_zero.1 h0, ← _root_.mul_assoc, ← _root_.mul_assoc, h3, _root_.one_mul]
  · have h4 : bc ρ ≫ w = pr ^ m := ext_t hA M h1 h2 _ _ fun n Y hY => by
      obtain ⟨X, hX, rfl⟩ := sur hA M h1 h2 j n Y hY
      have : lf X (mp κ) ≫ w = X ^ m := Additive.ofMul.injective ((pe hA M h1 h2 Qb).injective (by
        rw [← hφ, hm, ofMul_zpow, map_zsmul, Module.End.intCast_apply]))
      rw [hb, ht n X hX, this, GrpObj.comp_zpow, GrpObj.comp_zpow, familyLift_comp_proj]
    have := epi_baseChange_ofReal (A := A)
    have h5 : prod.lift (pr (R := ℝ)) qq ≫ u = pr ^ m := by
      rw [← cancel_epi (bc Complex.ofRealHom), ← hw, GrpObj.comp_zpow, bc, familyLift_comp_proj, lf_comp_bc_assoc, Category.assoc, mp_mp]
      exact h4
    have := congrArg (lf (prod.fst : A ⨯ pt ℝ ⟶ A) prod.snd ≫ ·) h5
    simpa only [prod.comp_lift_assoc, familyLift_comp_proj, lf_comp_qq, prod.lift_fst_snd, Category.id_comp, GrpObj.comp_zpow] using this

end RelativeGroupLawSpecialization
open IsobaricTransportTorsionCharpoly in
theorem main_of (h4 : T.I4) : AbelianSurfaceModularity.Main := fun A _ hP h => by
  have hA := proj A hP.smooth hP.connected hP.proper
  refine h.elim (s3 A hA) fun hE => ?_
  obtain ⟨n, i, hi⟩ := hA.projective
  obtain ⟨M, h1, h2⟩ := SystemToSurfaceStatement.pres (f := A.hom) i hi
  obtain ⟨c, φ, hc, hφ, hcm, hne⟩ := RelativeGroupLawSpecialization.real hA M h1 h2 hE
  obtain ⟨ψ, hψ, hψc, hψn⟩ := L.nilpotentGivesRealProjector_holds _ c φ hc hφ hcm hne
  obtain ⟨S, b, i, hok, -, hr, -, hb⟩ := L.sys (SystemToSurfaceStatement.av hA M h1 h2)
  obtain ⟨x, rfl⟩ := (hr ψ).1 hψ
  refine modular_of_system_modular bas _ (SystemToSurfaceStatement.pe hA M h1 h2) (fun σ x => SystemToSurfaceStatement.pe_act_eq_act_pe hA M h1 h2 σ (.ofMul x)) S hok b
    (fun l _ g => (hb l).1 g) (h4 S c x hok ⟨hc, ?_, fun m hn => hψn m (by simpa using hn.map i)⟩)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply hok.inj 2
  have h1 := hok.eqv 2 c x
  rw [show (S.ρ 2 c).val * S.τ 2 x = S.τ 2 x * (S.ρ 2 c).val by
    rw [(hb 2).1, (hb 2).2, ← mat_mul, ← mat_mul, hψc]] at h1
  exact (Units.mul_left_inj (S.ρ 2 c)).1 h1

end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open GoodReductionJacobian.RelativeGroupLaw EtaleCohomologyTheory.Van.Tr UnitaryShimuraModels.AffineOrdinaryLocusAux
open AbelianSurfaceModularity.AbelianSchemeReduction (residueMap_eq_zero_iff_mem inj_abs)
open AbelianSurfaceModularity.IsobaricTransportTorsionCharpoly (HasTorsionCharpoly hc_all)
noncomputable section
namespace AbelianSurfaceModularity.GoodModelCharpoly
theorem hc_of {M N : Type} [AddCommGroup M] [AddCommGroup N] (r : M →+ N) {φ : Module.End ℤ M} {ψ : Module.End ℤ N}
    {f : ℤ[X]} {n : ℕ} (h : ∀ x, r (φ x) = ψ (r x)) (inj : ∀ x, n • x = 0 → r x = 0 → x = 0)
    (sur : ∀ y, n • y = 0 → ∃ x, n • x = 0 ∧ r x = y) (H : HasTorsionCharpoly ψ f n) : HasTorsionCharpoly φ f n := by
  obtain ⟨E, T, i, s, t, a, c⟩ := H
  choose u hu hr using fun a => sur (E a) (t a)
  have ex : ∀ x y, n • x = 0 → n • y = 0 → r x = r y → x = y := fun x y hx hy e =>
    sub_eq_zero.1 (inj _ (by rw [smul_sub, hx, hy, sub_zero]) (by rw [map_sub, e, sub_self]))
  refine ⟨.mk' u fun b d => ex _ _ (hu _) (by rw [smul_add, hu, hu, add_zero]) (by simp [hr]), T,
    fun b d e => i (by rw [← hr, ← hr]; exact congrArg r e), fun x hx => ?_, hu,
    fun b => ex (φ (u b)) (u _) (by rw [← map_nsmul, hu, map_zero]) (hu _) (by rw [h, hr, hr, a]), c⟩
  obtain ⟨b, hb⟩ := s (r x) (by rw [← map_nsmul, hx, map_zero])
  exact ⟨b, ex (u b) x (hu _) hx ((hr b).trans hb)⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem fib {R : Type} [CommRing R] {g : ℕ} (A : AbelianSchemeOfDim R g) (k : Type) [Field k] [PerfectField k] [Algebra R k] (hk : Sub k)
    (K : Type) [Field K] [Algebra R K] [Algebra k K] [IsScalarTower R k K] :
    ∃ (B : AV k g) (e : B.Pt K ≃+ A.L.AlgPoints A.hc K), ∀ (σ : K →ₐ[k] K) x,
      e (B.mp σ x) = AlgPoints.map (σ.restrictScalars R) (e x) := by
  have ab := A.ab.baseChange_of_field (AV.sp R k)
  obtain ⟨n, i, hi⟩ := AbelianVarietyProjective.main ab
  obtain ⟨L, P, h1, h2⟩ := ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial i
  have e : i ≫ ProjSpace.π k n = pullback.snd A.f (AV.sp R k) := ext_to_Spec (CommRingCat.hom_ext (hk _ _ _))
  refine ⟨⟨_, _, A.L.baseChange (AV.sp R k), RelativeGroupLaw.IsCommutative.baseChange _ A.hc, ab,
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := g)).of_isPullback (.of_hasPullback _ _) A.sm,
    L, ⟨h2⟩, (show L.ClosedImmersionBySections (pullback.snd _ _) from e ▸ ⟨n, P, by rw [h1]; exact hi⟩)⟩,
    AbelianVarietySpreadingOut.eP _ A.hc (.of_hasPullback _ _) fun t x y => pullback.lift_fst _ _ _, fun σ x => ?_⟩
  exact AlgPoints.toPoint_injective (Subtype.ext (Category.assoc _ _ _))

theorem tcard {M N : Type} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (n : ℤ) :
    Nat.card (Submodule.torsionBy ℤ M n) = Nat.card (Submodule.torsionBy ℤ N n) :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    simp only [Submodule.mem_torsionBy_iff, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [← map_zsmul, EmbeddingLike.map_eq_zero_iff])

theorem core {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Algebra R ℚ]
    (hR : Sub R) (A : AbelianSchemeOfDim R 2) (P : Ideal Zb) [P.IsMaximal] (ψ : R →+* UnitarySimilitudeShimura.ClosureValuationRing P) {p : ℕ}
    (hp : p.Prime) (hpP : (p : Zb) ∈ P) : ∃ f : ℤ[X], ∀ (s : G) (sK : Qb →ₐ[R] Qb) (n : ℕ), (∀ z, sK z = s z) →
      (n : Zb) ∉ P → ((∀ z, s • z - z ∈ P) → ∀ x : A.L.AlgPoints A.hc Qb, n • x = 0 → AlgPoints.map sK x = x) ∧
      ((∀ z, s • z - z ^ p ∈ P) → HasTorsionCharpoly (AlgPoints.map (L := A.L) (hc := A.hc) sK).toIntLinearMap f n) := by
  let := ψ.toAlgebra
  have : IsScalarTower R (UnitarySimilitudeShimura.ClosureValuationRing P) Qb := .of_algebraMap_eq' (hR _ _ _)
  have := Fact.mk hp
  have nz : ∀ l : ℕ, (l : UnitarySimilitudeShimura.primeResidueField P) = 0 ↔ (l : Zb) ∈ P := fun l => by rw [← residueMap_eq_zero_iff_mem, map_natCast]
  have hp0 := (nz p).2 hpP
  let I := RingHom.ker (algebraMap R (UnitarySimilitudeShimura.primeResidueField P))
  have : I.IsMaximal := (RingHom.ker_isPrime _).isMaximal fun h => hp.ne_zero (by
    have : (p : R) ∈ I := by simpa [I] using hp0
    rwa [show I = ⊥ from h, Ideal.mem_bot, Nat.cast_eq_zero] at this)
  let := Ideal.Quotient.field I
  let := (RingHom.kerLift (algebraMap R (UnitarySimilitudeShimura.primeResidueField P))).toAlgebra
  have : IsScalarTower R (R ⧸ I) (UnitarySimilitudeShimura.primeResidueField P) := .of_algebraMap_eq' (hR _ _ _)
  have hk : Sub (R ⧸ I) := fun S _ a b => Ideal.Quotient.ringHom_ext (hR _ _ _)
  have : CharP (UnitarySimilitudeShimura.primeResidueField P) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  have : CharP (R ⧸ I) p := (algebraMap (R ⧸ I) (UnitarySimilitudeShimura.primeResidueField P)).charP (RingHom.injective _) p
  have : PerfectRing (R ⧸ I) p := .ofSurjective _ p fun x => ⟨x, RingHom.congr_fun (hk _ _ (.id _)) x⟩
  have := PerfectRing.toPerfectField (R ⧸ I) p
  obtain ⟨B, e, he⟩ := fib A (R ⧸ I) hk (UnitarySimilitudeShimura.primeResidueField P)
  obtain ⟨B', e', -⟩ := fib A ℚ (fun _ _ => RingHom.ext_rat) Qb
  let F : UnitarySimilitudeShimura.primeResidueField P →ₐ[R ⧸ I] UnitarySimilitudeShimura.primeResidueField P :=
    ⟨frobenius _ p, RingHom.congr_fun (hk _ ((frobenius _ p).comp (algebraMap _ _)) (algebraMap _ _))⟩
  obtain ⟨f, -, -, -, -, -, hf⟩ := L.fin _ 2 B _ p p F ⟨hp, hp0, ⟨1, one_pos, (pow_one p).symm⟩, fun _ => rfl⟩ 1
    EndomorphismCompositionBasics.alg_one
  have c2 := fun l hl h => (bas _ 2 B (UnitarySimilitudeShimura.primeResidueField P)).2.2.2.2.1 l hl ((nz l).not.2 h)
  have inj := inj_abs (rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb) (fun n => (n : Zb) ∉ P) (by simp) (fun a b h => by
    push_cast at h
    exact ⟨fun ha => h (P.mul_mem_right _ ha), fun hb => h (P.mul_mem_left _ hb)⟩) (fun l hl hq => by
    have c1 := (tcard e' _).symm.trans ((bas _ 2 B' Qb).2.2.2.2.1 l hl (Nat.cast_ne_zero.2 hl.ne_zero) 1)
    have c3 := (tcard e _).symm.trans (c2 l hl hq 1)
    rw [pow_one] at c1 c3
    exact ⟨Nat.finite_of_card_ne_zero (c1 ▸ pow_ne_zero _ hl.ne_zero), c1.trans c3.symm⟩) (surjective_red P A)
  refine ⟨f, fun s sK n hs hn => ⟨fun h x hx => ?_, fun h => ?_⟩⟩
  · have h1 := galois P A hR s sK hs (AlgHom.id R _) 
      (fun z => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((residueMap_eq_zero_iff_mem P).2 (h z)))).symm) x
    refine sub_eq_zero.1 (inj n hn _ (by rw [smul_sub, ← map_nsmul, hx, map_zero, sub_zero]) ?_)
    rw [map_sub, h1, AlgPoints.map_id]
    exact sub_self _
  have n0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  refine hc_of (ψ := (AlgPoints.map (F.restrictScalars R)).toIntLinearMap) (rd (O := UnitarySimilitudeShimura.ClosureValuationRing P) A Qb)
    (galois P A hR s sK hs _ fun z => ?_) (inj n hn) (surjective_red P A n n0) (hc_of e.symm.toAddMonoidHom (ψ := B.mp F)
      (fun x => e.injective (by simp [he])) (fun x _ h => by simpa using h)
      (fun y hy => ⟨e y, by rw [← map_nsmul, hy, map_zero], by simp⟩) (hc_all _ _ n n0 fun l hl hd _ => ?_))
  · have := (residueMap_eq_zero_iff_mem P).2 (h z)
    rw [map_sub, sub_eq_zero, map_pow] at this
    exact this.symm
  have hl' : (l : Zb) ∉ P := fun h => hn (P.mem_of_dvd (Nat.cast_dvd_cast hd) h)
  obtain ⟨b⟩ := (TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow l _ 4 (c2 l hl hl')).1
  exact ⟨c2 l hl hl', b, by simpa using hf l b fun h => hl' (h ▸ hpP)⟩
end AbelianSurfaceModularity.GoodModelCharpoly
end
end
