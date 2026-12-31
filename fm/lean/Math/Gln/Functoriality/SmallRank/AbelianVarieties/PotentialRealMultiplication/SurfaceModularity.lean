import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.Specialisation
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.IsobaricTransport
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw
open EllipticTateModule (IsComplexConjugation₄)
open scoped MonObj
noncomputable section
namespace ModularityOverCMFields.RealMultiplicationSurface
open AbelianSurfaceModularity
open SystemToSurfaceStatement (toQ gr av pe)
open RelativeGroupLawSpecialization (ob mp TT pr qq lf familyLift_comp_proj lf_comp_qq mk mk_fst mk_sec)
attribute [local instance] gr
variable {A : Over (Spec (.of ℚ))} [GrpObj A] (hA : IsAbelianSurface A) (M : A.left.Modules)
  (h1 : Scheme.Modules.IsInvertible M) (h2 : Scheme.Modules.ClosedImmersionBySections M A.hom)

theorem tors (n : ℕ) (X : Pts A) : n • pe hA M h1 h2 (.ofMul X) = 0 ↔ X ^ n = 1 := by
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]; rfl

theorem alg (v : TT A Qb ⟶ A) (hv : lf 1 (𝟙 _) ≫ v = 1) : ∃ φ, (av hA M h1 h2).IsAlg Qb φ ∧
    ∀ X : Pts A, φ (pe hA M h1 h2 (.ofMul X)) = pe hA M h1 h2 (.ofMul (lf X (𝟙 _) ≫ v)) := by
  obtain ⟨-, ab, -, -, -, -, -, hind, -⟩ := bas ℚ 2 (av hA M h1 h2) Qb
  obtain ⟨y, hy⟩ : ∃ y, y = ((av hA M h1 h2).BaseChangedGroupLaw Qb).one (𝟙 _) := ⟨_, rfl⟩
  have hf : y.1 ≫ pullback.fst _ _ = (1 : ob Qb ⟶ A).left := by
    rw [hy]
    exact (pullback.lift_fst _ _ _).trans (SystemToSurfaceStatement.one_left (Subsingleton.elim _ _))
  have ho : NeronModelInfra.schemeHomOverComp y (mk v) = y := Subtype.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((mk_sec v _ y.2 1 hf).trans (by rw [hv, hf])))
    ((Category.assoc _ _ _).trans (congrArg _ (mk v).2)))
  have hb : IsHomE ((av hA M h1 h2).BaseChangedGroupLaw Qb) (mk v) := fun t x z =>
    ab.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one ab _ _ _ (hy ▸ ho) t x z
  obtain ⟨φ, hφ⟩ := hind _ hb
  refine ⟨φ, ⟨_, hb, hφ⟩, fun X => AlgPoints.toPoint_injective (Subtype.ext ?_)⟩
  exact (hφ _ (lf X (𝟙 _)).left (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)).symm.trans
    (mk_sec v _ (pullback.lift_snd _ _ _) X (pullback.lift_fst _ _ _))

include hA h1 h2 in
theorem ext_t (v v' : TT A Qb ⟶ A)
    (h : ∀ (n : ℕ) (X : Pts A), X ^ 2 ^ n = 1 → lf X (𝟙 _) ≫ v = lf X (𝟙 _) ≫ v') : v = v' := by
  obtain ⟨hc, ab, -⟩ := bas ℚ 2 (av hA M h1 h2) Qb
  have hb : mk v = mk v' := RelativeGroupLaw.eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq Qb _
    ((av hA M h1 h2).BaseChangedGroupLaw Qb) hc ab 2 Nat.prime_two (by norm_num) _ _ fun n x hx => by
      obtain ⟨X, hX⟩ := (pe hA M h1 h2).surjective (EndomorphismCompositionBasics.dn _ Qb x)
      have hf : x.1 ≫ pullback.fst _ _ = X.toMul.left := by
        rw [← EndomorphismCompositionBasics.up_dn x, EndomorphismCompositionBasics.up_fst, ← hX]; rfl
      have ht : X.toMul ^ 2 ^ n = 1 := (tors hA M h1 h2 _ _).1 ((EndomorphismCompositionBasics.tors_iff _ _).2 (by
        rwa [ofMul_toMul, hX, EndomorphismCompositionBasics.up_dn]))
      exact Subtype.ext (pullback.hom_ext ((Category.assoc _ _ _).trans ((mk_sec v _ x.2 _ hf).trans (by
        rw [h n _ ht]; exact ((Category.assoc _ _ _).trans (mk_sec v' _ x.2 _ hf)).symm)))
        (((Category.assoc _ _ _).trans (congrArg _ (mk v).2)).trans
          ((Category.assoc _ _ _).trans (congrArg _ (mk v').2)).symm))
  exact Over.OverMorphism.ext (by rw [← mk_fst, ← mk_fst v', hb])

theorem geo (u : A ⨯ pt Qbar ⟶ A) (b : ℕ) (hu1 : prod.lift 1 (𝟙 _) ≫ u = 1)
    (hu2 : prod.lift u prod.snd ≫ u = prod.fst ^ b) (hun : ∀ n : ℤ, u ≠ prod.fst ^ n) :
    ∃ φ, (av hA M h1 h2).IsAlg Qb φ ∧ φ * φ = (b : Module.End ℤ ((av hA M h1 h2).Pt Qb)) ∧ ∀ m : ℤ, φ ≠ m := by
  let v : TT A Qb ⟶ A := prod.lift pr qq ≫ u
  have hF : ∀ X : Pts A, lf X (𝟙 _) ≫ v = prod.lift X (𝟙 _) ≫ u := fun X => by
    simp only [v]; rw [prod.comp_lift_assoc, familyLift_comp_proj, lf_comp_qq]
  obtain ⟨φ, aφ, hφ⟩ := alg hA M h1 h2 v (by rw [hF]; exact hu1)
  simp only [hF] at hφ
  refine ⟨φ, aφ, LinearMap.ext fun x => ?_, fun m hm => hun m ?_⟩
  · obtain ⟨X, rfl⟩ := (pe hA M h1 h2).surjective x
    rw [← ofMul_toMul X, Module.End.mul_apply, hφ, hφ]
    have h3 : prod.lift (prod.lift X.toMul (𝟙 _) ≫ u) (𝟙 _) ≫ u = X.toMul ^ b := by
      have h4 := congrArg (prod.lift X.toMul (𝟙 _) ≫ ·) hu2
      simpa only [prod.comp_lift_assoc, prod.lift_fst, prod.lift_snd, MonObj.comp_pow] using h4
    rw [h3, ofMul_pow, map_nsmul, Module.End.natCast_apply]
  · have h4 : v = pr ^ m := ext_t hA M h1 h2 _ _ fun n X _ => by
      rw [hF, GrpObj.comp_zpow, familyLift_comp_proj]
      exact Additive.ofMul.injective ((pe hA M h1 h2).injective (by
        rw [← hφ, hm, ofMul_zpow, map_zsmul, Module.End.intCast_apply]))
    have h5 := congrArg (lf (prod.fst : A ⨯ pt Qbar ⟶ A) prod.snd ≫ ·) h4
    simpa only [v, prod.comp_lift_assoc, familyLift_comp_proj, lf_comp_qq, prod.lift_fst_snd, Category.id_comp, GrpObj.comp_zpow] using h5

end ModularityOverCMFields.RealMultiplicationSurface
namespace ModularityOverCMFields.S
open AbelianSurfaceModularity AbelianSurfaceModularity.IsobaricTransportTorsionCharpoly ModularityOverCMFields.RealMultiplicationSurface
theorem surfOf : SurfOf := fun hD hI hO hP hS hU A _ hPr ⟨u, b, hb, hu1, hu2, hun⟩ => by
  have hA := proj A hPr.smooth hPr.connected hPr.proper
  obtain ⟨n, i₀, hi⟩ := hA.projective
  obtain ⟨M, h1, h2⟩ := SystemToSurfaceStatement.pres (f := A.hom) i₀ hi
  obtain ⟨φ, aφ, hsq, hne⟩ := geo hA M h1 h2 u b hu1 hu2 hun
  obtain ⟨-, c, hc, -⟩ := SystemToSurfaceStatement.exists_conj ℚ (algebraMap ℚ ℝ)
  obtain ⟨S, bs, i, hok, hin, hr, hai, hbb⟩ := hS (SystemToSurfaceStatement.av hA M h1 h2)
  refine modular_of_system_modular bas _ (SystemToSurfaceStatement.pe hA M h1 h2) (fun σ x => SystemToSurfaceStatement.pe_act_eq_act_pe hA M h1 h2 σ (.ofMul x)) S hok bs
    (fun l _ g => (hbb l).1 g) ?_
  have hyp456 := hO S hok
  obtain ⟨x, rfl⟩ := (hr φ).1 aφ
  have hx : x * x = ((b : ℤ) : S.E) := hin (by rw [map_mul, hsq, map_intCast]; simp)
  have hxn : ∀ m : ℤ, x ≠ m := fun m e => hne m (by rw [e, map_intCast])
  by_cases hf : ∀ y, S.a c y = y → ∃ m : ℤ, y = m
  · obtain ⟨⟨p1, p2, p3, -⟩, -⟩ := hP S hyp456
    exact hD S hyp456 (ModularityOverCMFields.RealMultiplicationSurface.delta S hok p1 p2 p3 hc (by exact_mod_cast hb) hx hxn hf)
  · push Not at hf
    obtain ⟨y, hy, hyn⟩ := hf
    have hcm : i y * (SystemToSurfaceStatement.av hA M h1 h2).act c = (SystemToSurfaceStatement.av hA M h1 h2).act c * i y := by
      have h3 := hai c y
      rwa [hy] at h3
    obtain ⟨ψ, hψ, hψc, hψn⟩ := hU _ c (i y) hc ((hr _).2 ⟨y, rfl⟩) hcm
      (fun m e => hyn m (hin (by rw [e, map_intCast])))
    obtain ⟨z, rfl⟩ := (hr ψ).1 hψ
    refine hI S c z hok ⟨hc, ?_, fun m hn => hψn m (by simpa using hn.map i)⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply hok.inj 2
    have h3 := hok.eqv 2 c z
    rw [show (S.ρ 2 c).val * S.τ 2 z = S.τ 2 z * (S.ρ 2 c).val by
      rw [(hbb 2).1, (hbb 2).2, ← mat_mul, ← mat_mul, hψc]] at h3
    exact (Units.mul_left_inj (S.ρ 2 c)).1 h3
end ModularityOverCMFields.S
