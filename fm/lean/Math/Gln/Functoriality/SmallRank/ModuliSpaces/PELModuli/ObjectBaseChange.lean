import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionClopen
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Inv RosatiCompatiblePullback Sp SymmetricPullback ofPolarisedAbelianScheme spm)
open AbS Cl
namespace PELObjectBaseChange
open _root_.UnitaryShimuraModels.Obj
variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ} {X : AbS R g} {X' : AbS S g} {φ : R →+* S}
  {gA : X'.A ⟶ X.A} {O : Type} [Ring O] [StarRing O] {ι : O →+* End X} {ι' : O →+* End X'}
end PELObjectBaseChange
variable {k : Type} [Field k] [NumberField k]
theorem PELObjectBaseChange.exists_pObj_baseChange (hS : SymmetricPullback) (hR : RosatiCompatiblePullback) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (D : Dat k) {T T' : Type} [CommRing T] [CommRing T']
    (φ : T →+* T') (t : ℕ) (u : PObj D t T) : ∃ (u' : PObj D t T') (gA : u'.X.A ⟶ u.X.A), u.IsPolarisedBaseChange₂ φ u' gA := by
  obtain ⟨X', gA, hb⟩ := bc T T' φ D.g u.X
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bh hb
  have hr : LocallyIsomorphicOnBase X' (pb gA u.L) (pb gA u.L) := (Polarisation.LocIsoOnBase.equivalence _).refl _
  exact ⟨⟨X', e.comp u.i, pb gA u.L, invertible_pullback gA u.inv, Obj.kEq_of_isBC_of_lIso hb u.inv (invertible_pullback gA u.inv) hr u.ker,
    Obj.normalised_baseChange hS hb (fun b => he (u.i b)) _ u.inv u.nrm, Obj.ros_pb_of_isBC hR hb (fun b => he (u.i b)) u.inv u.ros⟩,
    gA, hb, fun b => he (u.i b), hr⟩
theorem PELObjectBaseChange.exists_nObj_baseChange (hS : SymmetricPullback) (hR : RosatiCompatiblePullback) (bh : HomBaseChange) (D : Dat k) (i : Lev D) {T T' : Type} [CommRing T] [CommRing T']
    (φ : T →+* T') (u : NaiveModuliObject₃ i T) : ∃ (u' : NaiveModuliObject₃ i T') (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₃ φ u' gA := by
  obtain ⟨v, hv⟩ := PolarisedAbelianScheme.exists_isPullback φ u.u
  obtain ⟨gA, hg, hmul, hP, ⟨epol⟩⟩ := id hv
  have hb : IsBC φ u.X (ofPolarisedAbelianScheme v) gA := ⟨hg, fun t' x y => hmul t' x y⟩
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bh hb
  have h0 : Inv u.u.pol := u.u.pol_isInvertible
  have h1 : Inv v.pol := v.pol_isInvertible
  let eQ := AddEquiv.ofBijective (Obj.pu hb (𝟙 (Sp T')) (spm φ) (Category.id_comp _))
    ⟨Obj.pushforwardPoint_injective hb _ _ _, fun y => Obj.exists_pu_eq hb _ _ _ y⟩
  let Q' : Fin i.r → (ofPolarisedAbelianScheme v).Pt (𝟙 _) := fun s => eQ.symm (Pt.res u.X (spm φ) (Category.comp_id _) (u.Q s))
  have hs : SameCl (ofPolarisedAbelianScheme v) (pb gA u.u.pol) v.pol := Obj.sameCl_of_lIso_of_inv (invertible_pullback _ h0) h1 (locIso_of_iso _ ⟨epol⟩)
  refine ⟨⟨v, PolarisedAbelianScheme.thetaTypeLocally_of_isPullback (fun _ => i.t) φ u.u v hv u.theta,
    e.comp u.ι, Obj.nrm_of_iso _ _ (invertible_pullback _ h0) h1 ⟨epol⟩ (Obj.normalised_baseChange hS hb (fun b => he _) _ h0 u.nrm),
    Obj.ros_of_ros_of_sameCl _ (invertible_pullback _ h0) h1 hs (Obj.ros_pb_of_isBC hR hb (fun b => he _) h0 u.ros), Q', fun s => ?_⟩,
    gA, hb, fun b => he _, ⟨epol⟩, hP, fun s => congrArg Subtype.val (eQ.apply_symm_apply _)⟩
  apply eQ.injective
  rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, ← map_nsmul, u.Q_tors s, map_zero]
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS)
open AbS
namespace PELObjectBaseChange
open _root_.UnitaryShimuraModels.Obj
variable {k : Type} [Field k] [NumberField k] {T : Type} [CommRing T] (D : Dat k)
theorem quad {V : Type} [AddCommGroup V] [Module T V] (Dv : D.O →+* Module.End T V)
    (s : NumberField.RingOfIntegers k →+* T) :
    Polynomial.aeval (Dv D.α) (∏ j, (Polynomial.X - Polynomial.C (s (D.τ j D.α)))) = 0 :=
  _root_.MiddleDegreeVanishing.SG.Adm.quad_rel D s Dv

end PELObjectBaseChange
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS lieBC_holds lieEx_holds)
open AbS
namespace PELObjectBaseChange
open _root_.UnitaryShimuraModels.Obj
export _root_.UnitaryShimuraModels.Obj (eigenspace_vanishing_baseChange isDifferential_baseChange rank_base_change Φ Φ_alg)
variable {T T' : Type} [CommRing T] [CommRing T'] {g : ℕ} {X : AbS T g} {X' : AbS T' g} {gA : X'.A ⟶ X.A}
variable {k : Type} [Field k] [NumberField k]
namespace EigenspaceRankBaseChange
open Polynomial
variable {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T'] {V : Type} [AddCommGroup V] [Module T V]
  {V' : Type} [AddCommGroup V'] [Module T' V']

theorem conjBC_aeval (e : T' ⊗[T] V ≃ₗ[T'] V') (A : Module.End T V) (q : T[X]) :
    Φ e (aeval A q) = aeval (Φ e A) (q.map (algebraMap T T')) := by
  rw [aeval_def, aeval_def, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun t => Φ_alg e t

theorem idem_rel {P : Module.End T V} (hP : IsIdempotentElem P) :
    (P - algebraMap T _ 1) * (P - algebraMap T _ 0) = 0 := by
  rw [map_zero, sub_zero, map_one, sub_mul, one_mul, hP.eq, sub_self]

theorem range_idem {P : Module.End T V} (hP : IsIdempotentElem P) :
    LinearMap.ker (P - algebraMap T _ 1) = LinearMap.range P := by
  rw [_root_.UnitaryShimuraModels.Obj.ker_eq_range P 1 0 (by simp) (idem_rel hP), map_zero, sub_zero]

theorem rank_eigenspace_baseChange₃ {k : Type} [Field k] [NumberField k] (D : Dat k) [Module.Finite T V] [Module.Projective T V]
    (e : T' ⊗[T] V ≃ₗ[T'] V') (s : NumberField.RingOfIntegers k →+* T) (Dv : D.O →+* Module.End T V)
    (hs : IsUnit (s D.dis)) (j : D.I) (p : PrimeSpectrum T') :
    Module.rankAtStalk (LinearMap.ker (Φ e (Dv D.α) - algebraMap T T' (s (D.τ j D.α)) • (1 : Module.End T' V'))) p =
      Module.rankAtStalk (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T V)))
        (p.comap (algebraMap T T')) := by
  obtain ⟨q, hq0, hq1⟩ := Adm.LagrangeEigenspaceKernel.lagrange_poly D s Dv hs j
  have hP := Adm.LagrangeEigenspaceKernel.ker_lagrange _ _ _ hq0 hq1
  have hP' := Adm.LagrangeEigenspaceKernel.ker_lagrange (Φ e (Dv D.α)) (algebraMap T T' (s (D.τ j D.α))) (q.map (algebraMap T T'))
    (by rw [← Polynomial.map_X (algebraMap T T'), ← Polynomial.map_C, ← Polynomial.map_sub, ← Polynomial.map_mul, ← conjBC_aeval, hq0,
      map_zero])
    (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hq1, map_one])
  rw [hP'.2, ← conjBC_aeval, ← range_idem (hP.1.map (Φ e)), ← map_one (algebraMap T T'),
    _root_.UnitaryShimuraModels.Obj.rank_base_change e _ 1 0 (by simp) (idem_rel hP.1) p, range_idem hP.1, ← hP.2]

end EigenspaceRankBaseChange
theorem kottwitzCondition_baseChange₃ (D : Dat k) (φ : T →+* T') {X : AbS T D.g} {X' : AbS T' D.g} {gA : X'.A ⟶ X.A}
    {ι : D.O →+* End X} {ι' : D.O →+* End X'} (hb : IsBC φ X X' gA)
    (hι : ∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b)))
    (s : NumberField.RingOfIntegers k →+* T) (hs : IsUnit (s D.dis)) (hK : KottwitzCondition₃ D s X ι) :
    KottwitzCondition₃ D (φ.comp s) X' ι' := by
  obtain ⟨d, Dv, hD, hR⟩ := hK
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds T' D.g X'
  let _ := φ.toAlgebra
  obtain ⟨e, he⟩ := lieBC_holds T T' D.g X X' gA hb d d'
  refine ⟨d', (Φ e).comp Dv, fun b => isDifferential_baseChange hb d d' e he (hι b) _ (hD b), fun j p => ?_⟩
  exact (EigenspaceRankBaseChange.rank_eigenspace_baseChange₃ D e s Dv hs j p).trans (hR j _)

end PELObjectBaseChange
end SG

end
end
section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbelianSchemeBaseChangeExists HomBaseChange RosatiCompatiblePullback SymmetricPullback)
theorem objectBaseChange_of_pullback₂ (hS : SymmetricPullback) (hR : RosatiCompatiblePullback) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) : ObjectBaseChangeCompatibility := by
  intro k _ _ D T T' _ _ φ
  exact ⟨fun i u => PELObjectBaseChange.exists_nObj_baseChange hS hR bh D i φ u, fun t u => PELObjectBaseChange.exists_pObj_baseChange hS hR bc bh D φ t u,
    fun X X' gA ι ι' hb hι => ⟨fun s hs hK => PELObjectBaseChange.kottwitzCondition_baseChange₃ D φ hb hι s hs hK,
      fun L L' t hL hL' hi hk => Obj.kEq_of_isBC_of_lIso hb hL hL' hi hk⟩⟩
end SG

end
section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbelianSchemeBaseChangeExists HomBaseChange RosatiCompatiblePullback SymmetricPullback rosatiCompatiblePullback_holds symmetricPullback_holds)
theorem objectBaseChange_of_baseChange (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) : ObjectBaseChangeCompatibility := objectBaseChange_of_pullback₂ symmetricPullback_holds rosatiCompatiblePullback_holds bc bh
end SG

end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ExistsUniqueLieDifferential)
open AbS
namespace PELObjectBaseChange
open _root_.UnitaryShimuraModels.Obj
export _root_.UnitaryShimuraModels.Obj (isDifferential_comp_end isDifferential_id₃)
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g}
variable {O : Type} [Ring O]

variable {k : Type} [Field k] [NumberField k]
theorem kottwitz_rankAtStalk_eigenspace_eq_two (ld : ExistsUniqueLieDifferential) (D : Dat k) (s : NumberField.RingOfIntegers k →+* R) {X : AbS R D.g}
    {ι : D.O →+* End X} (hK : KottwitzCondition₃ D s X ι) (d : X.Lie) (Dv : D.O →+* Module.End R d.V)
    (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)) :
    ∀ (j : D.I) (p : PrimeSpectrum R), Module.rankAtStalk
      (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End R d.V))) p = 2 := by
  obtain ⟨d0, Dv0, hD0, hR0⟩ := hK
  obtain ⟨E, hE, -⟩ := ld R D.g D.g X X d0 d (Hom.id X)
  obtain ⟨E', hE', -⟩ := ld R D.g D.g X X d d0 (Hom.id X)
  have hcc : Hom.comp (Hom.id X) (Hom.id X) = Hom.id X := Hom.ext' (Category.comp_id _)
  have ee1 : E' ∘ₗ E = LinearMap.id := (ld R D.g D.g X X d0 d0 (Hom.id X)).unique
    (by have := isDifferential_comp_end hE hE'; rwa [hcc] at this) (isDifferential_id₃ d0)
  have ee2 : E ∘ₗ E' = LinearMap.id := (ld R D.g D.g X X d d (Hom.id X)).unique
    (by have := isDifferential_comp_end hE' hE; rwa [hcc] at this) (isDifferential_id₃ d)
  have e1 : ∀ w, E' (E w) = w := fun w => LinearMap.congr_fun ee1 w
  have e2 : ∀ v, E (E' v) = v := fun v => LinearMap.congr_fun ee2 v
  have hc : ∀ b w, E (Dv0 b w) = Dv b (E w) := fun b w => LinearMap.congr_fun
    ((ld R D.g D.g X X d0 d (End.h (ι b))).unique
      (by have := isDifferential_comp_end (hD0 b) hE; rwa [show Hom.comp (Hom.id X) (End.h (ι b)) = End.h (ι b) from
        Hom.ext' (Category.comp_id _)] at this)
      (by have := isDifferential_comp_end hE (hD b); rwa [show Hom.comp (End.h (ι b)) (Hom.id X) = End.h (ι b) from
        Hom.ext' (Category.id_comp _)] at this)) w
  have hc' : ∀ b v, E' (Dv b v) = Dv0 b (E' v) := fun b v => by rw [← e2 v, ← hc, e1, e1]
  intro j p
  have hker : ∀ v, v ∈ LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End R d.V)) ↔
      E' v ∈ LinearMap.ker (Dv0 D.α - s (D.τ j D.α) • (1 : Module.End R d0.V)) := fun v => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    rw [← hc', ← map_smul]
    exact ⟨fun h => by rw [h], fun h => by rw [← e2 (Dv _ v), h, e2]⟩
  refine Eq.trans ?_ (hR0 j p)
  refine congrFun (Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofLinear
    (E'.restrict fun v hv => (hker v).1 hv) (E.restrict fun w hw => (hker (E w)).2 (by rwa [e1]))
    ?_ ?_)) p
  · ext w; simp [LinearMap.restrict_apply, e1]
  · ext v; simp [LinearMap.restrict_apply, e2]

end PELObjectBaseChange
end SG

end
end
end MiddleDegreeVanishing
