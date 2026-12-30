import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianEqOnPrimePowerTorsion
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq.PrimePowerTorsionDensity
noncomputable section
namespace UnitaryShimuraModels.AbelianSchemeRigidity
open AbS

theorem tor_transport {k : Type} [Field k] {g : ℕ} (X : AbS k g) {T : SmallScheme₄} {t t' : T ⟶ Sp k} (e : t = t')
    (n : ℕ) (x : SchemeHomOver t' X.f) (hx : X.L.IsTorsionPoint t' n x) :
    X.L.nsmul t n ⟨x.1, x.2.trans e.symm⟩ = X.L.one t := by
  subst e; exact hx

theorem specMap_algebraMap_self_field (k : Type) [Field k] : spm (algebraMap k k) = 𝟙 (Sp k) := by
  rw [Algebra.algebraMap_self, spm, CommRingCat.ofHom_id, Spec.map_id]

theorem rigid_tor : ∀ (k : Type) [Field k] [IsAlgClosed k] (g g' : ℕ) (X : AbS k g) (Y : AbS k g')
    (u : Hom X Y) (l : ℕ), l.Prime → (l : k) ≠ 0 →
    (∀ (n : ℕ) (x : X.P k), l ^ n • x = 0 → Hom.app u _ x = 0) → u = 0 := by
  intro k _ _ g g' X Y u l hl hlk h
  have := X.bundle.proper
  have := X.bundle.smooth
  have := Y.bundle.proper
  have : IsReduced X.A := AlgebraicGeometry.isReduced_of_smooth_of_field X.f
  apply Hom.ext'
  refine ext_of_fromSpecResidueField_eq (Hom.m u) (Hom.m (0 : Hom X Y)) Y.f (clS (primePowerTorsionPoints X.L l))
    (dense_torsion X.L X.comm X.bundle l hl hlk) ?_ (by rw [Hom.over, Hom.over])
  rintro _ ⟨x, ⟨j, hj⟩, rfl⟩
  have hcl : IsClosed ({underlyingPoint₂ x} : Set X.A) := by
    have := isClosedImmersion_of_comp_eq_id _ _ x.2
    have h1 := x.1.isClosedEmbedding.isClosed_range
    rwa [show Set.range x.1 = {underlyingPoint₂ x} from Set.range_eq_singleton_iff.mpr
      (fun q => congrArg x.1 (Subsingleton.elim _ _))] at h1
  have e : pointOfClosedPoint X.f (underlyingPoint₂ x) hcl = x.1 :=
    congrArg Subtype.val ((pointEquivClosedPoint X.f).left_inv ⟨x.1, x.2⟩)
  have e' : X.A.fromSpecResidueField (underlyingPoint₂ x) =
      Spec.map (residueFieldIsoBase X.f (underlyingPoint₂ x) hcl).inv ≫ x.1 := by
    rw [← e]
    simp only [pointOfClosedPoint, ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id,
      Category.id_comp]
  let x' : X.P k := ⟨x.1, x.2.trans (specMap_algebraMap_self_field k).symm⟩
  have h0 : l ^ j • x' = 0 := tor_transport X (specMap_algebraMap_self_field k) (l ^ j) x hj
  have hu := congrArg Subtype.val (h j x' h0)
  have hz := congrArg Subtype.val (map_zero (Pt.res Y x'.1 x'.2))
  have hx : x.1 ≫ Hom.m u = x.1 ≫ Hom.m (0 : Hom X Y) := hu.trans hz.symm
  rw [e', Category.assoc, Category.assoc, hx]

end UnitaryShimuraModels.AbelianSchemeRigidity
