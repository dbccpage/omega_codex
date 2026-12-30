import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
section
namespace FermatProofs.S_AlgebraicGeometry_SchemeHomOver_exists_iso_spec_of_forall_equiv_algHom

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

theorem solution
    {R : Type u} [CommRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R)) [IsAffine Y]
    (H : Type u) [CommRing H] [Algebra R H]
    (E : ∀ (T : Type u) [CommRing T] [Algebra R T],
      (H →ₐ[R] T) ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) y)
    (hE : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (a : T →ₐ[R] T') (φ : H →ₐ[R] T),
      (E T' (a.comp φ)).1 = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (E T φ).1) :
    ∃ i : Spec (CommRingCat.of H) ≅ Y,
      i.hom ≫ y = Spec.map (CommRingCat.ofHom (algebraMap R H)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : H →ₐ[R] T),
        (E T φ).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i.hom := by
  have hstar : ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : H →ₐ[R] T),
      (E T φ).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (E H (AlgHom.id R H)).1 := by
    intro T _ _ φ
    have h := hE H T φ (AlgHom.id R H)
    rwa [AlgHom.comp_id] at h

  letI : Algebra R Γ(Y, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ y.appTop).hom.toAlgebra
  have hρ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, ⊤))) = Y.isoSpec.inv ≫ y := by
    change Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ y.appTop).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      Scheme.isoSpec_inv_naturality]

  let τ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, ⊤)))) y :=
    ⟨Y.isoSpec.inv, hρ.symm⟩
  let b : H →ₐ[R] Γ(Y, ⊤) := (E Γ(Y, ⊤)).symm τ
  have hEb : E Γ(Y, ⊤) b = τ := Equiv.apply_symm_apply _ _
  have hb : Y.isoSpec.inv =
      Spec.map (CommRingCat.ofHom b.toRingHom) ≫ (E H (AlgHom.id R H)).1 := by
    have h := hstar Γ(Y, ⊤) b
    rw [hEb] at h
    exact h

  have hβα : (Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom b.toRingHom)) ≫
      (E H (AlgHom.id R H)).1 = 𝟙 Y := by
    rw [Category.assoc, ← hb, Iso.hom_inv_id]

  let c : Γ(Y, ⊤) ⟶ CommRingCat.of H := Spec.preimage ((E H (AlgHom.id R H)).1 ≫ Y.isoSpec.hom)
  have hc : Spec.map c = (E H (AlgHom.id R H)).1 ≫ Y.isoSpec.hom := Spec.map_preimage _
  have hcR : c.hom.comp (algebraMap R Γ(Y, ⊤)) = algebraMap R H := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, ⊤)) ≫ c) =
        Spec.map (CommRingCat.ofHom (algebraMap R H)) := by
      rw [Spec.map_comp, hc, hρ, Category.assoc, Iso.hom_inv_id_assoc]
      exact (E H (AlgHom.id R H)).2
    have h2 := congrArg (fun g => CommRingCat.Hom.hom g) (Spec.map_injective h1)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h2
    exact h2
  let cₐ : Γ(Y, ⊤) →ₐ[R] H :=
    { toRingHom := c.hom
      commutes' := fun r => DFunLike.congr_fun hcR r }
  have hcb : cₐ.comp b = AlgHom.id R H := by
    apply (E H).injective
    apply Subtype.ext
    rw [hE Γ(Y, ⊤) H cₐ b, hEb]
    change Spec.map (CommRingCat.ofHom c.hom) ≫ Y.isoSpec.inv = (E H (AlgHom.id R H)).1
    rw [CommRingCat.ofHom_hom, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hαβ : (E H (AlgHom.id R H)).1 ≫
      (Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom b.toRingHom)) = 𝟙 _ := by
    rw [← Category.assoc, ← hc, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id]
    ext x
    exact AlgHom.congr_fun hcb x
  refine ⟨⟨(E H (AlgHom.id R H)).1, Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom b.toRingHom),
    hαβ, hβα⟩, (E H (AlgHom.id R H)).2, ?_⟩
  intro T _ _ φ
  exact hstar T φ

end S_AlgebraicGeometry_SchemeHomOver_exists_iso_spec_of_forall_equiv_algHom
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

theorem AlgebraicGeometry.SchemeHomOver.exists_iso_spec_of_forall_equiv_algHom
    {R : Type u} [CommRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R)) [IsAffine Y]
    (H : Type u) [CommRing H] [Algebra R H]
    (E : ∀ (T : Type u) [CommRing T] [Algebra R T],
      (H →ₐ[R] T) ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) y)
    (hE : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (a : T →ₐ[R] T') (φ : H →ₐ[R] T),
      (E T' (a.comp φ)).1 = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (E T φ).1) :
    ∃ i : Spec (CommRingCat.of H) ≅ Y,
      i.hom ≫ y = Spec.map (CommRingCat.ofHom (algebraMap R H)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : H →ₐ[R] T),
        (E T φ).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i.hom := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SchemeHomOver_exists_iso_spec_of_forall_equiv_algHom.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_spec_schemeKer_of_forall_equiv_torsionSubset

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

noncomputable section

namespace TorsionKernelPoints

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}

private theorem schemeHomOverComp_idPoint {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := f)) = x :=
  Subtype.ext (Category.comp_id x.1)

private theorem nsmul_coe_eq_comp_schemeNsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} (n : ℕ) (x : SchemeHomOver t f) :
    (G.nsmul t n x).1 = x.1 ≫ G.schemeNsmul n := by
  have h : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (G.nsmul f n RelativeGroupLaw.idPoint)
      = G.nsmul t n (GoodReductionJacobian.schemeHomOverComp x.1 x.2 RelativeGroupLaw.idPoint) :=
    G.nsmul_natural f t x.1 x.2 n RelativeGroupLaw.idPoint
  rw [schemeHomOverComp_idPoint] at h
  exact (congrArg Subtype.val h).symm

private theorem one_coe_eq_comp_one (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    (G.one t).1 = t ≫ (G.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  have h : GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) (G.one (𝟙 _)) = G.one t :=
    G.one_natural (𝟙 _) t t (Category.comp_id t)
  exact (congrArg Subtype.val h).symm

private theorem schemeKer_fst_comp_f (G : RelativeGroupLaw R f) (n : ℕ) :
    (pullback.fst (G.schemeNsmul n) (G.one (𝟙 _)).1 ≫ f
        : G.schemeKer n ⟶ Spec (CommRingCat.of R))
      = pullback.snd (G.schemeNsmul n) (G.one (𝟙 _)).1 := by
  have h := congrArg (· ≫ f)
    (pullback.condition (f := G.schemeNsmul n) (g := (G.one (𝟙 _)).1))
  simp only [Category.assoc, G.schemeNsmul_over n, (G.one (𝟙 _)).2, Category.comp_id] at h
  exact h

private def torsionSubsetEquivKerPoints (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) :
    G.torsionSubset t n ≃
      SchemeHomOver t (pullback.snd (G.schemeNsmul n) (G.one (𝟙 _)).1) where
  toFun x :=
    ⟨pullback.lift x.1.1 t
        (by
          have hx : (G.nsmul t n x.1).1 = (G.one t).1 := congrArg Subtype.val x.2
          rw [nsmul_coe_eq_comp_schemeNsmul, one_coe_eq_comp_one] at hx
          exact hx),
      pullback.lift_snd _ _ _⟩
  invFun ψ :=
    ⟨⟨ψ.1 ≫ pullback.fst _ _, by rw [Category.assoc, schemeKer_fst_comp_f, ψ.2]⟩,
      show G.nsmul t n _ = G.one t from Subtype.ext (by
        have hcond := congrArg (ψ.1 ≫ ·)
          (pullback.condition (f := G.schemeNsmul n) (g := (G.one (𝟙 _)).1))
        simp only [← Category.assoc, ψ.2] at hcond
        rw [nsmul_coe_eq_comp_schemeNsmul]
        exact hcond.trans (one_coe_eq_comp_one G t).symm)⟩
  left_inv x := Subtype.ext (Subtype.ext (pullback.lift_fst _ _ _))
  right_inv ψ := Subtype.ext
    (pullback.hom_ext (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd, ψ.2]))

private theorem torsionSubsetEquivKerPoints_apply_fst (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : G.torsionSubset t n) :
    (torsionSubsetEquivKerPoints G t n x).1 ≫ pullback.fst _ _ = x.1.1 :=
  pullback.lift_fst _ _ _

private theorem torsionSubsetEquivKerPoints_natural (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (n : ℕ) (x : G.torsionSubset t n) (x' : G.torsionSubset t' n)
    (h : x'.1.1 = ψ ≫ x.1.1) :
    (torsionSubsetEquivKerPoints G t' n x').1 = ψ ≫ (torsionSubsetEquivKerPoints G t n x).1 := by
  apply pullback.hom_ext
  · rw [Category.assoc, torsionSubsetEquivKerPoints_apply_fst, torsionSubsetEquivKerPoints_apply_fst]
    exact h
  · rw [Category.assoc, (torsionSubsetEquivKerPoints G t n x).2, (torsionSubsetEquivKerPoints G t' n x').2]
    exact hψ.symm

private theorem specMap_algHom_comp_algebraMap {T T' : Type u} [CommRing T] [CommRing T'] [Algebra R T]
    [Algebra R T'] (a : T →ₐ[R] T') :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) =
      Spec.map (CommRingCat.ofHom (algebraMap R T')) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]

end TorsionKernelPoints

theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (n : ℕ) [IsAffineHom (L.schemeKerStr n)]
    (H : Type u) [CommRing H] [Algebra R H]
    (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (H →ₐ[R] T) ≃ L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n)
    (he_nat : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (a : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
      ((e T' (.toConv (a.comp φ.ofConv))).val : SchemeHomOver _ f).1 =
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (e T φ).val.1) :
    ∃ i : Spec (CommRingCat.of H) ≅ L.schemeKer n,
      i.hom ≫ L.schemeKerStr n = Spec.map (CommRingCat.ofHom (algebraMap R H)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (H →ₐ[R] T)),
        ((e T φ).val : SchemeHomOver _ f).1 =
          Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫ i.hom ≫
            pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  haveI : IsAffine (L.schemeKer n) := isAffine_of_isAffineHom (L.schemeKerStr n)
  let E : ∀ (T : Type u) [CommRing T] [Algebra R T],
      (H →ₐ[R] T) ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) (L.schemeKerStr n) :=
    fun T _ _ => ((WithConv.equiv (H →ₐ[R] T)).symm.trans (e T)).trans
      (TorsionKernelPoints.torsionSubsetEquivKerPoints L _ n)
  have hE : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (a : T →ₐ[R] T') (φ : H →ₐ[R] T),
      (E T' (a.comp φ)).1 = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (E T φ).1 :=
    fun T T' _ _ _ _ a φ =>
      TorsionKernelPoints.torsionSubsetEquivKerPoints_natural L _ _ _ (TorsionKernelPoints.specMap_algHom_comp_algebraMap a) n
        (e T (.toConv φ)) (e T' (.toConv (a.comp φ))) (he_nat T T' a (.toConv φ))
  obtain ⟨i, hi, hiE⟩ := AlgebraicGeometry.SchemeHomOver.exists_iso_spec_of_forall_equiv_algHom (L.schemeKerStr n) H E hE
  refine ⟨i, hi, ?_⟩
  intro T _ _ φ
  rw [← Category.assoc, ← hiE T φ.ofConv]
  exact (TorsionKernelPoints.torsionSubsetEquivKerPoints_apply_fst L _ n (e T φ)).symm

end

end S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_spec_schemeKer_of_forall_equiv_torsionSubset
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_iso_spec_schemeKer_of_forall_equiv_torsionSubset
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (n : ℕ) [IsAffineHom (L.schemeKerStr n)]
    (H : Type u) [CommRing H] [Algebra R H]
    (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (H →ₐ[R] T) ≃ L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n)
    (he_nat : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
      (a : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
      ((e T' (.toConv (a.comp φ.ofConv))).val : SchemeHomOver _ f).1 =
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (e T φ).val.1) :
    ∃ i : Spec (CommRingCat.of H) ≅ L.schemeKer n,
      i.hom ≫ L.schemeKerStr n = Spec.map (CommRingCat.ofHom (algebraMap R H)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (H →ₐ[R] T)),
        ((e T φ).val : SchemeHomOver _ f).1 =
          Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫ i.hom ≫
            pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_spec_schemeKer_of_forall_equiv_torsionSubset.solution
end
