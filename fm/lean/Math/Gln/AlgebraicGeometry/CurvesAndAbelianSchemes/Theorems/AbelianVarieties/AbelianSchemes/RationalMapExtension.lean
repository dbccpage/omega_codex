import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.CohenMacaulayOfDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.IrreducibleComponentOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegular
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.KrullKernelGeneratorsCodimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.KrullCohenMacaulayDimensionFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.KrullDepthEqDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalMaps.KrullIndeterminacyCodimensionOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalMaps.DomainValuationRingStalk
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1600000

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian"

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc mul_one one mul_natural inv one_mul inv_mul_cancel mul"
namespace WeilExtField
namespace DOM
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

scoped instance isDomain_sections_spec (k : Type u) [Field k] :
    IsDomain Γ(Spec (CommRingCat.of k), ⊤) :=
  MulEquiv.isDomain k (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv

scoped instance isIntegrallyClosed_sections_spec (k : Type u) [Field k] :
    IsIntegrallyClosed Γ(Spec (CommRingCat.of k), ⊤) :=
  IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm

theorem isReduced_of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k)) [Smooth g] : IsReduced X := by
  haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    haveI := (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk g x).1
    infer_instance
  exact isReduced_of_isReduced_stalk _

theorem eq_on_inf_of_eq_on_dense {P A B : Scheme.{u}} (sP : P ⟶ B) (f : A ⟶ B) [IsSeparated f]
    [IsReduced P]
    (W₁ W₂ : P.Opens) (g₁ : ↑W₁ ⟶ A) (g₂ : ↑W₂ ⟶ A)
    (hg₁ : g₁ ≫ f = W₁.ι ≫ sP) (hg₂ : g₂ ≫ f = W₂.ι ≫ sP)
    (W₀ : P.Opens) (h₀ : W₀ ≤ W₁ ⊓ W₂)
    (hdense : ((W₁ ⊓ W₂ : P.Opens) : Set P) ⊆ closure (W₀ : Set P))
    (hagree : P.homOfLE (h₀.trans inf_le_left) ≫ g₁ = P.homOfLE (h₀.trans inf_le_right) ≫ g₂) :
    P.homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ g₁ = P.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) ≫ g₂ := by
  haveI : IsReduced (↑(W₁ ⊓ W₂) : Scheme.{u}) := isReduced_of_isOpenImmersion (W₁ ⊓ W₂).ι
  haveI : IsDominant (P.homOfLE h₀) := by
    rw [isDominant_iff]
    have hrange : Set.range (P.homOfLE h₀).base = (Subtype.val : ↥(W₁ ⊓ W₂) → P) ⁻¹' (W₀ : Set P) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        show ((P.homOfLE h₀).base x).1 ∈ (W₀ : Set P)
        rw [Scheme.homOfLE_apply]
        exact x.2
      · intro hy
        refine ⟨⟨y.1, hy⟩, ?_⟩
        apply Subtype.ext
        rw [Scheme.homOfLE_apply]
    intro y
    rw [hrange]
    have hcl : (Subtype.val ⁻¹' closure (W₀ : Set P) : Set ↥(W₁ ⊓ W₂)) =
        closure (Subtype.val ⁻¹' (W₀ : Set P)) :=
      (IsOpen.isOpenMap_subtype_val (W₁ ⊓ W₂).2).preimage_closure_eq_closure_preimage
        continuous_subtype_val _
    have hy : y ∈ closure (Subtype.val ⁻¹' (W₀ : Set P) : Set ↥(W₁ ⊓ W₂)) := by
      rw [← hcl]; exact hdense y.2
    exact hy
  have hfg : (P.homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ g₁) ≫ f =
      (P.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) ≫ g₂) ≫ f := by
    rw [Category.assoc, hg₁, Category.assoc, hg₂, ← Category.assoc, Scheme.homOfLE_ι, ← Category.assoc,
      Scheme.homOfLE_ι]
  refine ext_of_isDominant_of_isSeparated f hfg (P.homOfLE h₀) ?_
  rw [← Category.assoc, Scheme.homOfLE_homOfLE, ← Category.assoc, Scheme.homOfLE_homOfLE]
  exact hagree

theorem pullback_fst_comp_eq_of_eq_on_inf {P A : Scheme.{u}} (U U' Z : P.Opens) (eU : U ≤ Z) (eU' : U' ≤ Z)
    (gU : ↑U ⟶ A) (gU' : ↑U' ⟶ A)
    (hUU' : P.homOfLE (inf_le_left : U ⊓ U' ≤ U) ≫ gU = P.homOfLE (inf_le_right : U ⊓ U' ≤ U') ≫ gU') :
    pullback.fst (P.homOfLE eU) (P.homOfLE eU') ≫ gU = pullback.snd (P.homOfLE eU) (P.homOfLE eU') ≫ gU' := by
  set i := P.homOfLE eU
  set i' := P.homOfLE eU'
  have hcond : pullback.fst i i' ≫ U.ι = pullback.snd i i' ≫ U'.ι := by
    rw [← Scheme.homOfLE_ι P eU, ← Category.assoc, pullback.condition, Category.assoc, Scheme.homOfLE_ι]
  have hrange : Set.range (pullback.fst i i' ≫ U.ι).base ⊆ Set.range (U ⊓ U').ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [SetLike.mem_coe, TopologicalSpace.Opens.mem_inf]
    constructor
    · rw [Scheme.Hom.comp_apply]; exact ((pullback.fst i i').base z).2
    · rw [hcond, Scheme.Hom.comp_apply]; exact ((pullback.snd i i').base z).2
  let ℓ := IsOpenImmersion.lift (U ⊓ U').ι (pullback.fst i i' ≫ U.ι) hrange
  have hℓ : ℓ ≫ (U ⊓ U').ι = pullback.fst i i' ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
  have h1 : ℓ ≫ P.homOfLE (inf_le_left : U ⊓ U' ≤ U) = pullback.fst i i' := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, hℓ]
  have h2 : ℓ ≫ P.homOfLE (inf_le_right : U ⊓ U' ≤ U') = pullback.snd i i' := by
    rw [← cancel_mono U'.ι, Category.assoc, Scheme.homOfLE_ι, hℓ, hcond]
  rw [← h1, ← h2, Category.assoc, Category.assoc, hUU']

theorem exists_glue_of_eq_on_dense {P A B : Scheme.{u}} (sP : P ⟶ B) (f : A ⟶ B) [IsSeparated f]
    [IsReduced P]
    (W₁ W₂ : P.Opens) (g₁ : ↑W₁ ⟶ A) (g₂ : ↑W₂ ⟶ A)
    (hg₁ : g₁ ≫ f = W₁.ι ≫ sP) (hg₂ : g₂ ≫ f = W₂.ι ≫ sP)
    (W₀ : P.Opens) (h₀ : W₀ ≤ W₁ ⊓ W₂)
    (hdense : ((W₁ ⊓ W₂ : P.Opens) : Set P) ⊆ closure (W₀ : Set P))
    (hagree : P.homOfLE (h₀.trans inf_le_left) ≫ g₁ = P.homOfLE (h₀.trans inf_le_right) ≫ g₂) :
    ∃ g : ↑(W₁ ⊔ W₂) ⟶ A, P.homOfLE le_sup_left ≫ g = g₁ ∧ P.homOfLE le_sup_right ≫ g = g₂ := by
  have hinf := eq_on_inf_of_eq_on_dense sP f W₁ W₂ g₁ g₂ hg₁ hg₂ W₀ h₀ hdense hagree
  have h₀' : W₀ ≤ W₂ ⊓ W₁ := h₀.trans (le_of_eq (inf_comm W₁ W₂))
  have hdense' : ((W₂ ⊓ W₁ : P.Opens) : Set P) ⊆ closure (W₀ : Set P) := by
    rw [inf_comm]; exact hdense
  have hinf' := eq_on_inf_of_eq_on_dense sP f W₂ W₁ g₂ g₁ hg₂ hg₁ W₀ h₀' hdense' hagree.symm

  have hle : ∀ b : Bool, cond b W₁ W₂ ≤ W₁ ⊔ W₂ := by
    intro b; cases b
    · exact le_sup_right
    · exact le_sup_left
  let 𝒰 : (↑(W₁ ⊔ W₂) : Scheme.{u}).OpenCover :=
    Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool (fun b => (↑(cond b W₁ W₂) : Scheme.{u}))
      (fun b => P.homOfLE (hle b))
      (by
        rintro ⟨q, hq⟩
        rcases TopologicalSpace.Opens.mem_sup.mp hq with h | h
        · exact ⟨true, ⟨q, h⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩
        · exact ⟨false, ⟨q, h⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩)
      (fun b => inferInstance)
  let fs : ∀ b : Bool, (↑(cond b W₁ W₂) : Scheme.{u}) ⟶ A := fun b =>
    match b with
    | true => g₁
    | false => g₂
  have key : ∀ (b b' : Bool),
      pullback.fst (P.homOfLE (hle b)) (P.homOfLE (hle b')) ≫ fs b =
        pullback.snd (P.homOfLE (hle b)) (P.homOfLE (hle b')) ≫ fs b' := by
    intro b b'
    cases b <;> cases b'
    · exact pullback_fst_comp_eq_of_eq_on_inf W₂ W₂ _ _ _ g₂ g₂ rfl
    · exact pullback_fst_comp_eq_of_eq_on_inf W₂ W₁ _ _ _ g₂ g₁ hinf'
    · exact pullback_fst_comp_eq_of_eq_on_inf W₁ W₂ _ _ _ g₁ g₂ hinf
    · exact pullback_fst_comp_eq_of_eq_on_inf W₁ W₁ _ _ _ g₁ g₁ rfl
  refine ⟨Scheme.Cover.glueMorphisms 𝒰 fs key, ?_, ?_⟩
  · exact Scheme.Cover.ι_glueMorphisms 𝒰 fs key true
  · exact Scheme.Cover.ι_glueMorphisms 𝒰 fs key false

theorem inv_natural {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (G.inv t x) = G.inv t' (schemeHomOverComp ψ hψ x) := by
  set y := schemeHomOverComp ψ hψ x
  set z := schemeHomOverComp ψ hψ (G.inv t x)
  have h : G.mul t' z y = G.one t' := by
    simp only [y, z, ← G.mul_natural, G.inv_mul_cancel, G.one_natural]
  calc z = G.mul t' z (G.one t') := (G.mul_one t' z).symm
    _ = G.mul t' z (G.mul t' y (G.inv t' y)) := by rw [G.mul_inv_cancel]
    _ = G.mul t' (G.mul t' z y) (G.inv t' y) := by rw [G.mul_assoc]
    _ = G.inv t' y := by rw [h, G.one_mul]

section Main
variable {R : Type u} [CommRing R] {T : Scheme.{u}}

def prodOpen (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) : (pullback t t).Opens :=
  (pullback.fst t t) ⁻¹ᵁ V ⊓ (pullback.snd t t) ⁻¹ᵁ V

theorem mem_prodOpen_iff (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) (p : ↑(pullback t t)) :
    p ∈ prodOpen t V ↔ (pullback.fst t t).base p ∈ V ∧ (pullback.snd t t).base p ∈ V := Iff.rfl

def prFst (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) : (prodOpen t V).toScheme ⟶ V.toScheme :=
  (pullback t t).homOfLE inf_le_left ≫ (pullback.fst t t ∣_ V)

def prSnd (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) : (prodOpen t V).toScheme ⟶ V.toScheme :=
  (pullback t t).homOfLE inf_le_right ≫ (pullback.snd t t ∣_ V)

theorem bD_ι (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) :
    prFst t V ≫ V.ι = (prodOpen t V).ι ≫ pullback.fst t t := by
  rw [prFst, Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]

theorem prSnd_comp_inclusion (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) :
    prSnd t V ≫ V.ι = (prodOpen t V).ι ≫ pullback.snd t t := by
  rw [prSnd, Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]

variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

def pt₁ (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f) :
    SchemeHomOver ((prodOpen t V).ι ≫ pullback.fst t t ≫ t) f :=
  ⟨prFst t V ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, bD_ι, Category.assoc]⟩

def pt₂ (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f) :
    SchemeHomOver ((prodOpen t V).ι ≫ pullback.fst t t ≫ t) f :=
  ⟨prSnd t V ≫ v.1, by
    rw [Category.assoc, v.2, ← Category.assoc, prSnd_comp_inclusion, Category.assoc, ← pullback.condition]⟩

def diffMap (G : RelativeGroupLaw R f) (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens)
    (v : SchemeHomOver (V.ι ≫ t) f) : SchemeHomOver ((prodOpen t V).ι ≫ pullback.fst t t ≫ t) f :=
  G.mul _ (pt₁ t V v) (G.inv _ (pt₂ t V v))

theorem recovery_core (G : RelativeGroupLaw R f) (t : T ⟶ Spec (CommRingCat.of R)) (V : T.Opens)
    (v : SchemeHomOver (V.ι ≫ t) f)
    {S : Scheme.{u}} (g : S ⟶ Spec (CommRingCat.of R)) (x y z : SchemeHomOver g f)
    (a' : S ⟶ (prodOpen t V).toScheme) (b c : S ⟶ V.toScheme)
    (hg : g = a' ≫ (prodOpen t V).ι ≫ pullback.fst t t ≫ t)
    (hx : x.1 = a' ≫ (diffMap G t V v).1) (hy : y.1 = c ≫ v.1) (hz : z.1 = b ≫ v.1)
    (hb : a' ≫ prFst t V = b) (hc : a' ≫ prSnd t V = c) :
    G.mul g x y = z := by
  subst hg
  have ex : x = schemeHomOverComp a' rfl (diffMap G t V v) := Subtype.ext (by rw [schemeHomOverComp_coe, hx])
  have ey : y = schemeHomOverComp a' rfl (pt₂ t V v) := Subtype.ext (by
    rw [schemeHomOverComp_coe, hy]; show c ≫ v.1 = a' ≫ prSnd t V ≫ v.1; rw [← Category.assoc, hc])
  have ez : z = schemeHomOverComp a' rfl (pt₁ t V v) := Subtype.ext (by
    rw [schemeHomOverComp_coe, hz]; show b ≫ v.1 = a' ≫ prFst t V ≫ v.1; rw [← Category.assoc, hb])
  rw [ex, ey, ez]
  unfold diffMap
  rw [G.mul_natural, inv_natural, G.mul_assoc, G.inv_mul_cancel, G.mul_one]

end Main

section Main2
variable {k : Type u} [Field k] {T : Scheme.{u}}

theorem dense_prodOpen (t : T ⟶ Spec (CommRingCat.of k)) [UniversallyOpen t] (V : T.Opens)
    (hV : Dense (V : Set T)) :
    Dense ((prodOpen t V : (pullback t t).Opens) : Set ↑(pullback t t)) := by
  have h1 : IsOpenMap (pullback.fst t t).base := Scheme.Hom.isOpenMap (pullback.fst t t)
  have h2 : IsOpenMap (pullback.snd t t).base := Scheme.Hom.isOpenMap (pullback.snd t t)
  exact (hV.preimage h1).inter_of_isOpen_left (hV.preimage h2) ((pullback.fst t t) ⁻¹ᵁ V).2

theorem isReduced_pullback (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t] : IsReduced (pullback t t) :=
  isReduced_of_smooth k (pullback.fst t t ≫ t)

variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}

omit [Field k] in
theorem isSeparated_of_isSeparated_over [CommRing k] (f : A ⟶ Spec (CommRingCat.of k)) [IsSeparated f] :
    A.IsSeparated := by
  constructor
  rw [← terminal.comp_from f]
  infer_instance

omit [Field k] in
theorem mem_opens_of_base {X : Scheme.{u}} (U : X.Opens) (y : ↑U) : U.ι.base y ∈ U := by
  have h : U.ι.base y ∈ Set.range U.ι.base := ⟨y, rfl⟩
  rwa [Scheme.Opens.range_ι] at h

theorem main (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V → p ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 =
          (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
          a' ≫ d'.1 = a ≫ d.1) := by
  haveI : IsReduced (pullback t t) := isReduced_pullback t
  haveI : A.IsSeparated := isSeparated_of_isSeparated_over f
  letI : (pullback t t).Over (Spec (CommRingCat.of k)) := ⟨pullback.fst t t ≫ t⟩
  letI : A.Over (Spec (CommRingCat.of k)) := ⟨f⟩
  have hDd : Dense ((prodOpen t V : (pullback t t).Opens) : Set ↑(pullback t t)) := dense_prodOpen t V hV
  let pΦ : (pullback t t).PartialMap A := ⟨prodOpen t V, hDd, (diffMap G t V v).1⟩
  have hpΦ : pΦ.IsOver (Spec (CommRingCat.of k)) := by
    rw [Scheme.PartialMap.isOver_iff, Scheme.PartialMap.compHom_hom]
    exact (diffMap G t V v).2
  let u := pΦ.toRationalMap
  haveI hu : u.IsOver (Spec (CommRingCat.of k)) := ⟨⟨pΦ, hpΦ, rfl⟩⟩
  let dW := u.toPartialMap
  have hdWover : dW.IsOver (Spec (CommRingCat.of k)) :=
    Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp
      (by rw [Scheme.RationalMap.toRationalMap_toPartialMap]; exact hu)
  have hdW : dW.hom ≫ f = dW.domain.ι ≫ pullback.fst t t ≫ t := by
    have h := Scheme.PartialMap.isOver_iff.mp hdWover
    rwa [Scheme.PartialMap.compHom_hom] at h
  have hDW : prodOpen t V ≤ u.domain := pΦ.le_domain_toRationalMap
  have hres : (pullback t t).homOfLE hDW ≫ dW.hom = (diffMap G t V v).1 := by
    have h := Scheme.PartialMap.toPartialMap_toRationalMap_restrict pΦ
    rwa [Scheme.PartialMap.restrict_hom] at h
  refine ⟨u.domain, ⟨dW.hom, hdW⟩, ?_, ?_, ?_⟩
  ·
    intro p h1 h2
    exact hDW (show p ∈ prodOpen t V from ⟨h1, h2⟩)
  ·
    intro S a b c hb hc
    have hrange : Set.range (a ≫ u.domain.ι).base ⊆ Set.range (prodOpen t V).ι.base := by
      rintro _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι]
      show (a ≫ u.domain.ι).base s ∈ prodOpen t V
      rw [mem_prodOpen_iff]
      constructor
      · have e : (pullback.fst t t).base (u.domain.ι.base (a.base s)) = V.ι.base (b.base s) := by
          have e0 := congrArg (fun k => k.base s) hb
          simpa using e0
        show (pullback.fst t t).base (u.domain.ι.base (a.base s)) ∈ V
        rw [e]; exact mem_opens_of_base V _
      · have e : (pullback.snd t t).base (u.domain.ι.base (a.base s)) = V.ι.base (c.base s) := by
          have e0 := congrArg (fun k => k.base s) hc
          simpa using e0
        show (pullback.snd t t).base (u.domain.ι.base (a.base s)) ∈ V
        rw [e]; exact mem_opens_of_base V _
    let a' := IsOpenImmersion.lift (prodOpen t V).ι (a ≫ u.domain.ι) hrange
    have ha' : a' ≫ (prodOpen t V).ι = a ≫ u.domain.ι := IsOpenImmersion.lift_fac _ _ _
    have haa : a' ≫ (pullback t t).homOfLE hDW = a := by
      rw [← cancel_mono u.domain.ι, Category.assoc, Scheme.homOfLE_ι, ha']
    refine recovery_core G t V v _ _ _ _ a' b c ?_ ?_ rfl rfl ?_ ?_
    · rw [← Category.assoc a', ha', Category.assoc]
    · show a ≫ dW.hom = a' ≫ (diffMap G t V v).1
      rw [← hres, ← Category.assoc, haa]
    · rw [← cancel_mono V.ι, Category.assoc, bD_ι, ← Category.assoc, ha', Category.assoc]
      exact hb
    · rw [← cancel_mono V.ι, Category.assoc, prSnd_comp_inclusion, ← Category.assoc, ha', Category.assoc]
      exact hc
  ·
    intro W' d' W₀ h₀ hcl hagree
    have hdense' : ((u.domain ⊓ W' : (pullback t t).Opens) : Set ↑(pullback t t)) ⊆ closure (W₀ : Set _) :=
      fun p hp => hcl hp.2
    obtain ⟨g, hg₁, hg₂⟩ := exists_glue_of_eq_on_dense
      (pullback.fst t t ≫ t) f u.domain W' dW.hom d'.1 hdW d'.2 W₀ h₀ hdense' hagree

    have hDsup : prodOpen t V ≤ u.domain ⊔ W' := hDW.trans le_sup_left
    let q : (pullback t t).PartialMap A := ⟨u.domain ⊔ W', hDd.mono (fun p hp => hDsup hp), g⟩
    have hq : q.toRationalMap = u := by
      rw [show u = pΦ.toRationalMap from rfl, Scheme.PartialMap.toRationalMap_eq_iff]
      refine ⟨prodOpen t V, hDd, hDsup, le_rfl, ?_⟩
      rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom]
      show (pullback t t).homOfLE hDsup ≫ g = (pullback t t).homOfLE le_rfl ≫ (diffMap G t V v).1
      rw [← hres, ← hg₁]
      simp only [← Category.assoc, Scheme.homOfLE_homOfLE]
    have hle : u.domain ⊔ W' ≤ u.domain := by
      have h := q.le_domain_toRationalMap
      rwa [hq] at h
    refine ⟨le_sup_right.trans hle, ?_⟩
    intro S a' a haa'
    have e : a' ≫ (pullback t t).homOfLE (le_sup_right : W' ≤ u.domain ⊔ W') =
        a ≫ (pullback t t).homOfLE (le_sup_left : u.domain ≤ u.domain ⊔ W') := by
      rw [← cancel_mono (u.domain ⊔ W').ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc, Scheme.homOfLE_ι]
      exact haa'
    show a' ≫ d'.1 = a ≫ dW.hom
    rw [← hg₂, ← hg₁, ← Category.assoc, e, Category.assoc]

end Main2

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DOM
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DOM"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DOM"

theorem solution
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V → p ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 =
          (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
          a' ≫ d'.1 = a ≫ d.1) :=
  GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DOM.main G t V hV v
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V → p ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 = (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι → a' ≫ d'.1 = a ≫ d.1) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1600000

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian"

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "RelativeGroupLaw RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc mul_one one mk inv mul exists_isGreatest_opens_difference_extension_of_dense"
namespace WeilExtField
namespace DiagonalKrullDimension
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"
open IsLocalRing

theorem exists_nat_of_add_natCast_eq {x : WithBot ℕ∞} {k n : ℕ} (h : x + (k : WithBot ℕ∞) = n) :
    ∃ d : ℕ, x = d ∧ d + k = n := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h (by simp)
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) + (k : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := h
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, WithBot.coe_eq_coe] at h'
      simp at h'
    | coe d => exact ⟨d, rfl, by exact_mod_cast h⟩

theorem exists_nat_ringKrullDim_of_le {S : Type u} [CommRing S] [Nontrivial S] {n : ℕ}
    (h : ringKrullDim S ≤ n) : ∃ d : ℕ, ringKrullDim S = d := by
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim S := ringKrullDim_nonneg_of_nontrivial
  generalize hx : ringKrullDim S = x at h h0
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := h
      rw [WithBot.coe_le_coe] at h'
      simp at h'
    | coe d => exact ⟨d, rfl⟩

theorem height_add_le_of_strictChain {S : Type u} [CommRing S] [IsNoetherianRing S] {n : ℕ}
    (Q : Fin (n + 1) → Ideal S) (hQ : ∀ i, (Q i).IsPrime) (hlt : ∀ j : Fin n, Q j.castSucc < Q j.succ)
    (i : Fin (n + 1)) : (Q 0).height + (i : ℕ) ≤ (Q i).height := by
  refine Fin.induction (by simp) (fun j ih => ?_) i
  haveI := hQ j.castSucc
  have hh := Ideal.height_strict_mono_of_isPrime (hlt j)
  calc (Q 0).height + ((j.succ : Fin (n + 1)) : ℕ)
      = (Q 0).height + (j.castSucc : ℕ) + 1 := by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_assoc]
    _ ≤ (Q j.castSucc).height + 1 := add_le_add ih le_rfl
    _ ≤ (Q j.succ).height := Order.add_one_le_of_lt hh

theorem exists_isPrime_map_le_height_le_one
    {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsLocalRing A] [IsNoetherianRing B] [IsLocalRing B]
    (φ : A →+* B) (hφ : Function.Surjective φ) [IsLocalHom φ] (nA nB : ℕ)
    (_hA : ringKrullDim A = nA) (hB : ringKrullDim B = nB)
    (hCM : ∀ 𝔔 : Ideal A, 𝔔.IsPrime → ringKrullDim (A ⧸ 𝔔) + 𝔔.height = nA)
    (hRS : ((RingHom.ker φ).spanFinrank : WithBot ℕ∞) + nB = nA)
    (p : Ideal A) [hpP : p.IsPrime] (hp : p.height ≤ 1) :
    ∃ P : Ideal B, P.IsPrime ∧ p.map φ ≤ P ∧ P.height ≤ 1 := by
  classical
  set I := RingHom.ker φ with hI
  have hIfg : I.FG := IsNoetherian.noetherian I
  set μ := I.spanFinrank with hμdef
  have hμ : μ + nB = nA := by
    have h := hRS
    exact_mod_cast h

  obtain ⟨k, hk⟩ : ∃ k : ℕ, p.height = k := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hpP.ne_top)
    exact ⟨k, hk.symm⟩
  have hk1 : k ≤ 1 := by rw [hk] at hp; exact_mod_cast hp
  obtain ⟨dAp, hdAp, hdk⟩ : ∃ d : ℕ, ringKrullDim (A ⧸ p) = d ∧ d + k = nA := by
    refine exists_nat_of_add_natCast_eq ?_
    have h := hCM p hpP
    rw [hk] at h
    exact_mod_cast h

  haveI : Nontrivial (A ⧸ p) := ⟨⟨0, 1, fun h => hpP.ne_top (Ideal.Quotient.zero_eq_one_iff.mp h)⟩⟩
  haveI : IsLocalRing (A ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  set J : Ideal (A ⧸ p) := I.map (Ideal.Quotient.mk p) with hJ
  have hJμ : J.spanFinrank ≤ μ := Ideal.spanFinrank_map_le_of_fg (Ideal.Quotient.mk p) hIfg
  have hmA : (maximalIdeal A).map (Ideal.Quotient.mk p) ≠ ⊤ := by
    rw [Ne, Ideal.map_eq_top_iff_of_ker_le (Ideal.Quotient.mk p)
      (by rw [Ideal.mk_ker]; exact le_maximalIdeal hpP.ne_top)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)]
    exact (maximalIdeal.isMaximal A).ne_top
  have hIle : I ≤ maximalIdeal A := le_maximalIdeal (RingHom.ker_ne_top φ)
  have hJne : J ≠ ⊤ := fun h => hmA (top_le_iff.mp (h ▸ Ideal.map_mono hIle))
  have hJle : J ≤ maximalIdeal (A ⧸ p) := le_maximalIdeal hJne

  have krull := Ideal.height_le_height_add_spanFinrank_of_le hJle
  have hmJ : (maximalIdeal (A ⧸ p)).map (Ideal.Quotient.mk J) ≠ ⊤ := by
    rw [Ne, Ideal.map_eq_top_iff_of_ker_le (Ideal.Quotient.mk J) (by rw [Ideal.mk_ker]; exact hJle)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)]
    exact (maximalIdeal.isMaximal (A ⧸ p)).ne_top
  have h2 : ((((maximalIdeal (A ⧸ p)).map (Ideal.Quotient.mk J)).height : ℕ∞) : WithBot ℕ∞)
      ≤ ringKrullDim ((A ⧸ p) ⧸ J) := Ideal.height_le_ringKrullDim_of_ne_top hmJ
  have h1 : (((maximalIdeal (A ⧸ p)).height : ℕ∞) : WithBot ℕ∞) = dAp := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdAp]

  set K : Ideal B := p.map φ with hK
  have hcomp : ((RingHom.quotientKerEquivOfSurjective hφ : A ⧸ I ≃+* B) : A ⧸ I →+* B).comp
      (Ideal.Quotient.mk I) = φ := by
    ext a
    show φ.kerLift (Ideal.Quotient.mk _ a) = φ a
    exact RingHom.kerLift_mk φ a
  have e2 : A ⧸ (I ⊔ p) ≃+* B ⧸ K := by
    refine (DoubleQuot.quotQuotEquivQuotSup I p).symm.trans ?_
    refine Ideal.quotientEquiv (p.map (Ideal.Quotient.mk I)) K (RingHom.quotientKerEquivOfSurjective hφ) ?_
    rw [hK, Ideal.map_map, hcomp]
  have hdimeq : ringKrullDim ((A ⧸ p) ⧸ J) = ringKrullDim (B ⧸ K) := by
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup p I), sup_comm,
      ringKrullDim_eq_of_ringEquiv e2]

  have hKle : K ≤ maximalIdeal B := by
    rw [hK, Ideal.map_le_iff_le_comap]
    exact (le_maximalIdeal hpP.ne_top).trans
      (((IsLocalRing.local_hom_TFAE φ).out 1 4).mp ‹IsLocalHom φ›)
  have hKne : K ≠ ⊤ := fun h => (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ hKle))
  haveI : Nontrivial (B ⧸ K) := ⟨⟨0, 1, fun h => hKne (Ideal.Quotient.zero_eq_one_iff.mp h)⟩⟩
  obtain ⟨dBK, hdBK⟩ : ∃ d : ℕ, ringKrullDim (B ⧸ K) = d :=
    exists_nat_ringKrullDim_of_le ((ringKrullDim_quotient_le K).trans hB.le)

  have hineq : dAp ≤ dBK + μ := by
    have h3 : ((maximalIdeal (A ⧸ p)).height : ℕ∞) ≤
        ((maximalIdeal (A ⧸ p)).map (Ideal.Quotient.mk J)).height + μ :=
      krull.trans (add_le_add le_rfl (by exact_mod_cast hJμ))
    have h3' : ((((maximalIdeal (A ⧸ p)).height : ℕ∞) : WithBot ℕ∞)) ≤
        ((((maximalIdeal (A ⧸ p)).map (Ideal.Quotient.mk J)).height : ℕ∞) : WithBot ℕ∞) + (μ : WithBot ℕ∞) := by
      exact_mod_cast h3
    rw [h1] at h3'
    have h4 : (dAp : WithBot ℕ∞) ≤ ringKrullDim ((A ⧸ p) ⧸ J) + μ := h3'.trans (add_le_add h2 le_rfl)
    rw [hdimeq, hdBK] at h4
    exact_mod_cast h4
  have hnB : nB ≤ dBK + 1 := by omega

  obtain ⟨l, hl⟩ : ∃ l : LTSeries (PrimeSpectrum (B ⧸ K)), l.length = nB - 1 := by
    refine (Order.le_krullDim_iff).mp ?_
    show (((nB - 1 : ℕ)) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ K)
    rw [hdBK]; exact_mod_cast (by omega : nB - 1 ≤ dBK)
  let Q : Fin (l.length + 1) → Ideal B := fun i => (l i).asIdeal.comap (Ideal.Quotient.mk K)
  have hQprime : ∀ i, (Q i).IsPrime := fun i => Ideal.comap_isPrime _ _
  have hKQ : ∀ i, K ≤ Q i := fun i x hx => by
    show (Ideal.Quotient.mk K) x ∈ (l i).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Submodule.zero_mem _
  have hQlt : ∀ j : Fin l.length, Q j.castSucc < Q j.succ := fun j => by
    have hs : (l j.castSucc).asIdeal < (l j.succ).asIdeal := l.step j
    refine lt_of_le_of_ne (Ideal.comap_mono hs.le) (fun h => hs.ne ?_)
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h
  have hchain := height_add_le_of_strictChain Q hQprime hQlt (Fin.last _)

  have htop : ((Q (Fin.last _)).height : ℕ∞) ≤ nB := by
    have h := Ideal.height_le_ringKrullDim_of_ne_top (hQprime (Fin.last _)).ne_top
    rw [hB] at h
    exact_mod_cast h

  obtain ⟨a, ha⟩ : ∃ a : ℕ, (Q 0).height = a := by
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top (hQprime 0).ne_top)
    exact ⟨a, ha.symm⟩
  refine ⟨Q 0, hQprime 0, hKQ 0, ?_⟩
  rw [ha] at hchain ⊢
  simp only [Fin.val_last, hl] at hchain
  have hfin : (a : ℕ∞) + ((nB - 1 : ℕ) : ℕ∞) ≤ nB := hchain.trans htop
  have : a + (nB - 1) ≤ nB := by exact_mod_cast hfin
  exact_mod_cast (by omega : a ≤ 1)

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "RelativeGroupLaw RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc mul_one one mk inv mul exists_isGreatest_opens_difference_extension_of_dense"
namespace WeilExtField
namespace DiagonalKrullDimension
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem coheight_fromSpecStalk {X : Scheme.{u}} (x : X) (p : ↥(Spec (X.presheaf.stalk x))) :
    Order.coheight ((X.fromSpecStalk x).base p) = Order.coheight p := by
  have hemb := (X.fromSpecStalk x).isEmbedding
  have hspec_iff : ∀ a b : ↥(Spec (X.presheaf.stalk x)),
      (X.fromSpecStalk x).base a ⤳ (X.fromSpecStalk x).base b ↔ a ⤳ b :=
    fun a b => hemb.specializes_iff
  have hstrict : StrictMono (α := ↥(Spec (X.presheaf.stalk x))) (X.fromSpecStalk x).base :=
    fun a b hab => ⟨(hspec_iff b a).mpr hab.1, fun hle => hab.2 ((hspec_iff a b).mp hle)⟩
  have hpx : (X.fromSpecStalk x).base p ⤳ x := by
    have hmem : (X.fromSpecStalk x).base p ∈ Set.range (X.fromSpecStalk x).base := ⟨p, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem; exact hmem
  apply le_antisymm
  · rw [Order.coheight_le_iff']
    intro l hl_head
    have hmem : ∀ j, ∃ q : ↥(Spec (X.presheaf.stalk x)),
        (X.fromSpecStalk x).base q = l.toFun j := by
      intro j
      have hle : (X.fromSpecStalk x).base p ≤ l.toFun j := hl_head ▸ LTSeries.head_le l j
      have hgen : l.toFun j ⤳ x :=
        Specializes.trans (show l.toFun j ⤳ (X.fromSpecStalk x).base p from hle) hpx
      have hmem' : l.toFun j ∈ Set.range (X.fromSpecStalk x).base := by
        rw [Scheme.range_fromSpecStalk]; exact hgen
      exact hmem'
    choose g hg using hmem
    have hgstep : ∀ j : Fin l.length, g j.castSucc < g j.succ := by
      intro j
      have hl_step := l.step j
      refine ⟨(hspec_iff _ _).mp ?_, fun hba => ?_⟩
      · rw [hg, hg]; exact hl_step.1
      · exact hl_step.2 ((hg j.succ) ▸ (hg j.castSucc) ▸ (hspec_iff _ _).mpr hba)
    set l' : LTSeries ↥(Spec (X.presheaf.stalk x)) := ⟨l.length, g, hgstep⟩ with hl'
    have hl'_head : l'.head = p :=
      hemb.injective ((hg 0).trans (hl_head ▸ rfl))
    calc (l.length : ℕ∞) = l'.length := rfl
      _ ≤ Order.coheight l'.head := Order.length_le_coheight_head
      _ = Order.coheight p := by rw [hl'_head]
  · rw [Order.coheight_le_iff']
    intro l hl_head
    have := Order.length_le_coheight_head (p := l.map (X.fromSpecStalk x).base hstrict)
    rwa [LTSeries.head_map, hl_head, LTSeries.map_length] at this

theorem ringKrullDim_stalk_fromSpecStalk {X : Scheme.{u}} (x : X) (p : ↥(Spec (X.presheaf.stalk x))) :
    ringKrullDim (X.presheaf.stalk ((X.fromSpecStalk x).base p)) = p.asIdeal.height := by
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, coheight_fromSpecStalk,
    ← AlgebraicGeometry.idealHeight_eq_coheight]

theorem exists_specializes_diagonal_of_ringKrullDim_le_one_of_quotient_add_height
    {R : Type u} [CommRing R] {T : Scheme.{u}} [IsLocallyNoetherian T]
    (t : T ⟶ Spec (CommRingCat.of R)) [IsLocallyNoetherian (pullback t t)] (y : T)
    (nA : ℕ) (hA : ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) = nA)
    (hCM : ∀ 𝔔 : Ideal ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)), 𝔔.IsPrime →
      ringKrullDim (((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) ⧸ 𝔔) + 𝔔.height = nA)
    (hRS : ((RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank : WithBot ℕ∞)
        + ringKrullDim (T.presheaf.stalk y)
      = ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)))
    (η : ↑(pullback t t)) (hη : η ⤳ (pullback.diagonal t).base y)
    (hdim : ringKrullDim ((pullback t t).presheaf.stalk η) ≤ 1) :
    ∃ ξ : T, ξ ⤳ y ∧ ringKrullDim (T.presheaf.stalk ξ) ≤ 1 ∧ η ⤳ (pullback.diagonal t).base ξ := by
  classical
  haveI : IsNoetherianRing ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) := inferInstance
  haveI : IsNoetherianRing (T.presheaf.stalk y) := inferInstance
  haveI : IsLocalHom ((pullback.diagonal t).stalkMap y).hom := inferInstance
  have hφ : Function.Surjective ((pullback.diagonal t).stalkMap y).hom :=
    (pullback.diagonal t).stalkMap_surjective y

  obtain ⟨nB, hB, hμ⟩ : ∃ nB : ℕ, ringKrullDim (T.presheaf.stalk y) = nB ∧
      nB + (RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank = nA := by
    refine exists_nat_of_add_natCast_eq ?_
    rw [add_comm, hRS, hA]
  have hRS' : ((RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank : WithBot ℕ∞) + nB = nA := by
    exact_mod_cast (show (RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank + nB = nA by omega)

  obtain ⟨p, hp⟩ : ∃ p : ↥(Spec ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y))),
      ((pullback t t).fromSpecStalk ((pullback.diagonal t).base y)).base p = η := by
    have hmem : η ∈ Set.range ((pullback t t).fromSpecStalk ((pullback.diagonal t).base y)).base := by
      rw [Scheme.range_fromSpecStalk]; exact hη
    exact hmem
  have hp_ht : p.asIdeal.height ≤ 1 := by
    have h := ringKrullDim_stalk_fromSpecStalk ((pullback.diagonal t).base y) p
    rw [hp] at h
    have h' : (p.asIdeal.height : WithBot ℕ∞) ≤ 1 := h ▸ hdim
    exact_mod_cast h'

  obtain ⟨P, hPprime, hPle, hPht⟩ := exists_isPrime_map_le_height_le_one
    ((pullback.diagonal t).stalkMap y).hom hφ nA nB hA hB hCM hRS' p.asIdeal hp_ht

  let qP : ↥(Spec (T.presheaf.stalk y)) := ⟨P, hPprime⟩
  refine ⟨(T.fromSpecStalk y).base qP, ?_, ?_, ?_⟩
  · have hmem : (T.fromSpecStalk y).base qP ∈ Set.range (T.fromSpecStalk y).base := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem; exact hmem
  · rw [ringKrullDim_stalk_fromSpecStalk y qP]
    exact_mod_cast hPht
  · have hnat : (pullback.diagonal t).base ((T.fromSpecStalk y).base qP) =
        ((pullback t t).fromSpecStalk ((pullback.diagonal t).base y)).base
          ((Spec.map ((pullback.diagonal t).stalkMap y)).base qP) := by
      have key := congrArg (fun k => (Scheme.Hom.toLRSHom k).base qP)
        (Scheme.SpecMap_stalkMap_fromSpecStalk (pullback.diagonal t) (x := y))
      exact key.symm
    rw [hnat, ← hp]
    refine ((pullback t t).fromSpecStalk ((pullback.diagonal t).base y)).isEmbedding.specializes_iff.mpr ?_
    refine (PrimeSpectrum.le_iff_specializes _ _).mp ?_
    show p.asIdeal ≤ ((Spec.map ((pullback.diagonal t).stalkMap y)).base qP).asIdeal
    exact Ideal.map_le_iff_le_comap.mp hPle

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "RelativeGroupLaw RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc mul_one one mk inv mul exists_isGreatest_opens_difference_extension_of_dense"
namespace WeilExtField
namespace DiagonalKrullDimension
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

scoped instance isDomain_sections_spec (k : Type u) [Field k] :
    IsDomain Γ(Spec (CommRingCat.of k), ⊤) :=
  MulEquiv.isDomain k (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv

scoped instance isIntegrallyClosed_sections_spec (k : Type u) [Field k] :
    IsIntegrallyClosed Γ(Spec (CommRingCat.of k), ⊤) :=
  IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm

theorem isDomain_and_isIntegrallyClosed_stalk_of_field (k : Type u) [Field k] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k)) [Smooth g] (x : X) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) :=
  AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk g x

theorem isReduced_of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k)) [Smooth g] : IsReduced X := by
  haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    haveI := (isDomain_and_isIntegrallyClosed_stalk_of_field k g x).1
    infer_instance
  exact isReduced_of_isReduced_stalk _

theorem exists_specializes_ringKrullDim_stalk_le_one {X : Scheme.{u}} (x : X) :
    ∃ ξ : X, ξ ⤳ x ∧ ringKrullDim (X.presheaf.stalk ξ) ≤ 1 := by
  have hZ : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hZc : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  let ξ := hZ.genericPoint
  have hξ : IsGenericPoint ξ (irreducibleComponent x) := hZ.isGenericPoint_genericPoint hZc
  refine ⟨ξ, hξ.specializes mem_irreducibleComponent, ?_⟩
  have hmax : IsMax ξ := by
    intro b hb

    have hbξ : b ⤳ ξ := hb
    have hsub : irreducibleComponent x ⊆ closure {b} := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hbξ)) isClosed_closure
    have heq : closure {b} = irreducibleComponent x :=
      eq_irreducibleComponent (isIrreducible_singleton.closure).isPreirreducible hsub
    show ξ ⤳ b
    rw [specializes_iff_mem_closure, hξ.def, ← heq]
    exact subset_closure (Set.mem_singleton b)
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hmax]
  exact_mod_cast zero_le_one

theorem dense_of_forall_ringKrullDim_le_one {X : Scheme.{u}} (V : X.Opens)
    (hV : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ V) : Dense (V : Set X) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hx⟩
  obtain ⟨ξ, hξx, hξ⟩ := exists_specializes_ringKrullDim_stalk_le_one x
  exact ⟨ξ, hξx.mem_open hO hx, hV ξ hξ⟩

theorem dense_inf_preimage_of_dense {R : Type u} [CommRing R] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) [UniversallyOpen t] (V : T.Opens) (hV : Dense (V : Set T)) :
    Dense ((((pullback.fst t t) ⁻¹ᵁ V ⊓ (pullback.snd t t) ⁻¹ᵁ V : (pullback t t).Opens)) : Set ↑(pullback t t)) := by
  have h1 : Dense (((pullback.fst t t) ⁻¹ᵁ V : (pullback t t).Opens) : Set ↑(pullback t t)) :=
    hV.preimage (Scheme.Hom.isOpenMap (pullback.fst t t))
  have h2 : Dense (((pullback.snd t t) ⁻¹ᵁ V : (pullback t t).Opens) : Set ↑(pullback t t)) :=
    hV.preimage (Scheme.Hom.isOpenMap (pullback.snd t t))
  rw [TopologicalSpace.Opens.coe_inf]
  exact h1.inter_of_isOpen_left h2 ((pullback.fst t t) ⁻¹ᵁ V).2

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian"

noncomputable section
namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "RelativeGroupLaw RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc mul_one one mk inv mul exists_isGreatest_opens_difference_extension_of_dense"
namespace WeilExtField
namespace C3
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"
p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian TopologicalSpace Topology"

variable {k : Type u} [Field k] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}

theorem eq_one_of_mul_eq (G : RelativeGroupLaw k f) {S : Scheme.{u}}
    (g : S ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver g f) (h : G.mul g x y = y) : x = G.one g := by
  calc x = G.mul g x (G.one g) := (G.mul_one g x).symm
    _ = G.mul g x (G.mul g y (G.inv g y)) := by rw [G.mul_inv_cancel]
    _ = G.mul g (G.mul g x y) (G.inv g y) := by rw [G.mul_assoc]
    _ = G.one g := by rw [h, G.mul_inv_cancel]

omit [Field k] in

theorem isDominant_homOfLE_inf {X : Scheme.{u}} (U V : X.Opens) (hV : Dense (V : Set X)) :
    IsDominant (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) := by
  rw [isDominant_iff]
  have hrange : Set.range (X.homOfLE (inf_le_left : U ⊓ V ≤ U)).base =
      (Subtype.val : ↥U → X) ⁻¹' ((U ⊓ V : X.Opens) : Set X) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      show ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).base x).1 ∈ ((U ⊓ V : X.Opens) : Set X)
      rw [Scheme.homOfLE_apply]
      exact x.2
    · intro hy
      refine ⟨⟨y.1, hy⟩, ?_⟩
      apply Subtype.ext
      rw [Scheme.homOfLE_apply]
  intro y
  rw [hrange]
  have hcl : (Subtype.val ⁻¹' closure ((U ⊓ V : X.Opens) : Set X) : Set ↥U) =
      closure (Subtype.val ⁻¹' ((U ⊓ V : X.Opens) : Set X)) :=
    (IsOpen.isOpenMap_subtype_val U.2).preimage_closure_eq_closure_preimage continuous_subtype_val _
  have hy : y ∈ closure (Subtype.val ⁻¹' ((U ⊓ V : X.Opens) : Set X) : Set ↥U) := by
    rw [← hcl]
    show y.1 ∈ closure ((U : Set X) ∩ (V : Set X))
    exact hV.open_subset_closure_inter U.2 y.2
  exact hy

theorem diagonal_restrict_comp_eq_unit (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T)) (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hrec : ∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) :
    (pullback.diagonal t ∣_ W) ≫ d.1 =
      ((pullback.diagonal t) ⁻¹ᵁ W).ι ≫ t ≫ (G.one (𝟙 (Spec (CommRingCat.of k)))).1 := by
  haveI : IsReduced T := GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.isReduced_of_smooth k t
  set U : T.Opens := (pullback.diagonal t) ⁻¹ᵁ W with hU
  haveI : IsReduced (U : Scheme.{u}) := isReduced_of_isOpenImmersion U.ι
  set e := G.one (𝟙 (Spec (CommRingCat.of k))) with he
  have hΔfst : (pullback.diagonal t ∣_ W) ≫ W.ι ≫ pullback.fst t t = U.ι := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, pullback.diagonal_fst, Category.comp_id]
  have hΔsnd : (pullback.diagonal t ∣_ W) ≫ W.ι ≫ pullback.snd t t = U.ι := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have hL : ((pullback.diagonal t ∣_ W) ≫ d.1) ≫ f = U.ι ≫ t := by
    rw [Category.assoc, d.2]
    simp only [← Category.assoc]
    rw [Category.assoc (pullback.diagonal t ∣_ W), hΔfst]
  have hR : (U.ι ≫ t ≫ e.1) ≫ f = U.ι ≫ t := by
    rw [Category.assoc, Category.assoc, e.2, Category.comp_id]
  haveI := isDominant_homOfLE_inf U V hV
  refine ext_of_isDominant_of_isSeparated f (hL.trans hR.symm) (T.homOfLE (inf_le_left : U ⊓ V ≤ U)) ?_

  set a : (U ⊓ V).toScheme ⟶ W.toScheme := T.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ (pullback.diagonal t ∣_ W)
    with ha
  set b : (U ⊓ V).toScheme ⟶ V.toScheme := T.homOfLE (inf_le_right : U ⊓ V ≤ V) with hb0
  have hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι := by
    rw [ha, Category.assoc, hΔfst, Scheme.homOfLE_ι, hb0, Scheme.homOfLE_ι]
  have hc : a ≫ W.ι ≫ pullback.snd t t = b ≫ V.ι := by
    rw [ha, Category.assoc, hΔsnd, Scheme.homOfLE_ι, hb0, Scheme.homOfLE_ι]
  have key := hrec _ a b b hb hc
  have hone := eq_one_of_mul_eq G _ _ _ key
  have h1 : a ≫ d.1 = (a ≫ W.ι ≫ pullback.fst t t ≫ t) ≫ e.1 := by
    have h2 := congrArg Subtype.val hone
    rw [← G.one_natural (𝟙 (Spec (CommRingCat.of k))) (a ≫ W.ι ≫ pullback.fst t t ≫ t)
      (a ≫ W.ι ≫ pullback.fst t t ≫ t) (Category.comp_id _)] at h2
    exact h2
  calc T.homOfLE _ ≫ (pullback.diagonal t ∣_ W) ≫ d.1 = a ≫ d.1 := by rw [ha, Category.assoc]
    _ = (a ≫ W.ι ≫ pullback.fst t t ≫ t) ≫ e.1 := h1
    _ = T.homOfLE _ ≫ U.ι ≫ t ≫ e.1 := by
        rw [ha]
        simp only [Category.assoc]
        rw [reassoc_of% hΔfst]

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.C3
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian Topology"

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "RelativeGroupLaw RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc mul_one one mk inv mul exists_isGreatest_opens_difference_extension_of_dense"
namespace WeilExtField
namespace C3b
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

theorem exists_rationalMap_component_affine
    {k : Type u} [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV1 : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hVV : ∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V → p ∈ W)
    (hrec : ∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)
    (hmax : ∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 = (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι → a' ≫ d'.1 = a ≫ d.1)
    (y : T) (P₀ : (pullback t t).Opens) [IrreducibleSpace (P₀ : Scheme.{u})]
    (hyP₀ : (pullback.diagonal t).base y ∈ P₀)
    (H : A.Opens) (hHe : ∀ s : ↥(Spec (CommRingCat.of k)), (G.one (𝟙 (Spec (CommRingCat.of k)))).1.base s ∈ H) :
    ∃ u : (P₀ : Scheme.{u}) ⤏ (H : Scheme.{u}),
      (∀ p : ↥P₀, p ∈ u.domain → P₀.ι.base p ∈ W) ∧
      (∀ ξ : T, ξ ∈ V → ξ ⤳ y →
        ∃ hξ : (pullback.diagonal t).base ξ ∈ P₀, (⟨(pullback.diagonal t).base ξ, hξ⟩ : ↥P₀) ∈ u.domain) := by
  classical

  haveI : IsReduced (pullback t t) :=
    GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.isReduced_of_smooth k (pullback.fst t t ≫ t)
  have hV : Dense (V : Set T) :=
    GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.dense_of_forall_ringKrullDim_le_one V hV1

  have hC3a := GoodReductionJacobian.RelativeGroupLaw.WeilExtField.C3.diagonal_restrict_comp_eq_unit
    G t V hV v W d hrec
  have hdΔ : ∀ (θ : T) (hθ : (pullback.diagonal t).base θ ∈ W),
      d.1.base ⟨(pullback.diagonal t).base θ, hθ⟩ ∈ H := by
    intro θ hθ
    have hθ' : θ ∈ (pullback.diagonal t) ⁻¹ᵁ W := by rw [Scheme.Hom.mem_preimage]; exact hθ
    have e1 := congrArg (fun φ => φ.base ⟨θ, hθ'⟩) hC3a
    simp only [Scheme.Hom.comp_apply] at e1
    have e2 : (pullback.diagonal t ∣_ W).base ⟨θ, hθ'⟩ = ⟨(pullback.diagonal t).base θ, hθ⟩ :=
      Subtype.ext (morphismRestrict_base_coe _ _ _)
    rw [e2] at e1
    rw [e1]
    exact hHe _

  have key : ∀ θ : T, θ ∈ V → θ ⤳ y →
      (pullback.diagonal t).base θ ∈ P₀ ∧ (pullback.diagonal t).base θ ∈ W := by
    intro θ hθV hθy
    refine ⟨(hθy.map (Scheme.Hom.continuous (pullback.diagonal t))).mem_open P₀.2 hyP₀, hVV _ ?_ ?_⟩
    · rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]; exact hθV
    · rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]; exact hθV

  obtain ⟨θ₀, hθ₀y, hθ₀dim⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.exists_specializes_ringKrullDim_stalk_le_one y
  have hθ₀V : θ₀ ∈ V := hV1 θ₀ hθ₀dim

  let WH : (pullback t t).Opens := W.ι ''ᵁ (d.1 ⁻¹ᵁ H)
  have hWH_le : WH ≤ W := by
    rintro q ⟨w, -, rfl⟩; exact w.2
  let U₀ : (P₀ : Scheme.{u}).Opens := P₀.ι ⁻¹ᵁ WH
  have hrange1 : Set.range (U₀.ι ≫ P₀.ι).base ⊆ Set.range W.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hWH_le ((Scheme.Hom.mem_preimage _).mp z.2)
  let ℓ := IsOpenImmersion.lift W.ι (U₀.ι ≫ P₀.ι) hrange1
  have hℓ : ℓ ≫ W.ι = U₀.ι ≫ P₀.ι := IsOpenImmersion.lift_fac _ _ _
  have hℓmem : ∀ z : ↥U₀, ℓ.base z ∈ d.1 ⁻¹ᵁ H := by
    intro z
    have hz : P₀.ι.base (U₀.ι.base z) ∈ WH := (Scheme.Hom.mem_preimage _).mp z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = ℓ.base z := by
      apply W.ι.isOpenEmbedding.injective
      refine hwz.trans ?_
      show P₀.ι.base (U₀.ι.base z) = W.ι.base (ℓ.base z)
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hℓ]
    rw [← this]; exact hw
  have hrange2 : Set.range (ℓ ≫ d.1).base ⊆ Set.range H.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (Scheme.Hom.mem_preimage _).mp (hℓmem z)
  let rep : (U₀ : Scheme.{u}) ⟶ (H : Scheme.{u}) := IsOpenImmersion.lift H.ι (ℓ ≫ d.1) hrange2
  have hrep : rep ≫ H.ι = ℓ ≫ d.1 := IsOpenImmersion.lift_fac _ _ _

  have hΔU₀ : ∀ (θ : T) (hθV : θ ∈ V) (hθy : θ ⤳ y),
      (⟨(pullback.diagonal t).base θ, (key θ hθV hθy).1⟩ : ↥P₀) ∈ U₀ := by
    intro θ hθV hθy
    show P₀.ι.base _ ∈ WH
    exact ⟨⟨(pullback.diagonal t).base θ, (key θ hθV hθy).2⟩,
      (Scheme.Hom.mem_preimage _).mpr (hdΔ θ (key θ hθV hθy).2), rfl⟩
  have hU₀dense : Dense (SetLike.coe U₀) :=
    IsOpen.dense U₀.2 ⟨⟨(pullback.diagonal t).base θ₀, (key θ₀ hθ₀V hθ₀y).1⟩, hΔU₀ θ₀ hθ₀V hθ₀y⟩
  let g₀ : (P₀ : Scheme.{u}).PartialMap (H : Scheme.{u}) := ⟨U₀, hU₀dense, rep⟩
  refine ⟨g₀.toRationalMap, ?_, ?_⟩
  ·
    intro p hp
    obtain ⟨g, hpg, hgeq⟩ := Scheme.RationalMap.mem_domain.mp hp
    rw [Scheme.PartialMap.toRationalMap_eq_iff] at hgeq
    obtain ⟨W₀, hW₀d, hW₀g, hW₀g₀, hagree⟩ := hgeq
    rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom] at hagree
    change (P₀ : Scheme.{u}).homOfLE hW₀g ≫ g.hom = (P₀ : Scheme.{u}).homOfLE hW₀g₀ ≫ rep at hagree

    haveI : IsDominant ((P₀ : Scheme.{u}).homOfLE hW₀g) := by
      rw [isDominant_iff]
      have hrange : Set.range ((P₀ : Scheme.{u}).homOfLE hW₀g).base =
          (Subtype.val : ↥g.domain → ↥P₀) ⁻¹' (SetLike.coe W₀) := by
        ext q; constructor
        · rintro ⟨x, rfl⟩
          show (((P₀ : Scheme.{u}).homOfLE hW₀g).base x).1 ∈ (SetLike.coe W₀)
          rw [Scheme.homOfLE_apply]; exact x.2
        · intro hq; refine ⟨⟨q.1, hq⟩, Subtype.ext ?_⟩; rw [Scheme.homOfLE_apply]
      intro q
      rw [hrange]
      have hcl : (Subtype.val ⁻¹' closure (SetLike.coe W₀) : Set ↥g.domain) =
          closure (Subtype.val ⁻¹' (SetLike.coe W₀)) :=
        (IsOpen.isOpenMap_subtype_val g.domain.2).preimage_closure_eq_closure_preimage continuous_subtype_val _
      have hq : q ∈ closure (Subtype.val ⁻¹' (SetLike.coe W₀) : Set ↥g.domain) := by
        rw [← hcl]; exact hW₀d q.1
      exact hq
    have hℓR : ℓ ≫ d.1 ≫ f = U₀.ι ≫ P₀.ι ≫ pullback.fst t t ≫ t := by
      rw [d.2, ← Category.assoc, hℓ, Category.assoc]
    have hgover : g.hom ≫ H.ι ≫ f = g.domain.ι ≫ P₀.ι ≫ pullback.fst t t ≫ t := by
      refine ext_of_isDominant_of_isSeparated (terminal.from _) (terminal.hom_ext _ _)
        ((P₀ : Scheme.{u}).homOfLE hW₀g) ?_
      rw [← Category.assoc, hagree, Category.assoc, ← Category.assoc rep, hrep, Category.assoc, hℓR,
        ← Category.assoc, Scheme.homOfLE_ι, ← Category.assoc ((P₀ : Scheme.{u}).homOfLE hW₀g), Scheme.homOfLE_ι]

    let W' : (pullback t t).Opens := P₀.ι ''ᵁ g.domain
    let iso := Scheme.Hom.isoImage P₀.ι g.domain
    let d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f :=
      ⟨iso.inv ≫ g.hom ≫ H.ι, by
        rw [Category.assoc, Category.assoc, hgover, ← Category.assoc iso.inv,
          ← Category.assoc (iso.inv ≫ g.domain.ι), Category.assoc iso.inv, Scheme.Hom.isoImage_inv_ι]⟩
    let W₀' : (pullback t t).Opens := P₀.ι ''ᵁ W₀
    have hW₀'W : W₀' ≤ W := by
      rintro _ ⟨q, hq, rfl⟩
      exact hWH_le ((Scheme.Hom.mem_preimage _).mp (hW₀g₀ hq))
    have hW₀'W' : W₀' ≤ W' := by
      rintro _ ⟨q, hq, rfl⟩; exact ⟨q, hW₀g hq, rfl⟩
    have h₀ : W₀' ≤ W ⊓ W' := le_inf hW₀'W hW₀'W'
    have hdense' : ((W' : (pullback t t).Opens) : Set ↑(pullback t t)) ⊆ closure (W₀' : Set ↑(pullback t t)) := by
      rintro _ ⟨q, -, rfl⟩
      have hq : q ∈ closure (SetLike.coe W₀) := hW₀d q
      have := image_closure_subset_closure_image (Scheme.Hom.continuous P₀.ι) ⟨q, hq, rfl⟩
      rwa [← Scheme.Hom.coe_image] at this
    have hagree' : (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 =
        (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.1 := by
      let j := Scheme.Hom.isoImage P₀.ι W₀
      rw [← cancel_epi j.hom]

      have hL : j.hom ≫ (pullback t t).homOfLE (h₀.trans inf_le_left) = (P₀ : Scheme.{u}).homOfLE hW₀g₀ ≫ ℓ := by
        rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι, Category.assoc, hℓ,
          ← Category.assoc, Scheme.homOfLE_ι]

      have hR : j.hom ≫ (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ iso.inv =
          (P₀ : Scheme.{u}).homOfLE hW₀g := by
        rw [← cancel_mono (g.domain.ι ≫ P₀.ι), Category.assoc, Category.assoc, Scheme.Hom.isoImage_inv_ι,
          Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι, ← Category.assoc, Scheme.homOfLE_ι]
      rw [← Category.assoc, hL, Category.assoc, ← hrep, ← Category.assoc, ← hagree, Category.assoc]
      show _ = j.hom ≫ (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ iso.inv ≫ g.hom ≫ H.ι
      rw [← Category.assoc j.hom, ← Category.assoc (j.hom ≫ _), Category.assoc j.hom, hR]
    obtain ⟨hW'W, -⟩ := hmax W' d' W₀' h₀ hdense' hagree'
    exact hW'W ⟨p, hpg, rfl⟩
  ·
    intro ξ hξV hξy
    exact ⟨(key ξ hξV hξy).1, g₀.le_domain_toRationalMap (hΔU₀ ξ hξV hξy)⟩

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.C3b
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "RelativeGroupLaw RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc mul_one one mk inv mul exists_isGreatest_opens_difference_extension_of_dense"
namespace WeilExtField
namespace DiagonalKrullDimension
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

theorem exists_nat_ringKrullDim_eq_of_isRegularLocalRing (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    ∃ n : ℕ, ringKrullDim A = n :=
  ⟨(maximalIdeal A).spanFinrank, (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm⟩

theorem isCohenMacaulayOfDim_of_isRegularLocalRing (A : Type u) [CommRing A] [IsRegularLocalRing A]
    (n : ℕ) (hA : ringKrullDim A = n) : IsCohenMacaulayOfDim A n := by
  haveI : IsNoetherianRing A := inferInstance
  refine ⟨hA, ?_⟩
  have h := IsRegularLocalRing.depth_self_eq_ringKrullDim A
  rw [hA] at h
  have h' : ((Module.depth A A : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := by
    rw [h, WithBot.coe_natCast]
  exact WithBot.coe_injective h'

theorem ringKrullDim_quotient_add_height_of_isRegularLocalRing (A : Type u) [CommRing A] [IsRegularLocalRing A]
    (n : ℕ) (hA : ringKrullDim A = n) :
    ∀ 𝔔 : Ideal A, 𝔔.IsPrime → ringKrullDim (A ⧸ 𝔔) + 𝔔.height = n := by
  intro 𝔔 h𝔔
  haveI : IsNoetherianRing A := inferInstance
  exact IsLocalRing.IsCohenMacaulayOfDim.ringKrullDim_quotient_add_height
    (isCohenMacaulayOfDim_of_isRegularLocalRing A n hA) 𝔔

theorem krull_transfer_inputs
    (k : Type u) [Field k]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t] (y : T) :
    ∃ nA : ℕ, ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) = nA ∧
      (∀ 𝔔 : Ideal ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)), 𝔔.IsPrime →
        ringKrullDim (((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) ⧸ 𝔔) + 𝔔.height = nA) ∧
      ((RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank : WithBot ℕ∞)
          + ringKrullDim (T.presheaf.stalk y)
        = ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) := by
  haveI hregP : IsRegularLocalRing ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) :=
    AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := pullback.fst t t ≫ t) _
  haveI hregT : IsRegularLocalRing (T.presheaf.stalk y) :=
    AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := t) y
  obtain ⟨nA, hA⟩ := exists_nat_ringKrullDim_eq_of_isRegularLocalRing
    ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y))
  refine ⟨nA, hA, ringKrullDim_quotient_add_height_of_isRegularLocalRing _ nA hA, ?_⟩
  exact IsRegularLocalRing.spanFinrank_ker_add_ringKrullDim_eq ((pullback.diagonal t).stalkMap y).hom
    ((pullback.diagonal t).stalkMap_surjective y)

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "RelativeGroupLaw RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc mul_one one mk inv mul exists_isGreatest_opens_difference_extension_of_dense"
namespace WeilExtField
namespace DiagonalKrullDimension
namespace B
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem isIntegral_and_isLocallyNoetherian_and_isIntegrallyClosed_of_isIrreducible
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : IsIrreducible (U : Set X)) :
    IsIntegral (U : Scheme.{u}) ∧ IsLocallyNoetherian (U : Scheme.{u}) ∧
      ∀ p : ↥U, IsIntegrallyClosed ((U : Scheme.{u}).presheaf.stalk p) := by
  haveI : IsReduced X := by
    haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x =>
      haveI := (hX x).1
      inferInstance
    exact isReduced_of_isReduced_stalk X
  haveI : IrreducibleSpace (U : Scheme.{u}) := Subtype.irreducibleSpace hU
  refine ⟨(isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨‹_›, inferInstance⟩, inferInstance, ?_⟩
  intro p
  haveI := (hX p.1).2
  exact IsIntegrallyClosed.of_equiv (U.stalkIso p).symm.commRingCatIsoToRingEquiv

theorem exists_isAffineOpen_forall_mem_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}} (e : Spec (CommRingCat.of R) ⟶ A) :
    ∃ H : A.Opens, IsAffineOpen H ∧ ∀ s : ↥(Spec (CommRingCat.of R)), e.base s ∈ H := by
  obtain ⟨_, ⟨H, hH, rfl⟩, hxH, -⟩ := A.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (e.base (IsLocalRing.closedPoint R))) isOpen_univ
  exact ⟨H, hH, fun s =>
    ((IsLocalRing.specializes_closedPoint s).map e.base.hom.continuous).mem_open H.2 hxH⟩

theorem specializes_ι_of_specializes {X : Scheme.{u}} (U : X.Opens) {a b : ↥U} (h : a ⤳ b) :
    U.ι.base a ⤳ U.ι.base b :=
  h.map U.ι.base.hom.continuous

theorem specializes_of_specializes_ι {X : Scheme.{u}} (U : X.Opens) {a b : ↥U} (h : U.ι.base a ⤳ U.ι.base b) :
    a ⤳ b :=
  U.ι.isOpenEmbedding.isInducing.specializes_iff.mp h

theorem ringKrullDim_stalk_ι {X : Scheme.{u}} (U : X.Opens) (a : ↥U) :
    ringKrullDim (X.presheaf.stalk (U.ι.base a)) = ringKrullDim ((U : Scheme.{u}).presheaf.stalk a) :=
  ringKrullDim_eq_of_ringEquiv (U.stalkIso a).symm.commRingCatIsoToRingEquiv

theorem ι_base_apply_mk {X : Scheme.{u}} (U : X.Opens) (x : X) (hx : x ∈ U) : U.ι.base ⟨x, hx⟩ = x :=
  rfl

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.B
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "RelativeGroupLaw RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc mul_one one mk inv mul exists_isGreatest_opens_difference_extension_of_dense"
namespace WeilExtField
namespace DiagonalKrullDimension
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian Topology"

theorem exists_open_containing_diagonal
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV1 : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) := by
  classical
  have hV : Dense (V : Set T) := dense_of_forall_ringKrullDim_le_one V hV1

  obtain ⟨W, d, hVV, hrec, hmax⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense k G t V hV v
  refine ⟨W, d, ?_, hrec⟩
  intro y
  by_contra hy

  set q : ↑(pullback t t) := (pullback.diagonal t).base y with hq_def

  haveI hTln : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  haveI hPln : IsLocallyNoetherian (pullback t t) := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst t t ≫ t)

  have hPn : ∀ p : ↑(pullback t t), IsDomain ((pullback t t).presheaf.stalk p) ∧
      IsIntegrallyClosed ((pullback t t).presheaf.stalk p) := fun p =>
    isDomain_and_isIntegrallyClosed_stalk_of_field k (pullback.fst t t ≫ t) p

  obtain ⟨hP₀open, -⟩ :=
    AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk (X := pullback t t) (fun p => (hPn p).1) q
  set P₀ : (pullback t t).Opens := ⟨irreducibleComponent q, hP₀open⟩ with hP₀_def
  have hqP₀ : q ∈ P₀ := mem_irreducibleComponent

  obtain ⟨hP₀int, hP₀ln, hP₀n⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.B.isIntegral_and_isLocallyNoetherian_and_isIntegrallyClosed_of_isIrreducible
      hPn P₀ (isIrreducible_irreducibleComponent (x := q))
  haveI : IsIntegral (P₀ : Scheme.{u}) := hP₀int
  haveI : IsLocallyNoetherian (P₀ : Scheme.{u}) := hP₀ln

  obtain ⟨H, hAffineLeaf, hHe⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.B.exists_isAffineOpen_forall_mem_of_isLocalRing
      (G.one (𝟙 (Spec (CommRingCat.of k)))).1
  haveI : IsAffine (H : Scheme.{u}) := hAffineLeaf

  obtain ⟨u, exists_huD_le_W, hu_diag⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.WeilExtField.C3b.exists_rationalMap_component_affine
      G t V hV1 v W d hVV hrec hmax y P₀ hqP₀ H hHe
  have hq_dom : (⟨q, hqP₀⟩ : ↥P₀) ∉ u.domain := by
    intro h
    have h' := exists_huD_le_W _ h
    rw [GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.B.ι_base_apply_mk] at h'
    exact hy h'

  obtain ⟨z, hz_dom, hzq, hz_dim⟩ :=
    AlgebraicGeometry.Scheme.RationalMap.exists_specializes_ringKrullDim_le_one_of_not_mem_domain
      hP₀n u ⟨q, hqP₀⟩ hq_dom

  have hηq : P₀.ι.base z ⤳ q := by
    have h := GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.B.specializes_ι_of_specializes P₀ hzq
    rwa [GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.B.ι_base_apply_mk] at h
  have hη_dim : ringKrullDim ((pullback t t).presheaf.stalk (P₀.ι.base z)) ≤ 1 := by
    rw [GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.B.ringKrullDim_stalk_ι]; exact hz_dim

  obtain ⟨nA, hA, hCM, hRS⟩ := krull_transfer_inputs k t y
  obtain ⟨ξ, hξy, hξ_dim, hzξ⟩ :=
    exists_specializes_diagonal_of_ringKrullDim_le_one_of_quotient_add_height t y nA hA hCM hRS
      (P₀.ι.base z) hηq hη_dim

  have hξV : ξ ∈ V := hV1 ξ hξ_dim

  obtain ⟨hξP₀, hξ_dom⟩ := hu_diag ξ hξV hξy
  refine hz_dom ?_
  have hzξ' : z ⤳ (⟨(pullback.diagonal t).base ξ, hξP₀⟩ : ↥P₀) := by
    refine GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.B.specializes_of_specializes_ι P₀ ?_
    rw [GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.B.ι_base_apply_mk]
    exact hzξ
  exact hzξ'.mem_open u.domain.2 hξ_dom

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension"

theorem solution
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) :=
  GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DiagonalKrullDimension.exists_open_containing_diagonal k G t V hV v
end S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1600000

universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian"

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "one mul_natural mul"
namespace WeilExtField
namespace DESC
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

section Setup

variable {R : Type u} [CommRing R]
  {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f)
  (t : T ⟶ Spec (CommRingCat.of R))
  (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f)
  (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)

def Zop : (pullback t t).Opens := W ⊓ (pullback.snd t t) ⁻¹ᵁ V

theorem Zop_le_W : Zop t V W ≤ W := inf_le_left

theorem Zop_le_snd : Zop t V W ≤ (pullback.snd t t) ⁻¹ᵁ V := inf_le_right

def pZ : ((Zop t V W : (pullback t t).Opens) : Scheme.{u}) ⟶ T := (Zop t V W).ι ≫ pullback.fst t t

theorem overlapProj_def : pZ t V W = (Zop t V W).ι ≫ pullback.fst t t := rfl

def aZ : ((Zop t V W : (pullback t t).Opens) : Scheme.{u}) ⟶ (W : Scheme.{u}) :=
  (pullback t t).homOfLE (Zop_le_W t V W)

theorem overlapToProduct_inclusion : aZ t V W ≫ W.ι = (Zop t V W).ι := Scheme.homOfLE_ι _ _

def cZ : ((Zop t V W : (pullback t t).Opens) : Scheme.{u}) ⟶ (V : Scheme.{u}) :=
  (pullback.snd t t).resLE V (Zop t V W) (Zop_le_snd t V W)

theorem overlapToSecond_inclusion : cZ t V W ≫ V.ι = (Zop t V W).ι ≫ pullback.snd t t := Scheme.Hom.resLE_comp_ι _ _

theorem overlapToProduct_fst : aZ t V W ≫ W.ι ≫ pullback.fst t t = pZ t V W := by
  rw [← Category.assoc, overlapToProduct_inclusion, pZ]

theorem overlapToProduct_snd : aZ t V W ≫ W.ι ≫ pullback.snd t t = cZ t V W ≫ V.ι := by
  rw [← Category.assoc, overlapToProduct_inclusion, overlapToSecond_inclusion]

abbrev tZ : ((Zop t V W : (pullback t t).Opens) : Scheme.{u}) ⟶ Spec (CommRingCat.of R) :=
  aZ t V W ≫ W.ι ≫ pullback.fst t t ≫ t

theorem tZ_eq : tZ t V W = pZ t V W ≫ t := by
  rw [tZ, ← overlapToProduct_fst, Category.assoc, Category.assoc]

def dZ : SchemeHomOver (tZ t V W) f := ⟨aZ t V W ≫ d.1, by rw [Category.assoc, d.2]⟩

def vZ : SchemeHomOver (tZ t V W) f :=
  ⟨cZ t V W ≫ v.1, by
    rw [Category.assoc, v.2, ← Category.assoc, ← overlapToProduct_snd, Category.assoc, Category.assoc, ← pullback.condition]⟩

def rZ : SchemeHomOver (tZ t V W) f := G.mul (tZ t V W) (dZ t V W d) (vZ t V v W)

theorem overlapExtension_base : (rZ G t V v W d).1 ≫ f = pZ t V W ≫ t := by
  rw [(rZ G t V v W d).2, tZ_eq]

theorem comp_overlapExtension_eq_of_fst
    (hd : ∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)
    {S : Scheme.{u}} (s : S ⟶ ↑(Zop t V W)) (b : S ⟶ ↑V) (hb : s ≫ pZ t V W = b ≫ V.ι) :
    s ≫ (rZ G t V v W d).1 = b ≫ v.1 := by
  have hψ : s ≫ tZ t V W = (s ≫ aZ t V W) ≫ W.ι ≫ pullback.fst t t ≫ t := (Category.assoc _ _ _).symm
  have hnat := G.mul_natural (tZ t V W) ((s ≫ aZ t V W) ≫ W.ι ≫ pullback.fst t t ≫ t) s hψ
    (dZ t V W d) (vZ t V v W)
  have hb' : (s ≫ aZ t V W) ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι := by
    rw [Category.assoc, overlapToProduct_fst, hb]
  have hc' : (s ≫ aZ t V W) ≫ W.ι ≫ pullback.snd t t = (s ≫ cZ t V W) ≫ V.ι := by
    rw [Category.assoc, overlapToProduct_snd, Category.assoc]
  have key := hd S (s ≫ aZ t V W) b (s ≫ cZ t V W) hb' hc'
  have e1 : schemeHomOverComp s hψ (dZ t V W d) =
      ⟨(s ≫ aZ t V W) ≫ d.1, by rw [Category.assoc, d.2]⟩ := by
    apply Subtype.ext
    show s ≫ (aZ t V W ≫ d.1) = (s ≫ aZ t V W) ≫ d.1
    rw [Category.assoc]
  have e2 : schemeHomOverComp s hψ (vZ t V v W) =
      ⟨(s ≫ cZ t V W) ≫ v.1, by have h__af := (congrArg (fun k => s ≫ k) (vZ t V v W).2); simp only [Category.assoc] at h__af ⊢; exact h__af⟩ := by
    apply Subtype.ext
    show s ≫ (cZ t V W ≫ v.1) = (s ≫ cZ t V W) ≫ v.1
    rw [Category.assoc]
  have h1 : s ≫ (rZ G t V v W d).1 = (schemeHomOverComp s hψ (rZ G t V v W d)).1 :=
    (schemeHomOverComp_coe s hψ _).symm
  rw [h1, rZ, hnat, e1, e2, key]

end Setup

section FieldBase

open Topology

scoped instance isDomain_sections_spec (k : Type u) [Field k] :
    IsDomain Γ(Spec (CommRingCat.of k), ⊤) :=
  MulEquiv.isDomain k (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv

scoped instance isIntegrallyClosed_sections_spec (k : Type u) [Field k] :
    IsIntegrallyClosed Γ(Spec (CommRingCat.of k), ⊤) :=
  IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm

theorem isReduced_of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k)) [Smooth g] : IsReduced X := by
  haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    haveI := (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk g x).1
    infer_instance
  exact isReduced_of_isReduced_stalk _

theorem exists_mem_specializes_of_dense (k : Type u) [Field k] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t] (V : T.Opens) (hV : Dense (V : Set T)) (x : T) :
    ∃ ξ : T, ξ ∈ V ∧ ξ ⤳ x := by
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have hZ : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hZc : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨hZo, -⟩ := AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk (X := T)
    (fun p => (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk t p).1) x
  let ξ := hZ.genericPoint
  have hξ : IsGenericPoint ξ (irreducibleComponent x) := hZ.isGenericPoint_genericPoint hZc
  obtain ⟨y, hyZ, hyV⟩ := hV.inter_open_nonempty _ hZo ⟨x, mem_irreducibleComponent⟩
  refine ⟨ξ, ?_, hξ.specializes mem_irreducibleComponent⟩
  exact (hξ.specializes hyZ).mem_open V.2 hyV

end FieldBase

section Main

variable (k : Type u) [Field k]
  {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f)
  (t : T ⟶ Spec (CommRingCat.of k))
  (V : T.Opens)
  (W : (pullback t t).Opens)

scoped instance overlapProj_smooth [Smooth t] : Smooth (pZ t V W) := by
  rw [overlapProj_def]; infer_instance

theorem overlapProj_surjective [Smooth t]
    (hV : Dense (V : Set T))
    (hW : ∀ x : T, (pullback.diagonal t).base x ∈ W) :
    Function.Surjective (pZ t V W).base := by
  intro x

  obtain ⟨ξ, hξV, hξt, hξx⟩ : ∃ ξ : T, ξ ∈ V ∧ t.base ξ = t.base x ∧ ξ ⤳ x := by
    obtain ⟨ξ, hξV, hξx⟩ := exists_mem_specializes_of_dense k t V hV x
    exact ⟨ξ, hξV, Subsingleton.elim _ _, hξx⟩

  set s₀ := t.base x with hs₀
  let ιs := t.fiberι s₀
  let πs := t.fiberToSpecResidueField s₀
  let jx : Spec (T.residueField x) ⟶ Spec ((Spec (CommRingCat.of k)).residueField s₀) :=
    Spec.map (t.residueFieldMap x)
  haveI : Flat jx := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    show (t.residueFieldMap x).hom.Flat
    unfold RingHom.Flat
    letI := (t.residueFieldMap x).hom.toAlgebra
    infer_instance
  have hnat : T.fromSpecResidueField x ≫ t = jx ≫ (Spec (CommRingCat.of k)).fromSpecResidueField s₀ :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField t x).symm
  let l : Spec (T.residueField x) ⟶ t.fiber s₀ := pullback.lift (T.fromSpecResidueField x) jx hnat
  have hl : l ≫ ιs = T.fromSpecResidueField x := pullback.lift_fst _ _ _
  have hl' : l ≫ πs = jx := pullback.lift_snd _ _ _
  let F := pullback πs jx
  let pr : F ⟶ t.fiber s₀ := pullback.fst πs jx
  have hm : (pullback.snd πs jx ≫ T.fromSpecResidueField x) ≫ t = (pr ≫ ιs) ≫ t := by
    rw [Category.assoc, hnat, ← pullback.condition_assoc, Category.assoc]
    exact (congrArg (fun k => pr ≫ k) (pullback.condition (f := t)
      (g := (Spec (CommRingCat.of k)).fromSpecResidueField s₀))).symm
  let m : F ⟶ pullback t t := pullback.lift (pullback.snd πs jx ≫ T.fromSpecResidueField x) (pr ≫ ιs) hm
  have hm1 : m ≫ pullback.fst t t = pullback.snd πs jx ≫ T.fromSpecResidueField x := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd t t = pr ≫ ιs := pullback.lift_snd _ _ _
  let σ : Spec (T.residueField x) ⟶ F := pullback.lift l (𝟙 _) (by rw [hl', Category.id_comp])
  have hσm : σ ≫ m = T.fromSpecResidueField x ≫ pullback.diagonal t := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm1, ← Category.assoc, pullback.lift_snd, Category.id_comp, Category.assoc,
        pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, hm2, ← Category.assoc, pullback.lift_fst, hl, Category.assoc,
        pullback.diagonal_snd, Category.comp_id]
  have hσpr : σ ≫ pr ≫ ιs = T.fromSpecResidueField x := by
    rw [← Category.assoc, pullback.lift_fst, hl]
  let pt : Spec (T.residueField x) := IsLocalRing.closedPoint (T.residueField x)
  have hpt : (T.fromSpecResidueField x).base pt = x := Scheme.fromSpecResidueField_apply x pt
  let φ₀ : F := σ.base pt
  have hφ₀W : m.base φ₀ ∈ W := by
    have : m.base φ₀ = (pullback.diagonal t).base x := by
      rw [← hpt, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hσm]
    rw [this]; exact hW x

  have hy₀ : ιs.base (pr.base φ₀) = x := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hσpr, hpt]
  obtain ⟨yξ, hyξ⟩ : ξ ∈ Set.range ιs.base := by
    rw [Scheme.Hom.range_fiberι]; exact hξt
  have hspec : yξ ⤳ pr.base φ₀ := by
    rw [← (IsPreimmersion.isEmbedding ιs).isInducing.specializes_iff, hyξ, hy₀]
    exact hξx

  obtain ⟨φ₁, hφ₁, hprφ₁⟩ := Flat.generalizingMap pr hspec
  have hwW : m.base φ₁ ∈ W := (hφ₁.map (Scheme.Hom.continuous m)).mem_open W.2 hφ₀W
  have hwsnd : (pullback.snd t t).base (m.base φ₁) = ξ := by
    rw [← Scheme.Hom.comp_apply, hm2, Scheme.Hom.comp_apply, hprφ₁, hyξ]
  have hwfst : (pullback.fst t t).base (m.base φ₁) = x := by
    rw [← Scheme.Hom.comp_apply, hm1, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x _
  have hwZ : m.base φ₁ ∈ Zop t V W := by
    rw [Zop, TopologicalSpace.Opens.mem_inf]
    exact ⟨hwW, by rw [Scheme.Hom.mem_preimage, hwsnd]; exact hξV⟩
  refine ⟨⟨m.base φ₁, hwZ⟩, ?_⟩
  rw [overlapProj_def, Scheme.Hom.comp_apply]
  exact hwfst

theorem isReduced_kernelPair [Smooth t] :
    IsReduced (pullback (pZ t V W) (pZ t V W)) := by
  haveI : Smooth (pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W ≫ t) := inferInstance
  exact isReduced_of_smooth k (pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W ≫ t)

theorem dense_kernelPair_fstV [Smooth t]
    (hV : Dense (V : Set T)) :
    Dense (((pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W) ⁻¹ᵁ V : (pullback (pZ t V W) (pZ t V W)).Opens) :
      Set ↥(pullback (pZ t V W) (pZ t V W))) := by
  have hopen : IsOpenMap (pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W).base :=
    Scheme.Hom.isOpenMap (pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W)
  exact hV.preimage hopen

end Main

theorem main
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 := by

  set p := pZ t V W with hp
  set r := rZ G t V v W d with hr
  have hsurj : Function.Surjective p.base := overlapProj_surjective k t V W hV hd.1
  haveI : Surjective p := ⟨hsurj⟩

  let K := pullback p p
  have hcompat : pullback.fst p p ≫ r.1 = pullback.snd p p ≫ r.1 := by
    haveI : IsReduced K := isReduced_kernelPair k t V W
    let KV : K.Opens := (pullback.fst p p ≫ p) ⁻¹ᵁ V
    haveI : IsDominant KV.ι := by
      rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
      exact dense_kernelPair_fstV k t V W hV
    have hfg : (pullback.fst p p ≫ r.1) ≫ f = (pullback.snd p p ≫ r.1) ≫ f := by
      rw [Category.assoc, Category.assoc, hr, overlapExtension_base, ← hp, pullback.condition_assoc]
    refine ext_of_isDominant_of_isSeparated f hfg KV.ι ?_
    let b : (KV : Scheme.{u}) ⟶ (V : Scheme.{u}) := (pullback.fst p p ≫ p).resLE V KV le_rfl
    have hb : b ≫ V.ι = KV.ι ≫ pullback.fst p p ≫ p := Scheme.Hom.resLE_comp_ι _ _
    have h1 : (KV.ι ≫ pullback.fst p p) ≫ r.1 = b ≫ v.1 :=
      comp_overlapExtension_eq_of_fst G t V v W d hd.2 _ b (by rw [hb, Category.assoc])
    have h2 : (KV.ι ≫ pullback.snd p p) ≫ r.1 = b ≫ v.1 :=
      comp_overlapExtension_eq_of_fst G t V v W d hd.2 _ b (by rw [hb, Category.assoc, ← pullback.condition])
    rw [← Category.assoc, ← Category.assoc, h1, h2]

  have hmem : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology.{u} T := by
    have h := (Scheme.Hom.cover.{u, 0} (P := @Flat ⊓ @LocallyOfFinitePresentation) p
      ⟨inferInstance, inferInstance⟩).mem_grothendieckTopology
    dsimp only [Scheme.Hom.cover, Precoverage.ZeroHypercover.singleton, PreZeroHypercover.singleton] at h
    rw [Sieve.ofArrows, Presieve.ofArrows_pUnit] at h
    exact h
  have hSA : Presieve.IsSheaf Scheme.fppfTopology.{u} (yoneda.obj A) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hSB : Presieve.IsSheaf Scheme.fppfTopology.{u} (yoneda.obj (Spec (CommRingCat.of k))) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hsheafA : Presieve.IsSheafFor (yoneda.obj A) (Presieve.singleton p) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact hSA _ hmem
  have hsheafB : Presieve.IsSheafFor (yoneda.obj (Spec (CommRingCat.of k))) (Presieve.singleton p) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact hSB _ hmem
  rw [Presieve.isSheafFor_singleton] at hsheafA hsheafB
  have hcompat' : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ ↑(Zop t V W)), p₁ ≫ p = p₂ ≫ p →
      (yoneda.obj A).map p₁.op r.1 = (yoneda.obj A).map p₂.op r.1 := by
    intro Z p₁ p₂ h12
    change p₁ ≫ r.1 = p₂ ≫ r.1
    rw [← pullback.lift_fst p₁ p₂ h12, Category.assoc, hcompat, ← Category.assoc, pullback.lift_snd]
  obtain ⟨φ₁, hφ₁, huniq⟩ := hsheafA r.1 hcompat'
  change p ≫ φ₁ = r.1 at hφ₁

  have hover : φ₁ ≫ f = t := by
    have hcB : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ ↑(Zop t V W)), p₁ ≫ p = p₂ ≫ p →
        (yoneda.obj (Spec (CommRingCat.of k))).map p₁.op (p ≫ t) =
          (yoneda.obj (Spec (CommRingCat.of k))).map p₂.op (p ≫ t) := by
      intro Z p₁ p₂ h12
      change p₁ ≫ p ≫ t = p₂ ≫ p ≫ t
      rw [← Category.assoc, h12, Category.assoc]
    obtain ⟨ψ, hψ, hψuniq⟩ := hsheafB (p ≫ t) hcB
    have e1 : φ₁ ≫ f = ψ := hψuniq (φ₁ ≫ f) (by
      change p ≫ φ₁ ≫ f = p ≫ t
      rw [← Category.assoc, hφ₁, hr, overlapExtension_base])
    have e2 : t = ψ := hψuniq t rfl
    rw [e1, ← e2]
  refine ⟨⟨φ₁, hover⟩, ?_⟩

  let e : (V : Scheme.{u}) ⟶ pullback t t := pullback.lift V.ι V.ι rfl
  have he : e = V.ι ≫ pullback.diagonal t := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have herange : Set.range e.base ⊆ Set.range (Zop t V W).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show e.base y ∈ Zop t V W
    rw [Zop, TopologicalSpace.Opens.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [he, Scheme.Hom.comp_apply]; exact hd.1 _
    · rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, pullback.lift_snd]; exact y.2
  let δ : (V : Scheme.{u}) ⟶ ↑(Zop t V W) := IsOpenImmersion.lift (Zop t V W).ι e herange
  have hδ : δ ≫ (Zop t V W).ι = e := IsOpenImmersion.lift_fac _ _ _
  have hδp : δ ≫ p = 𝟙 _ ≫ V.ι := by
    rw [hp, overlapProj_def, ← Category.assoc, hδ, pullback.lift_fst, Category.id_comp]
  have hrec := comp_overlapExtension_eq_of_fst G t V v W d hd.2 δ (𝟙 _) hδp
  rw [Category.id_comp] at hrec
  have hδp' : δ ≫ p = V.ι := by rw [hδp, Category.id_comp]
  show V.ι ≫ φ₁ = v.1
  calc V.ι ≫ φ₁ = (δ ≫ p) ≫ φ₁ := by rw [hδp']
    _ = δ ≫ r.1 := by rw [Category.assoc, hφ₁]
    _ = v.1 := hrec

end GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DESC
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DESC"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DESC"

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra _root_.GoodReductionJacobian _root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.GoodReductionJacobian in
theorem solution
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 :=
  GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DESC.main k G t V hV v W d hd
end S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension_of_dense
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1600000

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

universe u

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsLocallyNoetherian Scheme.PartialMap.compHom_hom Scheme.PartialMap.toPartialMap_toRationalMap_restrict Scheme.PartialMap IsProper LocallyOfFiniteType.isLocallyNoetherian Scheme.PartialMap.restrict_hom Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated UniversallyClosed QuasiCompact LocallyOfFiniteType Spec IsIntegral Scheme Smooth Scheme.PartialMap.isOver_iff isReduced_of_isReduced_stalk Scheme.RationalMap IsOpenImmersion isIntegral_iff_irreducibleSpace_and_isReduced UniversallyClosed.eq_valuativeCriterion Scheme.RationalMap.toRationalMap_toPartialMap IsReduced IsSeparated Scheme.homOfLE_ι ValuativeCriterion.Existence ValuativeCriterion Scheme.ΓSpecIso Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk Smooth.isDomain_and_isIntegrallyClosed_stalk"
namespace WeilExtField
namespace EXT
p2m_open "AlgebraicGeometry"

scoped instance isDomain_sections_spec (k : Type u) [Field k] :
    IsDomain Γ(Spec (CommRingCat.of k), ⊤) :=
  MulEquiv.isDomain k (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv

scoped instance isIntegrallyClosed_sections_spec (k : Type u) [Field k] :
    IsIntegrallyClosed Γ(Spec (CommRingCat.of k), ⊤) :=
  IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm

theorem isReduced_of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k)) [Smooth g] : IsReduced X := by
  haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    haveI := (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk g x).1
    infer_instance
  exact isReduced_of_isReduced_stalk _

theorem valuationRing_stalk_of_ringKrullDim_le_one (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of k)) [Smooth g] (x : X)
    (hx : ringKrullDim (X.presheaf.stalk x) ≤ 1) : ValuationRing (X.presheaf.stalk x) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨-, hic⟩ := AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk g x
  haveI : IsNoetherianRing (X.presheaf.stalk x) := inferInstance
  haveI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr hx
  have key := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.presheaf.stalk x)).out 4 2
  exact key.mp ⟨hic, fun P hP hP' => IsLocalRing.eq_maximalIdeal (hP'.isMaximal_of_ne_bot hP)⟩

theorem main
    {k : Type u} [Field k] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of k))
    [Smooth g] [IsSeparated g] [QuasiCompact g] [IrreducibleSpace X]
    {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (hA : AbelianSchemePropertyBundle k fA)
    {U : Scheme.{u}} (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U]
    (φ : U ⟶ A) (hφ : φ ≫ fA = u ≫ g) :
    ∃ ψ : X ⟶ A, ψ ≫ fA = g ∧ u ≫ ψ = φ := by
  classical
  obtain ⟨L⟩ := hA.hasGroupLaw
  haveI : IsProper fA := hA.proper

  haveI : IsReduced X := isReduced_of_smooth k g
  haveI : IsIntegral X := (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr ⟨‹_›, ‹_›⟩
  haveI : A.IsSeparated := ⟨by rw [← terminal.comp_from fA]; infer_instance⟩

  let U₀ : X.Opens := u.opensRange
  have hU₀ne : (U₀ : Set X).Nonempty := ⟨u.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
  have hU₀d : Dense (U₀ : Set X) := U₀.2.dense hU₀ne
  let e := u.isoOpensRange
  let φ₀ : (U₀ : Scheme.{u}) ⟶ A := e.inv ≫ φ
  have hι : e.hom ≫ U₀.ι = u := u.isoOpensRange_hom_ι
  have hι' : e.inv ≫ u = U₀.ι := u.isoOpensRange_inv_comp
  have hφ₀ : φ₀ ≫ fA = U₀.ι ≫ g := by
    show (e.inv ≫ φ) ≫ fA = U₀.ι ≫ g
    rw [Category.assoc, hφ, ← Category.assoc, hι']
  let pm : X.PartialMap A := ⟨U₀, hU₀d, φ₀⟩
  let r := pm.toRationalMap

  letI : X.Over (Spec (CommRingCat.of k)) := ⟨g⟩
  letI : A.Over (Spec (CommRingCat.of k)) := ⟨fA⟩
  have hpm : pm.IsOver (Spec (CommRingCat.of k)) := by
    rw [Scheme.PartialMap.isOver_iff, Scheme.PartialMap.compHom_hom]
    exact hφ₀
  haveI hr : r.IsOver (Spec (CommRingCat.of k)) := ⟨⟨pm, hpm, rfl⟩⟩
  let w := r.toPartialMap
  have hwover : w.IsOver (Spec (CommRingCat.of k)) :=
    Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp
      (by rw [Scheme.RationalMap.toRationalMap_toPartialMap]; exact hr)
  have hw : w.hom ≫ fA = r.domain.ι ≫ g := by
    have h := Scheme.PartialMap.isOver_iff.mp hwover
    rwa [Scheme.PartialMap.compHom_hom] at h

  have hexist : ValuativeCriterion.Existence fA := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) fA := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  have hV1 : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ r.domain := fun x hx =>
    Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk g fA hexist pm hφ₀ x
      (valuationRing_stalk_of_ringKrullDim_le_one k g x hx)

  obtain ⟨W, d, hΔ, hrec⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
      k L g r.domain hV1 ⟨w.hom, hw⟩

  obtain ⟨ψ, hψ⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension_of_dense
      k L g r.domain r.dense_domain ⟨w.hom, hw⟩ W d ⟨hΔ, hrec⟩
  refine ⟨ψ.1, ψ.2, ?_⟩

  have hUV : U₀ ≤ r.domain := pm.le_domain_toRationalMap
  have hres : X.homOfLE hUV ≫ w.hom = φ₀ := by
    have h := Scheme.PartialMap.toPartialMap_toRationalMap_restrict pm
    rwa [Scheme.PartialMap.restrict_hom] at h
  have hψ' : r.domain.ι ≫ ψ.1 = w.hom := hψ
  calc u ≫ ψ.1 = e.hom ≫ U₀.ι ≫ ψ.1 := by rw [← Category.assoc, hι]
    _ = e.hom ≫ (X.homOfLE hUV ≫ r.domain.ι) ≫ ψ.1 := by rw [Scheme.homOfLE_ι]
    _ = e.hom ≫ X.homOfLE hUV ≫ w.hom := by rw [Category.assoc, hψ']
    _ = e.hom ≫ φ₀ := by rw [hres]
    _ = φ := e.hom_inv_id_assoc φ

end AlgebraicGeometry.WeilExtField.EXT
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry.WeilExtField FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry.WeilExtField.EXT"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry.WeilExtField"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry.WeilExtField FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry.WeilExtField.EXT"

theorem solution
    {k : Type u} [Field k] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of k))
    [Smooth g] [IsSeparated g] [QuasiCompact g] [IrreducibleSpace X]
    {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (hA : AbelianSchemePropertyBundle k fA)
    {U : Scheme.{u}} (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U]
    (φ : U ⟶ A) (hφ : φ ≫ fA = u ≫ g) :
    ∃ ψ : X ⟶ A, ψ ≫ fA = g ∧ u ≫ ψ = φ :=
  AlgebraicGeometry.WeilExtField.EXT.main g hA u φ hφ
end S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle
    {k : Type u} [Field k] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of k))
    [Smooth g] [IsSeparated g] [QuasiCompact g] [IrreducibleSpace X]
    {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (hA : AbelianSchemePropertyBundle k fA)
    {U : Scheme.{u}} (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U]
    (φ : U ⟶ A) (hφ : φ ≫ fA = u ≫ g) :
    ∃ ψ : X ⟶ A, ψ ≫ fA = g ∧ u ≫ ψ = φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.solution
end
