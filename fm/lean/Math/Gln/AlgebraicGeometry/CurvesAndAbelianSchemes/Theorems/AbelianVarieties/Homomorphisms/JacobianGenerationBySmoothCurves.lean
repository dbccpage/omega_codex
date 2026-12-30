import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.ClosedPointStalkDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Topology.KrullDimension.ProperClosedSubset
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.JacobsonOfFiniteType
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProper.ConnectingPointsSeparated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.GeometricPointOverClosedPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.DenseOverAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IntegralOfSmoothConnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IrreducibleOverAlgClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IntegralOfFlatUniversallyOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ConnectedOverAlgebraicallyClosed
section
namespace FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk.AlgebraicGeometry"

universe u

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsOpenImmersion.lift spread_out_of_isGermInjective' Scheme.fromSpecStalk_closedPoint IsProper Scheme.Hom IsProper.eq_valuativeCriterion Scheme.SpecMap_stalkSpecializes_fromSpecStalk ValuativeCommSq LocallyOfFiniteType Spec IsIntegral Spec.map Scheme Scheme.Opens.fromSpecStalkOfMem_ι ValuativeCommSq.mk ext_of_isDominant_of_isSeparated IsOpenImmersion ValuativeCriterion.existence IsReduced IsSeparated Scheme.Cover.mkOfCovers Scheme.Cover.glueMorphisms Scheme.Cover.ι_glueMorphisms_assoc IsDominant Scheme.Opens Scheme.Cover.ι_glueMorphisms Scheme.Cover.hom_ext ValuativeCriterion isReduced_of_isOpenImmersion IsOpenImmersion.lift_fac Scheme.Hom.comp_apply Scheme.Cover"
namespace ExtendDVR
p2m_open "AlgebraicGeometry"

variable {κ : Type u} [Field κ] {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (CommRingCat.of κ))

abbrev ηK : Spec C.functionField ⟶ C := C.fromSpecStalk (genericPoint C)

omit [IsIntegral C] in

theorem genericPoint_mem_of_isOpen [IrreducibleSpace C] {W : Set C} (hW : IsOpen W) (hne : W.Nonempty) :
    genericPoint C ∈ W :=
  ((genericPoint_spec C).mem_open_set_iff hW).mpr (by simpa using hne)

theorem ηK_base (z : Spec C.functionField) : (ηK (C := C)).base z = genericPoint C := by
  haveI : Unique (PrimeSpectrum C.functionField) := inferInstance
  have hz : z = IsLocalRing.closedPoint C.functionField :=
    Subsingleton.elim (α := PrimeSpectrum C.functionField) _ _
  rw [hz]
  exact Scheme.fromSpecStalk_closedPoint

theorem isDominant_of_comp_eq_ηK {V : Scheme.{u}} (j : V ⟶ C) [IsOpenImmersion j]
    (w : Spec C.functionField ⟶ V) (hw : w ≫ j = ηK) : IsDominant w := by
  let pt : Spec C.functionField := IsLocalRing.closedPoint C.functionField
  have hcomp : j.base (w.base pt) = genericPoint C := by
    rw [← Scheme.Hom.comp_apply, hw]; exact ηK_base pt
  refine ⟨dense_iff_inter_open.mpr fun O hO hOne => ?_⟩
  have hjO : IsOpen (j.base '' O) := j.isOpenEmbedding.isOpenMap O hO
  obtain ⟨v, hvO, hv⟩ : genericPoint C ∈ j.base '' O := genericPoint_mem_of_isOpen hjO (hOne.image _)
  refine ⟨v, hvO, ⟨pt, j.isOpenEmbedding.injective ?_⟩⟩
  rw [hv, hcomp]

theorem fst_comp_eq_snd_comp {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of κ)) [IsSeparated p]
    {V₁ V₂ : Scheme.{u}} (j₁ : V₁ ⟶ C) (j₂ : V₂ ⟶ C) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (g₁ : V₁ ⟶ P) (g₂ : V₂ ⟶ P) (hg₁ : g₁ ≫ p = j₁ ≫ c) (hg₂ : g₂ ≫ p = j₂ ≫ c)
    (w₁ : Spec C.functionField ⟶ V₁) (w₂ : Spec C.functionField ⟶ V₂)
    (hw₁ : w₁ ≫ j₁ = ηK) (hw₂ : w₂ ≫ j₂ = ηK) (hgw : w₁ ≫ g₁ = w₂ ≫ g₂) :
    pullback.fst j₁ j₂ ≫ g₁ = pullback.snd j₁ j₂ ≫ g₂ := by
  let w : Spec C.functionField ⟶ pullback j₁ j₂ := pullback.lift w₁ w₂ (by rw [hw₁, hw₂])
  haveI : IsDominant w :=
    isDominant_of_comp_eq_ηK (pullback.fst j₁ j₂ ≫ j₁) w (by rw [pullback.lift_fst_assoc, hw₁])
  haveI : IsReduced (pullback j₁ j₂) := isReduced_of_isOpenImmersion (pullback.fst j₁ j₂ ≫ j₁)
  refine ext_of_isDominant_of_isSeparated p ?_ w ?_
  · rw [Category.assoc, hg₁, Category.assoc, hg₂, pullback.condition_assoc]
  · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hgw]

theorem specMap_algebraMap_fromSpecStalk (x : C) :
    Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField)) ≫ C.fromSpecStalk x = ηK := by
  change Spec.map (CommRingCat.ofHom (C.presheaf.stalkSpecializes _).hom) ≫ _ = _
  rw [CommRingCat.ofHom_hom, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

variable {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of κ))

theorem exists_chart [IsProper p] (t : Spec C.functionField ⟶ P) (ht : t ≫ p = ηK ≫ c)
    (x : C) (hx : IsDiscreteValuationRing (C.presheaf.stalk x)) :
    ∃ (V : C.Opens) (_ : x ∈ V) (g : (V : Scheme.{u}) ⟶ P) (a : Spec C.functionField ⟶ (V : Scheme.{u})),
      g ≫ p = V.ι ≫ c ∧ a ≫ V.ι = ηK ∧ a ≫ g = t := by
  haveI := hx

  have hV : ValuativeCriterion p := by
    have h := (inferInstance : IsProper p)
    rw [AlgebraicGeometry.IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField)) ≫
      C.fromSpecStalk x = ηK := specMap_algebraMap_fromSpecStalk x
  have hsq : CommSq t (Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField))) p
      (C.fromSpecStalk x ≫ c) := ⟨by rw [ht, ← Category.assoc]; exact (congrArg (· ≫ c) hspec).symm⟩
  haveI : hsq.HasLift :=
    ValuativeCriterion.existence hV (ValuativeCommSq.mk (C.presheaf.stalk x) C.functionField _ _ hsq)

  haveI : LocallyOfFiniteType p := by
    have h := (inferInstance : IsProper p)
    rw [AlgebraicGeometry.IsProper.eq_valuativeCriterion] at h
    exact h.2
  obtain ⟨V, hxV, g, hg₁, hg₂⟩ := spread_out_of_isGermInjective' c p hsq.lift hsq.fac_right
  refine ⟨V, hxV, g, Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField)) ≫
    V.fromSpecStalkOfMem x hxV, hg₂, ?_, ?_⟩
  · rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hspec
  · rw [Category.assoc, ← hg₁, hsq.fac_left]

end AlgebraicGeometry.ExtendDVR

open AlgebraicGeometry.ExtendDVR in

theorem solution
    {κ : Type u} [Field κ] {C U P : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of κ)) [IsIntegral C]
    (u : U ⟶ C) [IsOpenImmersion u] [Nonempty U]

    (hreg : ∀ x : C, x ∉ Set.range u.base → IsDiscreteValuationRing (C.presheaf.stalk x))
    (p : P ⟶ Spec (CommRingCat.of κ)) [IsProper p]
    (f : U ⟶ P) (hf : f ≫ p = u ≫ c) :
    ∃ g : C ⟶ P, g ≫ p = c ∧ u ≫ g = f := by
  classical

  have hηmem : ∀ z : Spec C.functionField, (ηK (C := C)).base z ∈ Set.range u.base := by
    intro z
    rw [ηK_base]
    exact genericPoint_mem_of_isOpen u.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  let ηU : Spec C.functionField ⟶ U := IsOpenImmersion.lift u ηK (by rintro _ ⟨z, rfl⟩; exact hηmem z)
  have hηU : ηU ≫ u = ηK := IsOpenImmersion.lift_fac u ηK _

  let ι := {x : C // x ∉ Set.range u.base}
  have hex : ∀ i : ι, ∃ (V : C.Opens) (_ : i.1 ∈ V) (g : (V : Scheme.{u}) ⟶ P) (a : Spec C.functionField ⟶ (V : Scheme.{u})),
      g ≫ p = V.ι ≫ c ∧ a ≫ V.ι = ηK ∧ a ≫ g = ηU ≫ f := fun i =>
    exists_chart c p (ηU ≫ f) (by rw [Category.assoc, hf, ← Category.assoc, hηU]) i.1 (hreg i.1 i.2)
  choose V hV g a hg ha hag using hex

  let X : Option ι → Scheme.{u} := fun o => o.elim U (fun i => (V i : Scheme.{u}))
  let j : ∀ o : Option ι, X o ⟶ C := fun o => match o with
    | none => u
    | some i => (V i).ι
  haveI hj : ∀ o : Option ι, IsOpenImmersion (j o) := by
    rintro (_ | i)
    · change IsOpenImmersion u; infer_instance
    · change IsOpenImmersion (V i).ι; infer_instance
  have hcov : ∀ y : C, ∃ (o : Option ι) (z : X o), (j o).base z = y := by
    intro y
    by_cases hy : y ∈ Set.range u.base
    · obtain ⟨z, hz⟩ := hy
      exact ⟨none, z, hz⟩
    · exact ⟨some ⟨y, hy⟩, ⟨y, hV ⟨y, hy⟩⟩, rfl⟩
  let 𝒰 : C.OpenCover := Scheme.Cover.mkOfCovers (Option ι) X j hcov (fun o => hj o)

  let gl : ∀ o : Option ι, X o ⟶ P := fun o => match o with
    | none => f
    | some i => g i
  have hgl : ∀ o : Option ι, gl o ≫ p = j o ≫ c := by
    rintro (_ | i)
    · exact hf
    · exact hg i
  let w : ∀ o : Option ι, Spec C.functionField ⟶ X o := fun o => match o with
    | none => ηU
    | some i => a i
  have hw : ∀ o : Option ι, w o ≫ j o = ηK := by
    rintro (_ | i)
    · exact hηU
    · exact ha i
  have hwg : ∀ o : Option ι, w o ≫ gl o = ηU ≫ f := by
    rintro (_ | i)
    · rfl
    · exact hag i

  haveI : IsSeparated p := inferInstance
  have hcompat : ∀ o₁ o₂ : Option ι,
      pullback.fst (𝒰.f o₁) (𝒰.f o₂) ≫ gl o₁ = pullback.snd (𝒰.f o₁) (𝒰.f o₂) ≫ gl o₂ := fun o₁ o₂ =>
    fst_comp_eq_snd_comp c p (j o₁) (j o₂) (gl o₁) (gl o₂) (hgl o₁) (hgl o₂) (w o₁) (w o₂) (hw o₁) (hw o₂)
      ((hwg o₁).trans (hwg o₂).symm)
  refine ⟨Scheme.Cover.glueMorphisms 𝒰 gl hcompat, ?_, ?_⟩
  · apply Scheme.Cover.hom_ext 𝒰
    intro o
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    exact hgl o
  · exact Scheme.Cover.ι_glueMorphisms 𝒰 gl hcompat none

end
end S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
end FermatProofs
end
section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
    {κ : Type u} [Field κ] {C U P : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of κ)) [IsIntegral C]
    (u : U ⟶ C) [IsOpenImmersion u] [Nonempty U]

    (hreg : ∀ x : C, x ∉ Set.range u.base → IsDiscreteValuationRing (C.presheaf.stalk x))
    (p : P ⟶ Spec (CommRingCat.of κ)) [IsProper p]
    (f : U ⟶ P) (hf : f ≫ p = u ≫ c) :
    ∃ g : C ⟶ P, g ≫ p = c ∧ u ≫ g = f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_hom_comp_eq_and_comp_eq_of_isProper_of_isDiscreteValuationRing_stalk

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

namespace ExtendAux

variable {X : Scheme.{u}}

noncomputable def genPt (x : X) [IsDomain (X.presheaf.stalk x)] : X :=
  (X.fromSpecStalk x).base (⊥ : PrimeSpectrum (X.presheaf.stalk x))

theorem genPt_specializes {x z : X} [IsDomain (X.presheaf.stalk x)] (hz : z ⤳ x) : genPt x ⤳ z := by
  have hz' : z ∈ Set.range (X.fromSpecStalk x).base := by
    rw [Scheme.range_fromSpecStalk]; exact hz
  obtain ⟨p, rfl⟩ := hz'
  have hb : (⊥ : PrimeSpectrum (X.presheaf.stalk x)) ⤳ p :=
    (PrimeSpectrum.le_iff_specializes ⊥ p).mp bot_le
  exact hb.map (X.fromSpecStalk x).continuous

theorem genPt_specializes_self (x : X) [IsDomain (X.presheaf.stalk x)] : genPt x ⤳ x :=
  genPt_specializes (specializes_refl x)

theorem genPt_mem_of_mem {x y : X} [IsDomain (X.presheaf.stalk x)] (U : X.Opens) (hyU : y ∈ U) (hyx : y ⤳ x) :
    genPt x ∈ U :=
  (genPt_specializes hyx).mem_open U.isOpen hyU

set_option maxHeartbeats 3200000 in

theorem exists_opens_forall_genPt_specializes [IsLocallyNoetherian X] (x : X) [IsDomain (X.presheaf.stalk x)] :
    ∃ V : X.Opens, x ∈ V ∧ ∀ z ∈ V, genPt x ⤳ z := by
  classical
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  haveI : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let 𝔭 : PrimeSpectrum Γ(X, W) := hW.primeIdealOf ⟨x, hxW⟩
  have hfin : (minimalPrimes Γ(X, W)).Finite := minimalPrimes.finite_of_isNoetherianRing _

  have hpick : ∀ 𝔮 : Ideal Γ(X, W), ∃ s : Γ(X, W), s ∉ 𝔭.asIdeal ∧
      (𝔮 ∈ minimalPrimes Γ(X, W) → ¬ 𝔮 ≤ 𝔭.asIdeal → s ∈ 𝔮) := by
    intro 𝔮
    by_cases h : 𝔮 ∈ minimalPrimes Γ(X, W) ∧ ¬ 𝔮 ≤ 𝔭.asIdeal
    · obtain ⟨s, hs𝔮, hs𝔭⟩ := Set.not_subset.mp h.2
      exact ⟨s, hs𝔭, fun _ _ => hs𝔮⟩
    · exact ⟨1, (Ideal.ne_top_iff_one _).mp 𝔭.isPrime.ne_top, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose sel hsel𝔭 hsel𝔮 using hpick
  let s : Γ(X, W) := ∏ 𝔮 ∈ hfin.toFinset, sel 𝔮
  have hs𝔭 : s ∉ 𝔭.asIdeal :=
    Finset.prod_induction sel (fun a => a ∉ 𝔭.asIdeal)
      (fun a b ha hb hab => (𝔭.isPrime.mem_or_mem hab).elim ha hb)
      ((Ideal.ne_top_iff_one _).mp 𝔭.isPrime.ne_top) (fun 𝔮 _ => hsel𝔭 𝔮)
  have hs𝔮 : ∀ 𝔮 ∈ minimalPrimes Γ(X, W), ¬ 𝔮 ≤ 𝔭.asIdeal → s ∈ 𝔮 := by
    intro 𝔮 h𝔮 hle
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem sel (hfin.mem_toFinset.mpr h𝔮)
    change (∏ 𝔮 ∈ hfin.toFinset, sel 𝔮) ∈ 𝔮
    rw [hc]
    exact Ideal.mul_mem_right c 𝔮 (hsel𝔮 𝔮 h𝔮 hle)

  have hmem : ∀ (z : X) (hzW : z ∈ W), z ∈ X.basicOpen s ↔ s ∉ (hW.primeIdealOf ⟨z, hzW⟩).asIdeal := by
    intro z hzW
    have hq : hW.fromSpec.base (hW.primeIdealOf ⟨z, hzW⟩) = z := hW.fromSpec_primeIdealOf ⟨z, hzW⟩
    constructor
    · intro hz
      have : hW.primeIdealOf ⟨z, hzW⟩ ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen s := by
        show hW.fromSpec.base (hW.primeIdealOf ⟨z, hzW⟩) ∈ X.basicOpen s
        rw [hq]; exact hz
      rw [hW.fromSpec_preimage_basicOpen] at this
      exact (PrimeSpectrum.mem_basicOpen _ _).mp this
    · intro hs
      have : hW.primeIdealOf ⟨z, hzW⟩ ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen s := by
        rw [hW.fromSpec_preimage_basicOpen]
        exact (PrimeSpectrum.mem_basicOpen _ _).mpr hs
      rw [← hq]
      exact this
  refine ⟨X.basicOpen s, (hmem x hxW).mpr hs𝔭, fun z hz => ?_⟩
  have hzW : z ∈ W := X.basicOpen_le s hz
  set q := hW.primeIdealOf ⟨z, hzW⟩ with hqdef
  have hqz : hW.fromSpec.base q = z := hW.fromSpec_primeIdealOf ⟨z, hzW⟩
  have hsq : s ∉ q.asIdeal := (hmem z hzW).mp hz
  obtain ⟨𝔮, h𝔮min, h𝔮q⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal Γ(X, W))) (J := q.asIdeal) bot_le
  have h𝔮𝔭 : 𝔮 ≤ 𝔭.asIdeal := by
    by_contra hle
    exact hsq (h𝔮q (hs𝔮 𝔮 h𝔮min hle))

  let q₀ : PrimeSpectrum Γ(X, W) :=
    (Spec.map (X.presheaf.germ W x hxW)).base (⊥ : PrimeSpectrum (X.presheaf.stalk x))
  have hq₀ : q₀.asIdeal ≤ 𝔮 := by
    intro r hr
    have hr0 : (X.presheaf.germ W x hxW).hom r = 0 := by
      have : r ∈ (PrimeSpectrum.comap (X.presheaf.germ W x hxW).hom ⊥).asIdeal := hr
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at this
      exact this
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxW⟩ : W)
    haveI := hW.isLocalization_stalk ⟨x, hxW⟩
    obtain ⟨⟨t, ht⟩, htr⟩ :=
      (IsLocalization.map_eq_zero_iff 𝔭.asIdeal.primeCompl (X.presheaf.stalk x) r).mp hr0
    have ht𝔮 : t ∉ 𝔮 := fun h => ht (h𝔮𝔭 h)
    have htr' : t * r ∈ 𝔮 := by rw [htr]; exact 𝔮.zero_mem
    exact (h𝔮min.1.1.mem_or_mem htr').resolve_left ht𝔮
  have hgen : genPt x = hW.fromSpec.base q₀ := by
    simp only [genPt, q₀]
    rw [← hW.fromSpecStalk_eq_fromSpecStalk hxW, IsAffineOpen.fromSpecStalk, Scheme.Hom.comp_apply]
  rw [hgen, ← hqz]
  exact ((PrimeSpectrum.le_iff_specializes q₀ q).mp (hq₀.trans h𝔮q)).map hW.fromSpec.continuous

section Local

variable {κ : Type u} [Field κ] {Y : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of κ)) (g : Y ⟶ Spec (CommRingCat.of κ))
  (U : X.Opens) (φ : (U : Scheme.{u}) ⟶ Y)

set_option maxHeartbeats 3200000 in

theorem exists_local_extension [IsReduced X] [IsLocallyNoetherian X] [IsProper g]
    (hφ : φ ≫ g = U.ι ≫ f)
    (hval : ∀ x : X, x ∉ U →
      (∃ _ : IsDomain (X.presheaf.stalk x), IsDiscreteValuationRing (X.presheaf.stalk x)) ∧
        ∃ y : X, y ∈ U ∧ y ⤳ x)
    (x : X) (hx : x ∉ U) :
    ∃ (V : X.Opens) (τ : (V : Scheme.{u}) ⟶ Y), x ∈ V ∧
      (∃ η : X, η ∈ U ∧ ∀ z ∈ V, η ⤳ z) ∧
      τ ≫ g = V.ι ≫ f ∧
      X.homOfLE (inf_le_left : V ⊓ U ≤ V) ≫ τ = X.homOfLE (inf_le_right : V ⊓ U ≤ U) ≫ φ := by
  obtain ⟨⟨hdom, hdvr⟩, y, hyU, hyx⟩ := hval x hx
  obtain ⟨V, hxV, hV⟩ := exists_opens_forall_genPt_specializes x
  have hηU : genPt x ∈ U := genPt_mem_of_mem U hyU hyx
  have hηV : genPt x ∈ V := (genPt_specializes_self x).mem_open V.isOpen hxV

  have hclV : closure (V : Set X) = closure {genPt x} := by
    refine le_antisymm ?_ (closure_mono (Set.singleton_subset_iff.mpr hηV))
    refine closure_minimal (fun z hz => ?_) isClosed_closure
    exact specializes_iff_mem_closure.mp (hV z hz)
  have hirr : IsIrreducible (V : Set X) :=
    isIrreducible_iff_closure.mp (by rw [hclV]; exact isIrreducible_singleton.closure)
  haveI : IrreducibleSpace (V : Scheme.{u}) := Subtype.irreducibleSpace hirr
  haveI : IsIntegral (V : Scheme.{u}) := isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : Nonempty ((V ⊓ U : X.Opens) : Scheme.{u}) := ⟨⟨genPt x, hηV, hηU⟩⟩

  have hreg : ∀ z : (V : Scheme.{u}), z ∉ Set.range (X.homOfLE (inf_le_left : V ⊓ U ≤ V)).base →
      IsDiscreteValuationRing ((V : Scheme.{u}).presheaf.stalk z) := by
    intro z hz
    have hzU : z.1 ∉ U := fun hzU =>
      hz ⟨⟨z.1, z.2, hzU⟩, Subtype.ext (by rw [Scheme.homOfLE_apply])⟩
    obtain ⟨⟨hdomz, hdvrz⟩, -⟩ := hval z.1 hzU
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (V.stalkIso z).commRingCatIsoToRingEquiv.symm
  obtain ⟨τ, hτg, hτφ⟩ :=
    AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
      (V.ι ≫ f) (X.homOfLE (inf_le_left : V ⊓ U ≤ V)) hreg g
      (X.homOfLE (inf_le_right : V ⊓ U ≤ U) ≫ φ)
      (by rw [Category.assoc, hφ, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc])
  exact ⟨V, τ, hxV, ⟨genPt x, hηU, hV⟩, hτg, hτφ⟩

end Local

section Glue

variable {κ : Type u} [Field κ] {Y : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of κ)) (g : Y ⟶ Spec (CommRingCat.of κ))
  (U : X.Opens) (φ : (U : Scheme.{u}) ⟶ Y)

set_option maxHeartbeats 3200000 in

theorem glue [IsReduced X] [IsSeparated g]
    (hφ : φ ≫ g = U.ι ≫ f)
    (J : Type u) (c : J → X) (V : J → X.Opens) (τ : ∀ i, (V i : Scheme.{u}) ⟶ Y)
    (hcV : ∀ i, c i ∈ V i)
    (hgen : ∀ i, ∃ η : X, η ∈ U ∧ ∀ z ∈ V i, η ⤳ z)
    (hτg : ∀ i, τ i ≫ g = (V i).ι ≫ f)
    (hτφ : ∀ i, X.homOfLE (inf_le_left : V i ⊓ U ≤ V i) ≫ τ i = X.homOfLE (inf_le_right : V i ⊓ U ≤ U) ≫ φ)
    (hcover : ∀ x : X, x ∉ U → ∃ i, c i = x) :
    ∃ τ : X ⟶ Y, τ ≫ g = f ∧ U.ι ≫ τ = φ := by
  classical

  let O : Option J → X.Opens := fun o => o.elim U V
  let G : ∀ o : Option J, ((O o : X.Opens) : Scheme.{u}) ⟶ Y := fun o =>
    Option.rec (motive := fun o => ((Option.elim o U V : X.Opens) : Scheme.{u}) ⟶ Y) φ τ o
  have hGg : ∀ o, G o ≫ g = (O o).ι ≫ f := by
    rintro (_ | i)
    · exact hφ
    · exact hτg i

  have hGφ : ∀ (o : Option J) {T : Scheme.{u}} (m : T ⟶ (O o : Scheme.{u}))
      (hm : Set.range (m ≫ (O o).ι).base ⊆ Set.range U.ι.base),
      m ≫ G o = IsOpenImmersion.lift U.ι (m ≫ (O o).ι) hm ≫ φ := by
    rintro (_ | i) T m hm
    · change m ≫ φ = _
      congr 1
      exact IsOpenImmersion.lift_uniq _ _ hm m rfl
    · change T ⟶ (V i : Scheme.{u}) at m
      change Set.range (m ≫ (V i).ι).base ⊆ Set.range U.ι.base at hm
      change m ≫ τ i = IsOpenImmersion.lift U.ι (m ≫ (V i).ι) hm ≫ φ
      have hrange : Set.range m.base ⊆ Set.range (X.homOfLE (inf_le_left : V i ⊓ U ≤ V i)).base := by
        rintro _ ⟨t, rfl⟩
        obtain ⟨u', hu'⟩ := hm ⟨t, rfl⟩
        have htU : (m.base t).1 ∈ U := by
          have : (U.ι.base u') = (m ≫ (V i).ι).base t := hu'
          rw [Scheme.Hom.comp_base, TopCat.comp_app] at this
          rw [← show (U.ι.base u' : X) = (m.base t).1 from this]
          exact u'.2
        exact ⟨⟨(m.base t).1, (m.base t).2, htU⟩, Subtype.ext (by rw [Scheme.homOfLE_apply])⟩
      set m' := IsOpenImmersion.lift (X.homOfLE (inf_le_left : V i ⊓ U ≤ V i)) m hrange with hm'
      have hfac : m' ≫ X.homOfLE (inf_le_left : V i ⊓ U ≤ V i) = m := IsOpenImmersion.lift_fac _ _ _
      have hL : IsOpenImmersion.lift U.ι (m ≫ (V i).ι) hm =
          m' ≫ X.homOfLE (inf_le_right : V i ⊓ U ≤ U) :=
        (IsOpenImmersion.lift_uniq _ _ _ _ (by
          rw [Category.assoc, Scheme.homOfLE_ι, ← Scheme.homOfLE_ι X (inf_le_left : V i ⊓ U ≤ V i),
            ← Category.assoc, hfac])).symm
      rw [hL, Category.assoc, ← hτφ i, ← Category.assoc, hfac]

  have hdense : ∀ (o₁ o₂ : Option J) (z : X), z ∈ O o₁ → z ∈ O o₂ →
      ∃ w : X, w ∈ O o₁ ∧ w ∈ O o₂ ∧ w ∈ U ∧ w ⤳ z := by
    intro o₁ o₂ z h₁ h₂
    by_cases hzU : z ∈ U
    · exact ⟨z, h₁, h₂, hzU, specializes_refl z⟩
    · cases o₁ with
      | none => exact absurd h₁ hzU
      | some i =>
        obtain ⟨η, hηU, hη⟩ := hgen i
        have hηz : η ⤳ z := hη z h₁
        exact ⟨η, hηz.mem_open (O (some i)).isOpen h₁, hηz.mem_open (O o₂).isOpen h₂, hηU, hηz⟩

  have hsup : ⨆ o, O o = ⊤ := by
    refine top_le_iff.mp fun z _ => ?_
    rw [Opens.mem_iSup]
    by_cases hzU : z ∈ U
    · exact ⟨none, hzU⟩
    · obtain ⟨i, hi⟩ := hcover z hzU
      exact ⟨some i, hi ▸ hcV i⟩
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover O hsup
  have hcompat : ∀ o₁ o₂ : Option J,
      pullback.fst (𝒰.f o₁) (𝒰.f o₂) ≫ G o₁ = pullback.snd (𝒰.f o₁) (𝒰.f o₂) ≫ G o₂ := by
    intro o₁ o₂
    change pullback.fst (O o₁).ι (O o₂).ι ≫ G o₁ = pullback.snd (O o₁).ι (O o₂).ι ≫ G o₂
    set P := pullback (O o₁).ι (O o₂).ι
    let p : P ⟶ X := pullback.fst (O o₁).ι (O o₂).ι ≫ (O o₁).ι
    have hp : pullback.snd (O o₁).ι (O o₂).ι ≫ (O o₂).ι = p := pullback.condition.symm
    haveI : IsReduced P := isReduced_of_isOpenImmersion (pullback.fst (O o₁).ι (O o₂).ι)
    let Q : P.Opens := p ⁻¹ᵁ U

    haveI : IsDominant Q.ι := by
      refine ⟨?_⟩
      show Dense (Set.range Q.ι.base)
      rw [Scheme.Opens.range_ι]
      intro z
      have hz₁ : p.base z ∈ O o₁ := by
        change ((O o₁).ι.base ((pullback.fst (O o₁).ι (O o₂).ι).base z)) ∈ O o₁
        exact ((pullback.fst (O o₁).ι (O o₂).ι).base z).2
      have hz₂ : p.base z ∈ O o₂ := by
        rw [← hp]
        change ((O o₂).ι.base ((pullback.snd (O o₁).ι (O o₂).ι).base z)) ∈ O o₂
        exact ((pullback.snd (O o₁).ι (O o₂).ι).base z).2
      obtain ⟨w, hw₁, hw₂, hwU, hwz⟩ := hdense o₁ o₂ (p.base z) hz₁ hz₂

      have hwrange : w ∈ Set.range p.base := by
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Pullback.range_fst,
          Scheme.Opens.range_ι]
        exact ⟨⟨w, hw₁⟩, by simpa using hw₂, by simp⟩
      obtain ⟨z', rfl⟩ := hwrange
      have hz'z : z' ⤳ z := (p.isOpenEmbedding.isInducing.specializes_iff).mp hwz
      have hz'Q : z' ∈ (Q : Set P) := hwU
      exact closure_mono (Set.singleton_subset_iff.mpr hz'Q) (specializes_iff_mem_closure.mp hz'z)

    refine ext_of_isDominant_of_isSeparated g ?_ Q.ι ?_
    · rw [Category.assoc, hGg, Category.assoc, hGg, ← Category.assoc, ← Category.assoc, hp]
    · have hQ : Set.range (Q.ι ≫ p).base ⊆ Set.range U.ι.base := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨t, rfl⟩
        exact t.2
      have h₁ := hGφ o₁ (Q.ι ≫ pullback.fst (O o₁).ι (O o₂).ι) (by simpa only [Category.assoc] using hQ)
      have h₂ := hGφ o₂ (Q.ι ≫ pullback.snd (O o₁).ι (O o₂).ι) (by simpa only [Category.assoc, hp] using hQ)
      rw [← Category.assoc, ← Category.assoc, h₁, h₂]
      congr 1
      refine IsOpenImmersion.lift_uniq _ _ _ _ ?_
      rw [IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, hp]
  refine ⟨𝒰.glueMorphisms G hcompat, ?_, ?_⟩
  · refine Scheme.Cover.hom_ext 𝒰 _ _ fun o => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    exact hGg o
  · exact Scheme.Cover.ι_glueMorphisms 𝒰 G hcompat none

end Glue

end ExtendAux

open ExtendAux

set_option maxHeartbeats 3200000 in
theorem solution
    {κ : Type u} [Field κ] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of κ)) [IsReduced X] [IsLocallyNoetherian X]
    (g : Y ⟶ Spec (CommRingCat.of κ)) [IsProper g]
    (U : X.Opens) (φ : (U : Scheme.{u}) ⟶ Y) (hφ : φ ≫ g = U.ι ≫ f)
    (hval : ∀ x : X, x ∉ U →
      (∃ _ : IsDomain (X.presheaf.stalk x), IsDiscreteValuationRing (X.presheaf.stalk x)) ∧
        ∃ y : X, y ∈ U ∧ y ⤳ x) :
    ∃ τ : X ⟶ Y, τ ≫ g = f ∧ U.ι ≫ τ = φ := by
  classical
  choose V τ hxV hgen hτg hτφ using
    fun x : {x : X // x ∉ U} => exists_local_extension f g U φ hφ hval x.1 x.2
  exact glue f g U φ hφ {x : X // x ∉ U} (fun i => i.1) V τ hxV hgen hτg hτφ
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩)

end S_AlgebraicGeometry_exists_hom_comp_eq_and_comp_eq_of_isProper_of_isDiscreteValuationRing_stalk
end FermatProofs
end
section

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk Topology"

theorem AlgebraicGeometry.exists_hom_comp_eq_and_comp_eq_of_isProper_of_isDiscreteValuationRing_stalk
    {κ : Type u} [Field κ] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of κ)) [IsReduced X] [IsLocallyNoetherian X]
    (g : Y ⟶ Spec (CommRingCat.of κ)) [IsProper g]
    (U : X.Opens) (φ : (U : Scheme.{u}) ⟶ Y) (hφ : φ ≫ g = U.ι ≫ f)
    (hval : ∀ x : X, x ∉ U →
      (∃ _ : IsDomain (X.presheaf.stalk x), IsDiscreteValuationRing (X.presheaf.stalk x)) ∧
        ∃ y : X, y ∈ U ∧ y ⤳ x) :
    ∃ τ : X ⟶ Y, τ ≫ g = f ∧ U.ι ≫ τ = φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_hom_comp_eq_and_comp_eq_of_isProper_of_isDiscreteValuationRing_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_smoothOfRelativeDimension_one_of_isProper

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution
    {k : Type u} [Field k] {C Y : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of k)) [IsIntegral C] [SmoothOfRelativeDimension 1 c]
    (g : Y ⟶ Spec (CommRingCat.of k)) [IsProper g]
    (U : C.Opens) (hU : (U : Set C).Nonempty) (ψ : (U : Scheme.{u}) ⟶ Y) (hψ : ψ ≫ g = U.ι ≫ c) :
    ∃ ν : C ⟶ Y, ν ≫ g = c ∧ U.ι ≫ ν = ψ := by
  classical
  haveI : Smooth c := SmoothOfRelativeDimension.smooth (n := 1) (f := c)
  haveI : LocallyOfFiniteType c := inferInstance
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c

  have hdim : topologicalKrullDim ↥C ≤ 1 := by
    simpa using SmoothOfRelativeDimension.topologicalKrullDim_le c 1
  haveI : JacobsonSpace ↥C := jacobsonSpace_of_locallyOfFiniteType c
  have hclosed : ∀ x : ↥C, x ∉ U → IsClosed ({x} : Set ↥C) := by
    intro x hxU
    by_contra hx

    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := closure ({x} : Set ↥C))
      ⟨x, subset_closure (Set.mem_singleton x)⟩ isClosed_closure.isLocallyClosed
    have hyc' : IsClosed ({y} : Set ↥C) := hyc
    have h1 : topologicalKrullDim ↥({y} : Set ↥C) + 1 ≤ topologicalKrullDim ↥(closure ({x} : Set ↥C)) := by
      refine isIrreducible_singleton.closure.topologicalKrullDim_add_one_le_of_isClosed_of_ne hyc'
        (Set.singleton_subset_iff.2 hy) ?_
      intro h
      apply hx
      have hxy : x ∈ ({y} : Set ↥C) := h.symm ▸ (subset_closure (Set.mem_singleton x))
      rw [Set.mem_singleton_iff.1 hxy]
      exact hyc'
    have hgen : closure ({x} : Set ↥C) ≠ Set.univ := by
      intro huniv
      apply hxU
      have hgx : IsGenericPoint x (Set.univ : Set ↥C) := by
        rw [isGenericPoint_def, huniv]
      exact (hgx.mem_open_set_iff U.isOpen).2 (by simpa using hU)
    have h2 : topologicalKrullDim ↥(closure ({x} : Set ↥C)) + 1 ≤ topologicalKrullDim ↥(Set.univ : Set ↥C) :=
      (IrreducibleSpace.isIrreducible_univ ↥C).topologicalKrullDim_add_one_le_of_isClosed_of_ne isClosed_closure
        (Set.subset_univ _) hgen
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim ↥({y} : Set ↥C) := by
      haveI : Nonempty (TopologicalSpace.IrreducibleCloseds ↥({y} : Set ↥C)) :=
        ⟨⟨closure {⟨y, rfl⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact Order.krullDim_nonneg
    have huniv : topologicalKrullDim ↥(Set.univ : Set ↥C) = topologicalKrullDim ↥C :=
      IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ ↥C).isHomeomorph
    have : (2 : WithBot ℕ∞) ≤ 1 :=
      calc (2 : WithBot ℕ∞) = 0 + 1 + 1 := by norm_num
        _ ≤ topologicalKrullDim ↥({y} : Set ↥C) + 1 + 1 := by gcongr
        _ ≤ topologicalKrullDim ↥(closure ({x} : Set ↥C)) + 1 := by gcongr
        _ ≤ topologicalKrullDim ↥(Set.univ : Set ↥C) := h2
        _ = topologicalKrullDim ↥C := huniv
        _ ≤ 1 := hdim
    exact absurd this (by decide)
  refine exists_hom_comp_eq_and_comp_eq_of_isProper_of_isDiscreteValuationRing_stalk c g U ψ hψ ?_
  intro x hxU
  refine ⟨⟨inferInstance, SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x (hclosed x hxU)⟩,
    genericPoint ↥C, ?_, genericPoint_specializes x⟩
  exact ((genericPoint_spec ↥C).mem_open_set_iff U.isOpen).2 (by simpa using hU)
end S_AlgebraicGeometry_exists_comp_eq_of_smoothOfRelativeDimension_one_of_isProper
end FermatProofs
end
section

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry~exists_hom_comp_eq_and_comp_eq_of_isProper_of_isDiscreteValuationRing_stalk"

theorem AlgebraicGeometry.exists_comp_eq_of_smoothOfRelativeDimension_one_of_isProper
    {k : Type u} [Field k] {C Y : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of k)) [IsIntegral C] [SmoothOfRelativeDimension 1 c]
    (g : Y ⟶ Spec (CommRingCat.of k)) [IsProper g]
    (U : C.Opens) (hU : (U : Set C).Nonempty) (ψ : (U : Scheme.{u}) ⟶ Y) (hψ : ψ ≫ g = U.ι ≫ c) :
    ∃ ν : C ⟶ Y, ν ≫ g = c ∧ U.ι ≫ ν = ψ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_comp_eq_of_smoothOfRelativeDimension_one_of_isProper.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx
attribute [-instance] AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM

noncomputable section

namespace K2

section GroupLaw

universe u

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

theorem one_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') : schemeHomOverComp ψ hψ (L.one t) = L.one t' := by
  letI := L.pointGroup t'
  have h : schemeHomOverComp ψ hψ (L.one t) * schemeHomOverComp ψ hψ (L.one t) = schemeHomOverComp ψ hψ (L.one t) := by
    show L.mul t' _ _ = _
    rw [← L.mul_natural, L.one_mul]
  exact mul_right_cancel (h.trans (one_mul _).symm)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : schemeHomOverComp ψ hψ (L.inv t x) * schemeHomOverComp ψ hψ x = 1 := by
    show L.mul t' _ _ = L.one t'
    rw [← L.mul_natural, L.inv_mul_cancel, one_natural]
  exact eq_inv_of_mul_eq_one_left h

theorem foldr_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (l : List (SchemeHomOver t f)) :
    schemeHomOverComp ψ hψ (l.foldr (fun Q R' => L.mul t Q R') (L.one t)) =
      (l.map (schemeHomOverComp ψ hψ)).foldr (fun Q R' => L.mul t' Q R') (L.one t') := by
  induction l with
  | nil => exact one_natural L t t' ψ hψ
  | cons x l ih => simp only [List.foldr_cons, List.map_cons, L.mul_natural, ih]

def univPt (f : A ⟶ Spec (CommRingCat.of R)) : SchemeHomOver f f := ⟨𝟙 A, Category.id_comp f⟩

theorem eq_comp_univPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f) :
    x = schemeHomOverComp x.1 x.2 (univPt f) :=
  Subtype.ext (Category.comp_id _).symm

def invHom : A ⟶ A := (L.inv f (univPt f)).1

theorem invHom_comp : (invHom L) ≫ f = f := (L.inv f (univPt f)).2

theorem inv_eq_mapPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    L.inv t x = mapPt (invHom L) (invHom_comp L) x := by
  conv_lhs => rw [eq_comp_univPt x]
  rw [← inv_natural]
  rfl

def constPt (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) : SchemeHomOver f f :=
  schemeHomOverComp f (Category.comp_id f) a

def transHom (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) : A ⟶ A :=
  (L.mul f (constPt a) (univPt f)).1

theorem transHom_comp (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) : transHom L a ≫ f = f :=
  (L.mul f (constPt a) (univPt f)).2

theorem mul_const_eq_mapPt (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    L.mul t (schemeHomOverComp t (Category.comp_id t) a) x = mapPt (transHom L a) (transHom_comp L a) x := by
  have h1 : schemeHomOverComp t (Category.comp_id t) a = schemeHomOverComp x.1 x.2 (constPt a) := by
    apply Subtype.ext
    simp only [schemeHomOverComp_coe, constPt]
    rw [← Category.assoc, x.2]
  rw [h1]
  refine (congrArg (L.mul t _) (eq_comp_univPt x)).trans ?_
  rw [← L.mul_natural]
  rfl

end GroupLaw

section Main

variable (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f)

structure CurveDatum where
  C : Scheme.{0}
  c : C ⟶ Spec (CommRingCat.of k)
  ν : C ⟶ A
  hν : ν ≫ f = c
  proper : IsProper c
  smooth : SmoothOfRelativeDimension 1 c
  integral : IsIntegral C

def foldPts {n : ℕ} (x : Fin n → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f :=
  (List.ofFn x).foldr (fun Q R' => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R') (L.one (𝟙 (Spec (CommRingCat.of k))))

structure Fam where
  curves : List (CurveDatum k f)
  P : Scheme.{0}
  p : P ⟶ Spec (CommRingCat.of k)
  proper : IsProper p
  irred : IrreducibleSpace ↥P
  σ : P ⟶ A
  hσ : σ ≫ f = p
  repr : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
    ∃ ys : ∀ i : Fin curves.length, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (curves[i]).c,
      mapPt σ hσ y = foldPts k f L (fun i => mapPt (curves[i]).ν (curves[i]).hν (ys i))
  one_mem : (L.one (𝟙 (Spec (CommRingCat.of k)))).1.base (IsLocalRing.closedPoint k) ∈ Set.range σ.base

def Fam.B (F : Fam k f L) : Set ↥A := Set.range F.σ.base

def fam₀ : Fam k f L where
  curves := []
  P := Spec (CommRingCat.of k)
  p := 𝟙 _
  proper := inferInstance
  irred := inferInstance
  σ := (L.one (𝟙 (Spec (CommRingCat.of k)))).1
  hσ := (L.one (𝟙 (Spec (CommRingCat.of k)))).2
  repr := fun y => ⟨fun i => Fin.elim0 (by simpa using i), by
    have hy : y.1 = 𝟙 _ := by simpa using y.2
    apply Subtype.ext
    simp only [mapPt_coe, hy, Category.id_comp, foldPts, List.ofFn_zero, List.foldr_nil]⟩
  one_mem := ⟨IsLocalRing.closedPoint k, rfl⟩

variable {k f L}

def dinv (L : RelativeGroupLaw k f) (D : CurveDatum k f) : CurveDatum k f :=
  ⟨D.C, D.c, D.ν ≫ invHom L, by rw [Category.assoc, invHom_comp, D.hν], D.proper, D.smooth, D.integral⟩

namespace Fam

variable (F : Fam k f L) (D : CurveDatum k f)

def Q : Scheme.{0} := pullback D.c F.p
def q : F.Q D ⟶ Spec (CommRingCat.of k) := pullback.fst D.c F.p ≫ D.c
def P' : Scheme.{0} := pullback D.c (F.q D)
def p' : F.P' D ⟶ Spec (CommRingCat.of k) := pullback.fst D.c (F.q D) ≫ D.c

theorem p'_eq : F.p' D = pullback.snd D.c (F.q D) ≫ F.q D := pullback.condition
theorem q_eq : F.q D = pullback.snd D.c F.p ≫ F.p := pullback.condition

def X₁ : SchemeHomOver (F.p' D) f := ⟨pullback.fst D.c (F.q D) ≫ D.ν, by rw [Category.assoc, D.hν]; rfl⟩
def X₂ : SchemeHomOver (F.p' D) f :=
  ⟨pullback.snd D.c (F.q D) ≫ pullback.fst D.c F.p ≫ D.ν ≫ invHom L, by
    simp only [Category.assoc, invHom_comp, D.hν]; rw [p'_eq]; rfl⟩
def X₃ : SchemeHomOver (F.p' D) f :=
  ⟨pullback.snd D.c (F.q D) ≫ pullback.snd D.c F.p ≫ F.σ, by
    simp only [Category.assoc, F.hσ]
    rw [p'_eq]
    exact congrArg (pullback.snd D.c (F.q D) ≫ ·) (F.q_eq D).symm⟩

def σ' : SchemeHomOver (F.p' D) f := L.mul (F.p' D) (F.X₁ D) (L.mul (F.p' D) (F.X₂ D) (F.X₃ D))

scoped instance : IsProper (F.q D) := by
  letI : IsProper F.p := F.proper
  letI : IsProper D.c := D.proper
  show IsProper (pullback.fst D.c F.p ≫ D.c)
  infer_instance

scoped instance : IsProper (F.p' D) := by
  letI : IsProper D.c := D.proper
  show IsProper (pullback.fst D.c (F.q D) ≫ D.c)
  infer_instance

scoped instance : IrreducibleSpace ↥(F.P' D) := by
  letI : IrreducibleSpace ↥F.P := F.irred
  letI : IsProper D.c := D.proper
  letI : IsIntegral D.C := D.integral
  haveI : GeometricallyIrreducible D.c := GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed D.c
  haveI : UniversallyOpen D.c := inferInstance
  haveI : IrreducibleSpace ↥(F.Q D) := by unfold Q; infer_instance
  unfold P'
  infer_instance

end Fam
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed.K2.Fam"

end Main
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed.K2.Fam"

section Main2

variable {k : Type} [Field k] [IsAlgClosed k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
  {L : RelativeGroupLaw k f}

theorem exists_pt {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g] [Nonempty ↥X] :
    ∃ z : Spec (CommRingCat.of k) ⟶ X, z ≫ g = 𝟙 _ := by
  haveI : JacobsonSpace ↥X := jacobsonSpace_of_locallyOfFiniteType g
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty : (Set.univ : Set ↥X).Nonempty) isOpen_univ.isLocallyClosed
  obtain ⟨z, hz, -⟩ := Scheme.exists_SpecMap_comp_eq_of_isAlgClosed_of_isClosed_singleton g k x hx
  refine ⟨z, ?_⟩
  rw [hz, Algebra.algebraMap_self, CommRingCat.ofHom_id]
  exact Spec.map_id _

namespace Fam

variable (F : Fam k f L) (D : CurveDatum k f)

theorem foldPts_succ {n : ℕ} (x : Fin (n + 1) → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    foldPts k f L x = L.mul (𝟙 _) (x 0) (foldPts k f L (fun i => x i.succ)) := by
  simp only [foldPts, List.ofFn_succ, List.foldr_cons]

theorem repr' (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (F.p' D)) :
    ∃ ys : ∀ i : Fin (D :: dinv L D :: F.curves).length,
        SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) ((D :: dinv L D :: F.curves)[i]).c,
      mapPt (F.σ' D).1 (F.σ' D).2 y =
        foldPts k f L (fun i => mapPt ((D :: dinv L D :: F.curves)[i]).ν ((D :: dinv L D :: F.curves)[i]).hν (ys i)) := by
  have hy : y.1 ≫ F.p' D = 𝟙 _ := y.2

  let y₁ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) D.c := ⟨y.1 ≫ pullback.fst D.c (F.q D), by
    rw [Category.assoc]; exact hy⟩
  let yQ : Spec (CommRingCat.of k) ⟶ F.Q D := y.1 ≫ pullback.snd D.c (F.q D)
  have hyQ : yQ ≫ F.q D = 𝟙 _ :=
    ((Category.assoc _ _ _).trans (congrArg (y.1 ≫ ·) (F.p'_eq D).symm)).trans hy
  let y₂ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) D.c := ⟨yQ ≫ pullback.fst D.c F.p, by
    rw [Category.assoc]; exact hyQ⟩
  let y₃ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) F.p := ⟨yQ ≫ pullback.snd D.c F.p,
    ((Category.assoc _ _ _).trans (congrArg (yQ ≫ ·) (F.q_eq D).symm)).trans hyQ⟩
  obtain ⟨ys, hys⟩ := F.repr y₃
  refine ⟨Fin.cases y₁ (fun j => Fin.cases y₂ (fun j' => ys j') j), ?_⟩
  rw [foldPts_succ, foldPts_succ]

  have hL : mapPt (F.σ' D).1 (F.σ' D).2 y = schemeHomOverComp y.1 hy (F.σ' D) := Subtype.ext rfl
  rw [hL, σ', L.mul_natural, L.mul_natural]
  have e1 : schemeHomOverComp y.1 hy (F.X₁ D) = mapPt D.ν D.hν y₁ := Subtype.ext (by
    show y.1 ≫ (pullback.fst D.c (F.q D) ≫ D.ν) = (y.1 ≫ pullback.fst D.c (F.q D)) ≫ D.ν
    rw [Category.assoc])
  have e2 : schemeHomOverComp y.1 hy (F.X₂ D) = mapPt (dinv L D).ν (dinv L D).hν y₂ := Subtype.ext (by
    show y.1 ≫ (pullback.snd D.c (F.q D) ≫ pullback.fst D.c F.p ≫ D.ν ≫ invHom L) =
      ((y.1 ≫ pullback.snd D.c (F.q D)) ≫ pullback.fst D.c F.p) ≫ (D.ν ≫ invHom L)
    simp only [Category.assoc])
  have e3 : schemeHomOverComp y.1 hy (F.X₃ D) = mapPt F.σ F.hσ y₃ := Subtype.ext (by
    show y.1 ≫ (pullback.snd D.c (F.q D) ≫ pullback.snd D.c F.p ≫ F.σ) =
      ((y.1 ≫ pullback.snd D.c (F.q D)) ≫ pullback.snd D.c F.p) ≫ F.σ
    simp only [Category.assoc])
  rw [e1, e2, e3, hys]
  rfl

theorem trans_mem (y z : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) D.c)
    (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (ha : a = L.mul (𝟙 _) (mapPt D.ν D.hν y) (mapPt (dinv L D).ν (dinv L D).hν z))
    {b : ↥A} (hb : b ∈ Set.range F.σ.base) :
    (transHom L a).base b ∈ Set.range (F.σ' D).1.base := by
  subst ha
  obtain ⟨w, rfl⟩ := hb
  let s : Spec (F.P.residueField w) ⟶ Spec (CommRingCat.of k) := F.P.fromSpecResidueField w ≫ F.p
  obtain ⟨mQ, hmQ1, hmQ2⟩ : ∃ mQ : Spec (F.P.residueField w) ⟶ F.Q D,
      mQ ≫ pullback.fst D.c F.p = s ≫ z.1 ∧ mQ ≫ pullback.snd D.c F.p = F.P.fromSpecResidueField w :=
    ⟨pullback.lift (s ≫ z.1) (F.P.fromSpecResidueField w) (by rw [Category.assoc, z.2, Category.comp_id]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hmQ : mQ ≫ F.q D = s := by
    show mQ ≫ (pullback.fst D.c F.p ≫ D.c) = s
    rw [← Category.assoc, hmQ1, Category.assoc, z.2, Category.comp_id]
  obtain ⟨m, hm1, hm2⟩ : ∃ m : Spec (F.P.residueField w) ⟶ F.P' D,
      m ≫ pullback.fst D.c (F.q D) = s ≫ y.1 ∧ m ≫ pullback.snd D.c (F.q D) = mQ :=
    ⟨pullback.lift (s ≫ y.1) mQ (by rw [Category.assoc, y.2, Category.comp_id, hmQ]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hm : m ≫ F.p' D = s := by
    show m ≫ (pullback.fst D.c (F.q D) ≫ D.c) = s
    rw [← Category.assoc, hm1, Category.assoc, y.2, Category.comp_id]
  refine ⟨m.base (IsLocalRing.closedPoint _), ?_⟩
  rw [← Scheme.Hom.comp_apply]

  have key : m ≫ (F.σ' D).1 = (F.P.fromSpecResidueField w ≫ F.σ) ≫
      transHom L (L.mul (𝟙 _) (mapPt D.ν D.hν y) (mapPt (dinv L D).ν (dinv L D).hν z)) := by
    have h0 : m ≫ (F.σ' D).1 = (schemeHomOverComp m hm (F.σ' D)).1 := rfl
    rw [h0, σ', L.mul_natural, L.mul_natural]
    have e1 : schemeHomOverComp m hm (F.X₁ D) = schemeHomOverComp s (Category.comp_id s) (mapPt D.ν D.hν y) :=
      Subtype.ext (by
        show m ≫ (pullback.fst D.c (F.q D) ≫ D.ν) = s ≫ (y.1 ≫ D.ν)
        rw [← Category.assoc, hm1, Category.assoc])
    have e2 : schemeHomOverComp m hm (F.X₂ D) =
        schemeHomOverComp s (Category.comp_id s) (mapPt (dinv L D).ν (dinv L D).hν z) :=
      Subtype.ext (by
        show m ≫ (pullback.snd D.c (F.q D) ≫ pullback.fst D.c F.p ≫ D.ν ≫ invHom L) = s ≫ (z.1 ≫ (D.ν ≫ invHom L))
        rw [← Category.assoc, hm2, ← Category.assoc, hmQ1, Category.assoc])
    have e3 : schemeHomOverComp m hm (F.X₃ D) = ⟨F.P.fromSpecResidueField w ≫ F.σ, by
        rw [Category.assoc, F.hσ]⟩ := Subtype.ext (by
        show m ≫ (pullback.snd D.c (F.q D) ≫ pullback.snd D.c F.p ≫ F.σ) = F.P.fromSpecResidueField w ≫ F.σ
        rw [← Category.assoc, hm2, ← Category.assoc, hmQ2])
    rw [e1, e2, e3, ← L.mul_assoc, ← L.mul_natural, mul_const_eq_mapPt]
    rfl
  rw [key, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

theorem mem_step {b : ↥A} (hb : b ∈ Set.range F.σ.base) : b ∈ Set.range (F.σ' D).1.base := by
  letI : IsIntegral D.C := D.integral
  letI : IsProper D.c := D.proper
  obtain ⟨y₀, hy₀⟩ := exists_pt D.c

  have hinv : mapPt (dinv L D).ν (dinv L D).hν ⟨y₀, hy₀⟩ = L.inv (𝟙 _) (mapPt D.ν D.hν ⟨y₀, hy₀⟩) := by
    rw [inv_eq_mapPt]; exact Subtype.ext (Category.assoc _ _ _).symm
  have hone : L.one (𝟙 _) = L.mul (𝟙 _) (mapPt D.ν D.hν ⟨y₀, hy₀⟩) (mapPt (dinv L D).ν (dinv L D).hν ⟨y₀, hy₀⟩) := by
    rw [hinv]; letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); exact (mul_inv_cancel _).symm
  have h := F.trans_mem D ⟨y₀, hy₀⟩ ⟨y₀, hy₀⟩ (L.one (𝟙 _)) hone hb
  have hτ : transHom L (L.one (𝟙 _)) = 𝟙 A := by
    have := mul_const_eq_mapPt L (L.one (𝟙 _)) f (univPt f)
    rw [one_natural, L.one_mul] at this
    exact (Category.id_comp _).symm.trans (congrArg Subtype.val this).symm
  rw [hτ] at h
  simpa using h

def step : Fam k f L where
  curves := D :: dinv L D :: F.curves
  P := F.P' D
  p := F.p' D
  proper := inferInstance
  irred := inferInstance
  σ := (F.σ' D).1
  hσ := (F.σ' D).2
  repr := F.repr' D
  one_mem := F.mem_step D F.one_mem

theorem B_subset_step : F.B ⊆ (F.step D).B := fun _ hb => F.mem_step D hb

theorem step_B : (F.step D).B = Set.range (F.σ' D).1.base := rfl

end Fam
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed.K2.Fam"

end Main2
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed.K2.Fam"

section Final

variable (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f) (g : ℕ)
  (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)

include hA in
theorem isIntegral_A : IsIntegral A := by
  haveI : IsProper f := hA.proper
  haveI : Smooth f := hA.smooth
  haveI : ConnectedSpace ↥A := by
    rw [connectedSpace_iff_univ]
    obtain ⟨S, hS, hS'⟩ : ∃ S : Set ↥A, _root_.IsConnected S ∧ S = Set.univ :=
      ⟨_, hA.connectedFibres (IsLocalRing.closedPoint k), Set.eq_univ_of_forall fun x => Subsingleton.elim _ _⟩
    subst hS'
    exact hS
  haveI : GeometricallyConnected f := geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace k f
  haveI : GeometricallyIntegral f := geometricallyIntegral_of_smooth_of_geometricallyConnected f
  haveI : UniversallyOpen f := inferInstance
  haveI : IsIntegral (Spec (CommRingCat.of k)) := inferInstance
  haveI : Flat f := inferInstance
  exact GeometricallyIntegral.isIntegral_of_flat_of_universallyOpen f

variable {k f L}

theorem Fam.isClosed_B (hA : AbelianSchemePropertyBundle k f) (F : Fam k f L) : IsClosed F.B := by
  haveI : IsProper f := hA.proper
  haveI : IsProper (F.σ ≫ f) := by rw [F.hσ]; exact F.proper
  haveI : IsProper F.σ := IsProper.of_comp F.σ f
  exact F.σ.isClosedMap.isClosed_range

theorem Fam.isIrreducible_B (F : Fam k f L) : IsIrreducible F.B := by
  letI := F.irred
  rw [Fam.B, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ ↥F.P).image F.σ.base F.σ.base.hom.continuous.continuousOn

include hdim in
theorem dim_A : topologicalKrullDim ↥A = g := by
  obtain ⟨S, hS, hS'⟩ : ∃ S : Set ↥A, topologicalKrullDim ↥S = g ∧ S = Set.univ :=
    ⟨_, hdim (IsLocalRing.closedPoint k), Set.eq_univ_of_forall fun x => Subsingleton.elim _ _⟩
  subst hS'
  rw [← hS]
  exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ ↥A).isHomeomorph).symm

include hdim in
theorem Fam.dim_B_le (F : Fam k f L) : topologicalKrullDim ↥F.B ≤ g :=
  (topologicalKrullDim_subspace_le _ _).trans (dim_A (f := f) g hdim).le

theorem transHom_apply_eq (D : CurveDatum k f) (p q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) D.c) :
    (transHom L (L.mul (𝟙 _) (mapPt D.ν D.hν q) (mapPt (dinv L D).ν (dinv L D).hν p))).base
      ((mapPt D.ν D.hν p).1.base (IsLocalRing.closedPoint k)) =
      (mapPt D.ν D.hν q).1.base (IsLocalRing.closedPoint k) := by
  rw [← Scheme.Hom.comp_apply]
  have hinv : mapPt (dinv L D).ν (dinv L D).hν p = L.inv (𝟙 _) (mapPt D.ν D.hν p) := by
    rw [inv_eq_mapPt]; exact Subtype.ext (Category.assoc _ _ _).symm
  have key : (mapPt D.ν D.hν p).1 ≫ transHom L (L.mul (𝟙 _) (mapPt D.ν D.hν q) (mapPt (dinv L D).ν (dinv L D).hν p)) =
      (mapPt D.ν D.hν q).1 := by
    have h := mul_const_eq_mapPt L (L.mul (𝟙 _) (mapPt D.ν D.hν q) (mapPt (dinv L D).ν (dinv L D).hν p)) (𝟙 _)
      (mapPt D.ν D.hν p)
    have h1 : schemeHomOverComp (𝟙 (Spec (CommRingCat.of k))) (Category.comp_id _)
        (L.mul (𝟙 _) (mapPt D.ν D.hν q) (mapPt (dinv L D).ν (dinv L D).hν p)) =
        L.mul (𝟙 _) (mapPt D.ν D.hν q) (mapPt (dinv L D).ν (dinv L D).hν p) := Subtype.ext (Category.id_comp _)
    letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
    have h2 : (mapPt D.ν D.hν q) * (mapPt D.ν D.hν p)⁻¹ * (mapPt D.ν D.hν p) = mapPt D.ν D.hν q := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    have h3 : L.mul (𝟙 _) (L.mul (𝟙 _) (mapPt D.ν D.hν q) (mapPt (dinv L D).ν (dinv L D).hν p)) (mapPt D.ν D.hν p) =
        mapPt D.ν D.hν q := by rw [hinv]; exact h2
    rw [h1, h3] at h
    exact (congrArg Subtype.val h).symm
  rw [key]

theorem Fam.exists_step_ne (hA : AbelianSchemePropertyBundle k f) (F : Fam k f L) (hne : F.B ≠ Set.univ) :
    ∃ F' : Fam k f L, F.B ⊆ F'.B ∧ F.B ≠ F'.B := by
  classical
  haveI : IsProper f := hA.proper
  haveI : IsIntegral A := isIntegral_A k f hA

  obtain ⟨x, hxB, s₁, hs₁, hs₁x⟩ : ∃ x, x ∉ F.B ∧ ∃ s : Spec (CommRingCat.of k) ⟶ A, s ≫ f = 𝟙 _ ∧ s.base (IsLocalRing.closedPoint k) = x := by
    have hopen : IsOpen F.Bᶜ := (F.isClosed_B hA).isOpen_compl
    have hne' : (F.Bᶜ).Nonempty := Set.nonempty_compl.mpr hne
    obtain ⟨x, hx, hx'⟩ := (dense_setOf_exists_section_of_isAlgClosed f).inter_open_nonempty _ hopen hne'
    exact ⟨x, hx, hx'⟩
  by_contra H
  push Not at H
  apply hxB
  rw [← hs₁x]

  refine mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem f
    {P : Spec (CommRingCat.of k) ⟶ A | P.base (IsLocalRing.closedPoint k) ∈ F.B}
    (L.one (𝟙 _)).1 (L.one (𝟙 _)).2 F.one_mem ?_ s₁ hs₁
  intro C c _ _ _ U ψ hψ p q hp hq hpS

  have hU : (U : Set ↥C).Nonempty := ⟨(p.base (IsLocalRing.closedPoint k)).1, (p.base (IsLocalRing.closedPoint k)).2⟩
  obtain ⟨ν, hν, hUν⟩ := exists_comp_eq_of_smoothOfRelativeDimension_one_of_isProper c f U hU ψ hψ
  let D : CurveDatum k f := ⟨C, c, ν, hν, ‹_›, ‹_›, ‹_›⟩
  let pb : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) D.c := ⟨p ≫ U.ι, by rw [Category.assoc]; exact hp⟩
  let qb : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) D.c := ⟨q ≫ U.ι, by rw [Category.assoc]; exact hq⟩
  have hpν : (mapPt D.ν D.hν pb).1 = p ≫ ψ := by
    show (p ≫ U.ι) ≫ ν = p ≫ ψ
    rw [Category.assoc, hUν]
  have hqν : (mapPt D.ν D.hν qb).1 = q ≫ ψ := by
    show (q ≫ U.ι) ≫ ν = q ≫ ψ
    rw [Category.assoc, hUν]
  have hpB : (mapPt D.ν D.hν pb).1.base (IsLocalRing.closedPoint k) ∈ F.B := by rw [hpν]; exact hpS

  have hEq := H (F.step D) (F.B_subset_step D)
  have hq' : (mapPt D.ν D.hν qb).1.base (IsLocalRing.closedPoint k) ∈ (F.step D).B := by
    rw [← transHom_apply_eq D pb qb]
    exact F.trans_mem D qb pb _ rfl hpB
  show (q ≫ ψ).base (IsLocalRing.closedPoint k) ∈ F.B
  rw [← hqν, hEq]
  exact hq'

theorem exists_fam_dim (hA : AbelianSchemePropertyBundle k f) :
    ∀ m : ℕ, ∃ F : Fam k f L, F.B = Set.univ ∨ (m : WithBot ℕ∞) ≤ topologicalKrullDim ↥F.B := by
  intro m
  induction m with
  | zero =>
    refine ⟨fam₀ k f L, Or.inr ?_⟩
    obtain ⟨b, hb⟩ : (fam₀ k f L).B.Nonempty := ⟨_, (fam₀ k f L).one_mem⟩
    haveI : Nonempty (TopologicalSpace.IrreducibleCloseds ↥(fam₀ k f L).B) :=
      ⟨⟨closure {⟨b, hb⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_nonneg
  | succ m ih =>
    obtain ⟨F, hF | hF⟩ := ih
    · exact ⟨F, Or.inl hF⟩
    by_cases hB : F.B = Set.univ
    · exact ⟨F, Or.inl hB⟩
    obtain ⟨F', hsub, hne⟩ := F.exists_step_ne hA hB
    refine ⟨F', Or.inr ?_⟩
    have h := F'.isIrreducible_B.topologicalKrullDim_add_one_le_of_isClosed_of_ne (F.isClosed_B hA) hsub hne
    calc ((m + 1 : ℕ) : WithBot ℕ∞) = (m : WithBot ℕ∞) + 1 := by push_cast; rfl
      _ ≤ topologicalKrullDim ↥F.B + 1 := add_le_add hF le_rfl
      _ ≤ topologicalKrullDim ↥F'.B := h

include hdim in
theorem exists_fam_univ (hA : AbelianSchemePropertyBundle k f) : ∃ F : Fam k f L, F.B = Set.univ := by
  obtain ⟨F, hF | hF⟩ := exists_fam_dim hA (g + 1)
  · exact ⟨F, hF⟩
  have h := hF.trans (F.dim_B_le g hdim)
  exfalso
  have : ((g + 1 : ℕ) : WithBot ℕ∞) ≤ (g : ℕ) := h
  norm_cast at this
  omega

end Final
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed.K2.Fam"

theorem main
    (k : Type) [Field k] [IsAlgClosed k]
    {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)
    (hA : AbelianSchemePropertyBundle k f) (g : ℕ)
    (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g) :
    ∃ (n : ℕ) (C : Fin n → Scheme.{0}) (c : ∀ i : Fin n, C i ⟶ Spec (CommRingCat.of k))
      (ν : ∀ i : Fin n, C i ⟶ A) (hν : ∀ i : Fin n, ν i ≫ f = c i),
      (∀ i : Fin n, IsProper (c i) ∧ SmoothOfRelativeDimension 1 (c i) ∧ IsIntegral (C i)) ∧
      ∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
        ∃ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
          (List.ofFn (fun i : Fin n => mapPt (ν i) (hν i) (y i))).foldr
              (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R)
              (L.one (𝟙 (Spec (CommRingCat.of k)))) = P := by
  haveI : IsProper f := hA.proper
  obtain ⟨F, hF⟩ := exists_fam_univ (L := L) g hdim hA
  haveI : IsProper F.p := F.proper
  haveI : IsProper (F.σ ≫ f) := by rw [F.hσ]; exact F.proper
  haveI : IsProper F.σ := IsProper.of_comp F.σ f
  refine ⟨F.curves.length, fun i => (F.curves[i]).C, fun i => (F.curves[i]).c, fun i => (F.curves[i]).ν,
    fun i => (F.curves[i]).hν, fun i => ⟨(F.curves[i]).proper, (F.curves[i]).smooth, (F.curves[i]).integral⟩,
    fun P => ?_⟩

  obtain ⟨w, hw⟩ : P.1.base (IsLocalRing.closedPoint k) ∈ F.B := hF.symm ▸ Set.mem_univ _
  obtain ⟨z₀, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := P.1) (g := F.σ) (IsLocalRing.closedPoint k) w hw.symm
  haveI : Nonempty ↥(pullback P.1 F.σ) := ⟨z₀⟩
  obtain ⟨zT, hzT⟩ := exists_pt (pullback.fst P.1 F.σ)
  let y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) F.p := ⟨zT ≫ pullback.snd P.1 F.σ, by
    rw [Category.assoc, ← F.hσ, ← Category.assoc (pullback.snd P.1 F.σ), ← pullback.condition, Category.assoc, P.2,
      Category.comp_id]
    exact hzT⟩
  obtain ⟨ys, hys⟩ := F.repr y
  refine ⟨ys, ?_⟩
  have hyP : mapPt F.σ F.hσ y = P := Subtype.ext (by
    show (zT ≫ pullback.snd P.1 F.σ) ≫ F.σ = P.1
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hzT, Category.id_comp])
  rw [← hyP, hys]
  rfl

end K2
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed.K2.Fam FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed.K2"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k]
    {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)
    (hA : AbelianSchemePropertyBundle k f) (g : ℕ)
    (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g) :
    ∃ (n : ℕ) (C : Fin n → Scheme.{0}) (c : ∀ i : Fin n, C i ⟶ Spec (CommRingCat.of k))
      (ν : ∀ i : Fin n, C i ⟶ A) (hν : ∀ i : Fin n, ν i ≫ f = c i),
      (∀ i : Fin n, IsProper (c i) ∧ SmoothOfRelativeDimension 1 (c i) ∧ IsIntegral (C i)) ∧
      ∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
        ∃ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
          (List.ofFn (fun i : Fin n => mapPt (ν i) (hν i) (y i))).foldr
              (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R)
              (L.one (𝟙 (Spec (CommRingCat.of k)))) = P :=
  K2.main k f L hA g hdim
end
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx
attribute [-instance] AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM
theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_smoothProperCurves_sum_surjective_of_isAlgClosed
    (k : Type) [Field k] [IsAlgClosed k]
    {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)
    (hA : AbelianSchemePropertyBundle k f) (g : ℕ)
    (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g) :
    ∃ (n : ℕ) (C : Fin n → Scheme.{0}) (c : ∀ i : Fin n, C i ⟶ Spec (CommRingCat.of k))
      (ν : ∀ i : Fin n, C i ⟶ A) (hν : ∀ i : Fin n, ν i ≫ f = c i),
      (∀ i : Fin n, IsProper (c i) ∧ SmoothOfRelativeDimension 1 (c i) ∧ IsIntegral (C i)) ∧
      ∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
        ∃ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
          (List.ofFn (fun i : Fin n => mapPt (ν i) (hν i) (y i))).foldr
              (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R)
              (L.one (𝟙 (Spec (CommRingCat.of k)))) = P := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_smoothProperCurves_sum_surjective_of_isAlgClosed.solution
end
