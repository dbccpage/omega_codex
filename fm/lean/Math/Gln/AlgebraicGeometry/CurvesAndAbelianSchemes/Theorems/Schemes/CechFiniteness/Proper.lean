import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasicoherentPresheaves.GenericFreeness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.ShortExactLeft
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.ShortExactMiddle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.ShortExactRight
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.Away.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.IdealFiltration
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.IdealPowerAnnihilates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.DevissageStep
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.IdealPowerQuotientCoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.IdealPowerQuotientQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.IdealPowerQuotientSupport
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.Noetherian.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.Pushforward
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Finiteness.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.StructureSheafIntegral
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih.AlgebraicGeometry TopologicalSpace Opposite"

noncomputable section

section
p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih.AlgebraicGeometry TopologicalSpace Opposite"
namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.map_appLE IsLocallyNoetherian Scheme.basicOpen_res IsProper Scheme.IdealSheafData.coe_support_vanishingIdeal LocallyOfFiniteType.isLocallyNoetherian Scheme.Hom QuasiCompact Scheme.preimage_basicOpen LocallyOfFiniteType Spec IsIntegral Scheme.IdealSheafData.range_subschemeι Scheme Scheme.IdealSheafData.vanishingIdeal QuasiCompact.compactSpace_of_compactSpace IsClosedImmersion IsSeparated IsLocallyNoetherian.component_noetherian IsAffineOpen IsNoetherian Scheme.IdealSheafData Scheme.Hom.appLE_eq_app OModulePresheaf.ker OModulePresheaf.im OModulePresheaf.coker OModulePresheaf.kerImSES OModulePresheaf.imCokerSES OModulePresheaf.pushforward OModulePresheaf.pushforwardUnit Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated OModulePresheaf.Hom Scheme.OrderedAffineCover OModulePresheaf OModulePresheaf.unit Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom OModulePresheaf.exists_basicOpen_sections_free_of_isIntegral OModulePresheaf.cechFinite_of_affSES_left OModulePresheaf.cechFinite_of_affSES_mid OModulePresheaf.cechFinite_of_affSES_right"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "prod fstHom sndHom pow zero restrOpen ker im coker kerImSES imCokerSES pushforward pushforwardUnit Hom res_refl_apply res_res cochain CechFinite IsCoherent IsQuasicoherent SupportedIn unit res res_smul res_refl isScalarTower mk obj res_comp exists_basicOpen_sections_free_of_isIntegral cechFinite_of_affSES_left cechFinite_of_affSES_mid cechFinite_of_affSES_right"
namespace PivotAux
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

theorem support_vanishingIdeal' {V : Scheme.{u}} (Z : Closeds V) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z :=
  SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)

end AlgebraicGeometry.OModulePresheaf.PivotAux
end

set_option autoImplicit false

section

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih.AlgebraicGeometry TopologicalSpace Opposite"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.map_appLE IsLocallyNoetherian Scheme.basicOpen_res IsProper Scheme.IdealSheafData.coe_support_vanishingIdeal LocallyOfFiniteType.isLocallyNoetherian Scheme.Hom QuasiCompact Scheme.preimage_basicOpen LocallyOfFiniteType Spec IsIntegral Scheme.IdealSheafData.range_subschemeι Scheme Scheme.IdealSheafData.vanishingIdeal QuasiCompact.compactSpace_of_compactSpace IsClosedImmersion IsSeparated IsLocallyNoetherian.component_noetherian IsAffineOpen IsNoetherian Scheme.IdealSheafData Scheme.Hom.appLE_eq_app OModulePresheaf.ker OModulePresheaf.im OModulePresheaf.coker OModulePresheaf.kerImSES OModulePresheaf.imCokerSES OModulePresheaf.pushforward OModulePresheaf.pushforwardUnit Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated OModulePresheaf.Hom Scheme.OrderedAffineCover OModulePresheaf OModulePresheaf.unit Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom OModulePresheaf.exists_basicOpen_sections_free_of_isIntegral OModulePresheaf.cechFinite_of_affSES_left OModulePresheaf.cechFinite_of_affSES_mid OModulePresheaf.cechFinite_of_affSES_right"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "prod fstHom sndHom pow zero restrOpen ker im coker kerImSES imCokerSES pushforward pushforwardUnit Hom res_refl_apply res_res cochain CechFinite IsCoherent IsQuasicoherent SupportedIn unit res res_smul res_refl isScalarTower mk obj res_comp exists_basicOpen_sections_free_of_isIntegral cechFinite_of_affSES_left cechFinite_of_affSES_mid cechFinite_of_affSES_right"
namespace PivotAux
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

section KerCoker

variable {F G : OModulePresheaf π} (φ : Hom F G)

theorem isCoherent_ker [IsLocallyNoetherian V] (hF : F.IsCoherent) : (ker φ).IsCoherent := fun U => by
  haveI := hF U
  haveI : IsNoetherianRing Γ(V, U.1) := IsLocallyNoetherian.component_noetherian U
  haveI : _root_.IsNoetherian Γ(V, U.1) (F.obj U.1) := isNoetherian_of_isNoetherianRing_of_finite _ _
  exact Module.Finite.of_injective ((kerImSES φ).inc.appSections U.1) ((kerImSES φ).injective U.1)

theorem isCoherent_coker (hG : G.IsCoherent) : (coker φ).IsCoherent := fun U => by
  haveI := hG U
  exact Module.Finite.of_surjective ((imCokerSES φ).proj.appSections U.1) ((imCokerSES φ).surjective U.1)

theorem isQuasicoherent_coker (hG : G.IsQuasicoherent) (hF : F.IsQuasicoherent) :
    (coker φ).IsQuasicoherent := fun U f => by
  refine ⟨fun x => x.inductionOn' fun x₀ => ?_, fun y => y.inductionOn' fun y₀ hy => ?_⟩
  · obtain ⟨n, y, hy⟩ := (hG U f).1 x₀
    exact ⟨n, Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk hy⟩
  · obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
    obtain ⟨n, w, hw⟩ := (hF U f).1 z
    have h1 : G.res (V.basicOpen_le f) ((f ^ n : Γ(V, U.1)) • y₀ - φ.app U.1 w) = 0 := by
      rw [map_sub, G.res_smul, ← hz, ← φ.app_smul, ← hw]
      exact sub_eq_zero.mpr (φ.naturality_apply (V.basicOpen_le f) w)
    obtain ⟨m, hm⟩ := (hG U f).2 _ h1
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hm
    exact ⟨m + n, (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨(f ^ m : Γ(V, U.1)) • w, (φ.app_smul U.1 _ _).trans hm.symm⟩⟩

theorem isQuasicoherent_ker (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) :
    (ker φ).IsQuasicoherent := fun U f => by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, y', hy'⟩ := (hF U f).1 x.1
    have h1 : G.res (V.basicOpen_le f) (φ.app U.1 y') = 0 := by
      have hnat := φ.naturality_apply (V.basicOpen_le f) y'
      rw [hy', φ.app_smul, LinearMap.mem_ker.mp x.2, smul_zero] at hnat
      exact hnat.symm
    obtain ⟨m, hm⟩ := (hG U f).2 _ h1
    refine ⟨m + n, ⟨(f ^ m : Γ(V, U.1)) • y',
      LinearMap.mem_ker.mpr ((φ.app_smul U.1 _ _).trans hm)⟩, Subtype.ext ?_⟩
    show F.res (V.basicOpen_le f) ((f ^ m : Γ(V, U.1)) • y')
      = (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ (m + n)) • x.1
    rw [F.res_smul, hy', smul_smul, ← map_mul, ← pow_add]
  · exact ((hF U f).2 y.1 (congrArg Subtype.val hy)).imp fun n hn => Subtype.ext hn

end KerCoker

theorem isCoherent_prod {F G : OModulePresheaf π} (hF : F.IsCoherent) (hG : G.IsCoherent) :
    (F.prod G).IsCoherent :=
  fun U => by haveI := hF U; haveI := hG U; exact Module.Finite.prod

theorem isQuasicoherent_prod {F G : OModulePresheaf π} (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) :
    (F.prod G).IsQuasicoherent := fun U f => by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n₁, y₁, hy₁⟩ := (hF U f).1 x.1; obtain ⟨n₂, y₂, hy₂⟩ := (hG U f).1 x.2
    exact ⟨n₁ + n₂, ((f ^ n₂ : Γ(V, U.1)) • y₁, (f ^ n₁ : Γ(V, U.1)) • y₂), Prod.ext
      (show F.res _ ((f ^ n₂ : Γ(V, U.1)) • y₁) = _ • x.1 by
        rw [F.res_smul, hy₁, smul_smul, ← map_mul, ← pow_add, Nat.add_comm])
      (show G.res _ ((f ^ n₁ : Γ(V, U.1)) • y₂) = _ • x.2 by
        rw [G.res_smul, hy₂, smul_smul, ← map_mul, ← pow_add])⟩
  · obtain ⟨n₁, hn₁⟩ := (hF U f).2 y.1 (congrArg Prod.fst hy)
    obtain ⟨n₂, hn₂⟩ := (hG U f).2 y.2 (congrArg Prod.snd hy)
    exact ⟨n₁ + n₂, Prod.ext
      (show (f ^ (n₁ + n₂) : Γ(V, U.1)) • y.1 = 0 by
        rw [Nat.add_comm, pow_add, mul_smul, hn₁, smul_zero])
      (show (f ^ (n₁ + n₂) : Γ(V, U.1)) • y.2 = 0 by
        rw [pow_add, mul_smul, hn₂, smul_zero])⟩

theorem isCoherent_pow {F : OModulePresheaf π} (n : ℕ) (hF : F.IsCoherent) : (F.pow n).IsCoherent :=
  fun U => by haveI := hF U; exact Module.Finite.pi

theorem isQuasicoherent_pow {F : OModulePresheaf π} (n : ℕ) (hF : F.IsQuasicoherent) :
    (F.pow n).IsQuasicoherent := fun U f => by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · choose m y' hy' using fun i => (hF U f).1 (x i)
    refine ⟨∑ i, m i, fun i => (f ^ ((∑ j, m j) - m i) : Γ(V, U.1)) • y' i, funext fun i => ?_⟩
    show F.res _ ((f ^ ((∑ j, m j) - m i) : Γ(V, U.1)) • y' i)
      = (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ ∑ j, m j) • x i
    rw [F.res_smul, hy' i, smul_smul, ← map_mul, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
  · choose m hm using fun i => (hF U f).2 (y i) (congrFun hy i)
    refine ⟨∑ i, m i, funext fun i => show (f ^ ∑ j, m j : Γ(V, U.1)) • y i = 0 from ?_⟩
    rw [show (∑ j, m j) = ((∑ j, m j) - m i) + m i from (Nat.sub_add_cancel
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).symm,
      pow_add, mul_smul, hm i, smul_zero]

theorem isQuasicoherent_restrOpen {F : OModulePresheaf π} (W₀ : V.Opens)
    (isAffineOpen_coverInter : ∀ U : V.affineOpens, IsAffineOpen (U.1 ⊓ W₀)) (hF : F.IsQuasicoherent) :
    (F.restrOpen W₀).IsQuasicoherent := fun U f => by
  have hbo : V.basicOpen ((V.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ W₀ ≤ U.1)).op).hom f)
      = V.basicOpen f ⊓ W₀ := by
    rw [Scheme.basicOpen_res, inf_right_comm, inf_eq_right.mpr (V.basicOpen_le f)]
  obtain ⟨hs, ha⟩ := hF ⟨U.1 ⊓ W₀, isAffineOpen_coverInter U⟩
    ((V.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ W₀ ≤ U.1)).op).hom f)
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · let x₀ : F.obj (V.basicOpen f ⊓ W₀) := x
    obtain ⟨n, y, hy⟩ := hs (F.res hbo.le x₀)
    refine ⟨n, y, show F.res (inf_le_inf_right W₀ (V.basicOpen_le f)) y
      = (V.presheaf.map (homOfLE (inf_le_left : V.basicOpen f ⊓ W₀ ≤ V.basicOpen f)).op).hom
          ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n)) • x₀ from ?_⟩
    have key := congrArg (F.res hbo.ge) hy
    rw [F.res_res, F.res_smul, F.res_res, F.res_refl_apply] at key
    refine key.trans (congrArg (· • x₀) ?_)
    simp only [map_pow, ← CommRingCat.comp_apply, ← V.presheaf.map_comp, ← op_comp, homOfLE_comp]
  · let y₀ : F.obj (U.1 ⊓ W₀) := y
    refine (ha y₀ ?_).imp fun n hn => ?_
    · exact (F.res_res hbo.le (inf_le_inf_right W₀ (V.basicOpen_le f)) y₀).symm.trans
        ((congrArg (F.res hbo.le) (show F.res _ y = 0 from hy)).trans (map_zero _))
    · show (V.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ W₀ ≤ U.1)).op).hom (f ^ n) • y₀ = 0
      rw [map_pow]; exact hn

theorem eq_zero_of_res_basicOpen_eq_zero {F : OModulePresheaf π} (hF : F.IsQuasicoherent)
    (U : V.affineOpens) {ι : Type*} [Fintype ι] (h : ι → Γ(V, U.1))
    (hcov : U.1 ≤ ⨆ j, V.basicOpen (h j)) (x : F.obj U.1)
    (hx : ∀ j, F.res (V.basicOpen_le (h j)) x = 0) : x = 0 := by
  choose n hn using fun j => (hF U (h j)).2 x (hx j)
  have hspan : Ideal.span (Set.range fun j => (h j) ^ (n j + 1)) = ⊤ := by
    rw [← U.2.self_le_iSup_basicOpen_iff]
    exact (hcov.trans (iSup_mono fun j =>
        (V.basicOpen_pow (h j) (n j).succ_pos).ge)).trans
      (iSup_le fun j => le_iSup_of_le ⟨_, j, rfl⟩ le_rfl)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : Γ(V, U.1)) ∈ Ideal.span _ from hspan ▸ Submodule.mem_top)
  calc x = (1 : Γ(V, U.1)) • x := (one_smul _ x).symm
    _ = (∑ j, c j * (h j) ^ (n j + 1)) • x := by rw [hc]
    _ = ∑ j, c j • ((h j) ^ (n j + 1) • x) := by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    _ = 0 := Finset.sum_eq_zero fun j _ => by
        rw [pow_succ', mul_smul, hn j, smul_zero, smul_zero]

theorem isNoetherian_of_isProper [IsNoetherianRing R] (π : V ⟶ Spec (.of R)) [IsProper π] :
    IsNoetherian V := by
  haveI : LocallyOfFiniteType π := inferInstance
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of R)) := inferInstance
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian π
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

section PushUnit

variable {Z : Scheme.{u}} (i : Z ⟶ V) [IsClosedImmersion i]

theorem isCoherent_pushforwardUnit : (pushforwardUnit π i).IsCoherent := fun U => by
  show @Module.Finite Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) _ _
    (Module.compHom _ (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom)
  letI : Algebra Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) := (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x =>
    (i.app_surjective U.1 U.2 x).imp fun a ha =>
      show (i.appLE U.1 _ le_rfl).hom a = x by rw [Scheme.Hom.appLE_eq_app]; exact ha

theorem isQuasicoherent_unit (π : V ⟶ Spec (.of R)) : (unit π).IsQuasicoherent := by
  intro U f
  haveI := U.2.isLocalization_basicOpen f
  refine ⟨fun x₀ => ?_, fun y hy => ?_⟩
  · let x : Γ(V, V.basicOpen f) := x₀
    obtain ⟨⟨y, _, n, rfl⟩, hxy⟩ :=
      IsLocalization.surj (S := Γ(V, V.basicOpen f)) (.powers f) x
    exact ⟨n, y, hxy.symm.trans (mul_comm x _)⟩
  · obtain ⟨⟨_, n, rfl⟩, hc⟩ :=
      (IsLocalization.map_eq_zero_iff (S := Γ(V, V.basicOpen f)) (.powers f) y).mp hy
    exact ⟨n, hc⟩

theorem isQuasicoherent_pushforwardUnit : (pushforwardUnit π i).IsQuasicoherent := fun U f => by
  let S := unit (i ≫ π)
  set g : Γ(Z, i ⁻¹ᵁ U.1) := (i.app U.1).hom f with hg_def
  have hbo : i ⁻¹ᵁ V.basicOpen f = Z.basicOpen g := Scheme.preimage_basicOpen i f
  obtain ⟨hs, ha⟩ := isQuasicoherent_unit (i ≫ π) ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ g
  have hpow : ∀ n (y : Γ(Z, i ⁻¹ᵁ U.1)),
      (f ^ n : Γ(V, U.1)) • (show (pushforwardUnit π i).obj U.1 from y) = g ^ n * y := fun n y => by
    show (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom (f ^ n) * y = _
    rw [map_pow, Scheme.Hom.appLE_eq_app]
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · let x₀ : Γ(Z, i ⁻¹ᵁ V.basicOpen f) := x
    obtain ⟨n, y, hny⟩ := hs (S.res hbo.ge x₀)
    refine ⟨n, y, ?_⟩
    have key := congrArg (S.res hbo.le) hny
    rw [S.res_res, S.res_smul, S.res_res, S.res_refl_apply] at key
    show S.res ((Opens.map i.base).monotone (V.basicOpen_le f)) y
      = (i.appLE (V.basicOpen f) (i ⁻¹ᵁ V.basicOpen f) le_rfl).hom
          ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n)) * x₀
    refine key.trans ?_
    congr 1
    rw [← CommRingCat.comp_apply (f := V.presheaf.map _), Scheme.Hom.map_appLE,
      ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp, map_pow,
      map_pow]
    congr 1
  · refine (ha y ?_).imp fun n hn => (hpow n y).trans hn
    refine (S.res_res hbo.ge ((Opens.map i.base).monotone (V.basicOpen_le f)) y).symm.trans ?_
    exact (congrArg (S.res hbo.ge)
      (show S.res ((Opens.map i.base).monotone (V.basicOpen_le f)) y = 0 from hy)).trans
        (map_zero _)

end PushUnit

end AlgebraicGeometry.OModulePresheaf.PivotAux

end

set_option autoImplicit false

section

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih.AlgebraicGeometry TopologicalSpace Opposite"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.map_appLE IsLocallyNoetherian Scheme.basicOpen_res IsProper Scheme.IdealSheafData.coe_support_vanishingIdeal LocallyOfFiniteType.isLocallyNoetherian Scheme.Hom QuasiCompact Scheme.preimage_basicOpen LocallyOfFiniteType Spec IsIntegral Scheme.IdealSheafData.range_subschemeι Scheme Scheme.IdealSheafData.vanishingIdeal QuasiCompact.compactSpace_of_compactSpace IsClosedImmersion IsSeparated IsLocallyNoetherian.component_noetherian IsAffineOpen IsNoetherian Scheme.IdealSheafData Scheme.Hom.appLE_eq_app OModulePresheaf.ker OModulePresheaf.im OModulePresheaf.coker OModulePresheaf.kerImSES OModulePresheaf.imCokerSES OModulePresheaf.pushforward OModulePresheaf.pushforwardUnit Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated OModulePresheaf.Hom Scheme.OrderedAffineCover OModulePresheaf OModulePresheaf.unit Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom OModulePresheaf.exists_basicOpen_sections_free_of_isIntegral OModulePresheaf.cechFinite_of_affSES_left OModulePresheaf.cechFinite_of_affSES_mid OModulePresheaf.cechFinite_of_affSES_right"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "prod fstHom sndHom pow zero restrOpen ker im coker kerImSES imCokerSES pushforward pushforwardUnit Hom res_refl_apply res_res cochain CechFinite IsCoherent IsQuasicoherent SupportedIn unit res res_smul res_refl isScalarTower mk obj res_comp exists_basicOpen_sections_free_of_isIntegral cechFinite_of_affSES_left cechFinite_of_affSES_mid cechFinite_of_affSES_right"
namespace PivotAux
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

theorem cechFinite_pow [IsNoetherianRing R] [IsSeparated π] (K : V.OrderedAffineCover)
    {F : OModulePresheaf π} (n : ℕ) (hF : F.CechFinite K) : (F.pow n).CechFinite K := by
  induction n with
  | zero =>
    have hC : ∀ q, Subsingleton ((F.pow 0).cochain K q) :=
      fun q => ⟨fun a b => funext fun s => funext fun k => k.elim0⟩
    exact ⟨(haveI := hC 0; ⟨⟨∅, Subsingleton.elim _ _⟩⟩),
      fun i => (haveI := hC (i + 1); ⟨⟨∅, Subsingleton.elim _ _⟩⟩)⟩
  | succ m ih =>
    let ιapp : ∀ U : V.affineOpens, (F.pow m).obj U.1 →ₗ[R] (F.pow (m + 1)).obj U.1 :=
      fun U => LinearMap.pi fun k =>
        Fin.lastCases (0 : (Fin m → F.obj U.1) →ₗ[R] F.obj U.1) (fun j => LinearMap.proj j) k
    have hlast : ∀ (U : V.affineOpens) (g : (F.pow m).obj U.1), ιapp U g (Fin.last m) = 0 := by
      intro U g
      change (Fin.lastCases (0 : (Fin m → F.obj U.1) →ₗ[R] F.obj U.1)
        (fun j => LinearMap.proj j) (Fin.last m) : _ →ₗ[R] _) g = 0
      rw [Fin.lastCases_last]; rfl
    have hcast : ∀ (U : V.affineOpens) (g : (F.pow m).obj U.1) (j : Fin m),
        ιapp U g j.castSucc = (g : Fin m → F.obj U.1) j := by
      intro U g j
      change (Fin.lastCases (0 : (Fin m → F.obj U.1) →ₗ[R] F.obj U.1)
        (fun j => LinearMap.proj j) j.castSucc : _ →ₗ[R] _) g = g j
      rw [Fin.lastCases_castSucc]; rfl
    refine cechFinite_of_affSES_mid
      { inc :=
          { app := ιapp
            app_smul := fun U a g => funext fun k => by
              refine Fin.lastCases ?_ (fun j => ?_) k
              · rw [show (a • ιapp U g) (Fin.last m) = a • ιapp U g (Fin.last m) from rfl,
                  hlast U (a • g), hlast U g, smul_zero]
              · rw [show (a • ιapp U g) j.castSucc = a • ιapp U g j.castSucc from rfl,
                  hcast U (a • g) j, hcast U g j]; rfl
            naturality := fun {U U'} h => LinearMap.ext fun g => funext fun k => by
              refine Fin.lastCases ?_ (fun j => ?_) k
              · rw [LinearMap.comp_apply, LinearMap.comp_apply,
                  show (F.pow (m + 1)).res h (ιapp U' g) (Fin.last m)
                    = F.res h (ιapp U' g (Fin.last m)) from rfl,
                  hlast U, hlast U', map_zero]
              · rw [LinearMap.comp_apply, LinearMap.comp_apply,
                  show (F.pow (m + 1)).res h (ιapp U' g) j.castSucc
                    = F.res h (ιapp U' g j.castSucc) from rfl,
                  hcast U, hcast U']; rfl }
        proj :=
          { app := fun U => LinearMap.proj (R := R) (φ := fun _ : Fin (m + 1) => F.obj U.1)
              (Fin.last m)
            app_smul := fun U a x => rfl
            naturality := fun {U U'} h => rfl }
        injective := fun U g g' hgg' => funext fun j =>
          (hcast U g j).symm.trans ((congrFun hgg' j.castSucc).trans (hcast U g' j))
        surjective := fun U x => ⟨fun _ => x, rfl⟩
        exact := fun U => le_antisymm
          (LinearMap.range_le_ker_iff.mpr (LinearMap.ext fun g => hlast U g))
          (fun g hg => ⟨fun j => g j.castSucc, funext fun k => Fin.lastCases
            ((hlast U _).trans (LinearMap.mem_ker.mp hg).symm)
            (fun j => hcast U _ j) k⟩) } K ih hF

end AlgebraicGeometry.OModulePresheaf.PivotAux

end

end

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
open _root_.AlgebraicGeometry.OModulePresheaf _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih.AlgebraicGeometry.OModulePresheaf in

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π]
    (K : V.OrderedAffineCover) {Z₀ : TopologicalSpace.Closeds V} (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (hO : (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).CechFinite K)
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
      G.CechFinite K)
    (H : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hc : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι H).IsCoherent)
    (hq : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι H).IsQuasicoherent) :
    (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι H).CechFinite K := by
  haveI : IsSeparated π := inferInstance
  haveI : IsNoetherian V := PivotAux.isNoetherian_of_isProper π
  haveI : IsLocallyNoetherian V := inferInstance
  let Z₀S := (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme
  let iZ := (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
  let G : OModulePresheaf π := OModulePresheaf.pushforward π iZ H
  let O : OModulePresheaf π := OModulePresheaf.pushforwardUnit π iZ
  haveI := hint
  haveI : IsProper (iZ ≫ π) := inferInstance
  have hOc : O.IsCoherent := PivotAux.isCoherent_pushforwardUnit iZ
  have hOq : O.IsQuasicoherent := PivotAux.isQuasicoherent_pushforwardUnit iZ
  show G.CechFinite K

  obtain ⟨r, Z₁, hZ₁_lt, P, hPc, hPq, α, β, hαbij, hβbij⟩ :
      ∃ (r : ℕ) (Z₁ : Closeds V), Z₁ < Z₀ ∧
        ∃ (P : OModulePresheaf π), P.IsCoherent ∧ P.IsQuasicoherent ∧
        ∃ (α : OModulePresheaf.Hom P G) (β : OModulePresheaf.Hom P (O.pow r)),
          (∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Z₁ = ∅ →
            Function.Bijective (α.app U.1)) ∧
          (∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Z₁ = ∅ →
            Function.Bijective (β.app U.1)) := by

    obtain ⟨U₀, f, hW₀Z, r, y, hψbij⟩ :=
      AlgebraicGeometry.OModulePresheaf.exists_basicOpen_sections_free_of_isIntegral π hZ₀ hint H hc hq
    set W₀ := V.basicOpen f
    have hW₀U₀ : W₀ ≤ U₀.1 := V.basicOpen_le f
    set Z₁ : Closeds V := ⟨(Z₀ : Set V) \ W₀, Z₀.2.sdiff W₀.2⟩
    have hZ₁_lt : Z₁ < Z₀ := ⟨fun x hx => hx.1,
      fun h => let ⟨x, hxW, hxZ⟩ := hW₀Z; (h hxZ).2 hxW⟩
    set Or := O.pow r

    let ψ₀ : ∀ (W : V.Opens), W ≤ U₀.1 → Or.obj W →ₗ[R] G.obj W := fun W hWU =>
      letI := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W)
      haveI := H.isScalarTower (iZ ⁻¹ᵁ W)
      ∑ i, ({ toFun := fun mm => (mm i : Γ(Z₀S, iZ ⁻¹ᵁ W)) •
                H.res ((Opens.map iZ.base).monotone hWU) (y i)
              map_add' := fun a b => add_smul _ _ _
              map_smul' := fun c a => smul_assoc c _ _ } :
        (Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W)) →ₗ[R] H.obj (iZ ⁻¹ᵁ W))

    have hψ₀_apply : ∀ {W} (hWU : W ≤ U₀.1) (m : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W)),
        ψ₀ W hWU m = ∑ i, m i • H.res ((Opens.map iZ.base).monotone hWU) (y i) :=
      fun {W} hWU m => by
        letI := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W)
        exact LinearMap.sum_apply (M₂ := H.obj (iZ ⁻¹ᵁ W)) _ _ m

    have hψ₀_Γlin : ∀ {W} (hWU : W ≤ U₀.1) (b : Γ(V, W)) (m : Or.obj W),
        ψ₀ W hWU (b • m) = b • ψ₀ W hWU m := fun {W} hWU b m => by
      letI := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W)
      let m' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W) := m
      let bm' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W) := b • m
      refine (hψ₀_apply hWU bm').trans
        (Eq.trans ?_ (congrArg (b • ·) (hψ₀_apply hWU m').symm))
      show (∑ i, bm' i • H.res ((Opens.map iZ.base).monotone hWU) (y i) : H.obj (iZ ⁻¹ᵁ W))
        = (iZ.appLE W (iZ ⁻¹ᵁ W) le_rfl).hom b
            • ∑ i, m' i • H.res ((Opens.map iZ.base).monotone hWU) (y i)
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_smul _ (m' i) _
    have hψ₀_nat : ∀ {W W' : V.Opens} (hWW' : W ≤ W') (hW'U : W' ≤ U₀.1) (m : Or.obj W'),
        G.res hWW' (ψ₀ W' hW'U m) = ψ₀ W (hWW'.trans hW'U) (Or.res hWW' m) :=
      fun {W W'} hWW' hW'U m => by
        letI := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W')
        letI := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W)
        let m' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W') := m
        let rm' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W) := Or.res hWW' m
        refine (congrArg (G.res hWW') (hψ₀_apply hW'U m')).trans
          (Eq.trans ?_ (hψ₀_apply (hWW'.trans hW'U) rm').symm)
        show (H.res ((Opens.map iZ.base).monotone hWW')
              (∑ i, m' i • H.res ((Opens.map iZ.base).monotone hW'U) (y i)) : H.obj (iZ ⁻¹ᵁ W))
          = ∑ i, rm' i • H.res ((Opens.map iZ.base).monotone (hWW'.trans hW'U)) (y i)
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (H.res_smul ((Opens.map iZ.base).monotone hWW') (m' i) _).trans
            (congrArg (rm' i • ·) (LinearMap.congr_fun (H.res_comp _ _).symm (y i)))
    let δapp : ∀ U : V.Opens, G.obj U × Or.obj U →ₗ[R] G.obj (U ⊓ W₀) := fun U =>
      (G.res (inf_le_left : U ⊓ W₀ ≤ U)).comp (LinearMap.fst R _ _) -
        (ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀)).comp
          ((Or.res (inf_le_left : U ⊓ W₀ ≤ U)).comp (LinearMap.snd R _ _))
    have hδapp_apply : ∀ (U : V.Opens) (xm : (G.prod Or).obj U),
        δapp U xm = G.res inf_le_left xm.1
          - ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀) (Or.res inf_le_left xm.2) := fun U xm => rfl
    let δ : OModulePresheaf.Hom (G.prod Or)
        (G.restrOpen W₀) :=
      { app := δapp
        app_smul := fun U a xm =>
          (congrArg₂ (· - ·) (G.res_smul inf_le_left a xm.1)
            ((congrArg (ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀))
              (Or.res_smul inf_le_left a xm.2)).trans
              (hψ₀_Γlin (inf_le_right.trans hW₀U₀) _ _))).trans
            (smul_sub ((V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom a)
              (G.res inf_le_left xm.1)
              (ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀) (Or.res inf_le_left xm.2))).symm
        naturality := fun {U U'} h => LinearMap.ext fun xm =>
          (congrArg₂ (· - ·)
            ((LinearMap.congr_fun (G.res_comp inf_le_left h).symm xm.1).trans
              (LinearMap.congr_fun (G.res_comp (inf_le_inf_right W₀ h) inf_le_left) xm.1))
            ((congrArg (ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀))
              ((LinearMap.congr_fun (Or.res_comp inf_le_left h).symm xm.2).trans
                (LinearMap.congr_fun
                  (Or.res_comp (inf_le_inf_right W₀ h) inf_le_left) xm.2))).trans
              (hψ₀_nat (inf_le_inf_right W₀ h) (inf_le_right.trans hW₀U₀)
                (Or.res inf_le_left xm.2)).symm)).trans
            (map_sub (G.res (inf_le_inf_right W₀ h)) _ _).symm }
    let P := OModulePresheaf.ker δ
    let ιP := (OModulePresheaf.kerImSES δ).inc
    let α := (G.fstHom Or).comp ιP
    let β := (G.sndHom Or).comp ιP

    have hαβbij : ∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Z₁ = ∅ →
        Function.Bijective (α.app U.1) ∧ Function.Bijective (β.app U.1) := fun U hU => by
      have hrange : Set.range iZ.base = (Z₀ : Set V) :=
        (Scheme.IdealSheafData.range_subschemeι _).trans
          (congrArg SetLike.coe (PivotAux.support_vanishingIdeal' Z₀))
      have hpre_le : iZ ⁻¹ᵁ U.1 ≤ iZ ⁻¹ᵁ (U.1 ⊓ W₀) := fun z hz =>
        ⟨hz, not_not.mp fun hnw => Set.eq_empty_iff_forall_notMem.mp hU (iZ.base z)
          ⟨hz, hrange ▸ Set.mem_range_self z, hnw⟩⟩

      have hGres_bij : Function.Bijective (G.res (inf_le_left : U.1 ⊓ W₀ ≤ U.1)) := by
        change Function.Bijective (H.res _)
        exact ⟨Function.LeftInverse.injective (g := H.res hpre_le) fun a =>
            LinearMap.congr_fun ((H.res_comp hpre_le _).symm.trans (H.res_refl _)) a,
          Function.RightInverse.surjective (g := H.res hpre_le) fun a =>
            LinearMap.congr_fun ((H.res_comp _ hpre_le).symm.trans (H.res_refl _)) a⟩
      have hOrres_bij : Function.Bijective (Or.res (inf_le_left : U.1 ⊓ W₀ ≤ U.1)) := by
        let S := OModulePresheaf.unit (iZ ≫ π)
        have hSbij : Function.Bijective (S.res
            ((Opens.map iZ.base).monotone (inf_le_left : U.1 ⊓ W₀ ≤ U.1))) :=
          ⟨Function.LeftInverse.injective (g := S.res hpre_le) fun a =>
              LinearMap.congr_fun ((S.res_comp hpre_le _).symm.trans (S.res_refl _)) a,
            Function.RightInverse.surjective (g := S.res hpre_le) fun a =>
              LinearMap.congr_fun ((S.res_comp _ hpre_le).symm.trans (S.res_refl _)) a⟩
        exact ⟨fun a b hab => funext fun i => hSbij.1 (congrFun hab i),
          fun c => ⟨fun i => (hSbij.2 (c i)).choose, funext fun i => (hSbij.2 (c i)).choose_spec⟩⟩

      have hψ₀_bij : Function.Bijective (ψ₀ (U.1 ⊓ W₀) (inf_le_right.trans hW₀U₀)) :=
        (funext (hψ₀_apply (W := U.1 ⊓ W₀) (inf_le_right.trans hW₀U₀)) :
            ⇑(ψ₀ (U.1 ⊓ W₀) (inf_le_right.trans hW₀U₀)) = _).symm ▸
          hψbij (U.1 ⊓ W₀) inf_le_right (Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π U.2 (U₀.2.basicOpen f))
      have hψOr_bij := hψ₀_bij.comp hOrres_bij
      have hδeq : ∀ (p : P.obj U.1), G.res inf_le_left p.1.1
          = ψ₀ (U.1 ⊓ W₀) (inf_le_right.trans hW₀U₀) (Or.res inf_le_left p.1.2) := fun p =>
        sub_eq_zero.mp (LinearMap.mem_ker.mp p.2)
      refine ⟨⟨fun p₁ p₂ hp => Subtype.ext (Prod.ext hp (hψOr_bij.1
          ((hδeq p₁).symm.trans ((congrArg (G.res inf_le_left) (show p₁.1.1 = p₂.1.1 from hp)).trans
            (hδeq p₂))))), fun x =>
          let ⟨m, hm⟩ := hψOr_bij.2 (G.res inf_le_left x)
          ⟨⟨(x, m), LinearMap.mem_ker.mpr (sub_eq_zero.mpr hm.symm)⟩, rfl⟩⟩,
        ⟨fun p₁ p₂ hp => Subtype.ext (Prod.ext (hGres_bij.1
          ((hδeq p₁).trans ((congrArg _ (congrArg (Or.res inf_le_left)
            (show p₁.1.2 = p₂.1.2 from hp))).trans (hδeq p₂).symm))) hp), fun m =>
          let ⟨x, hx⟩ := hGres_bij.2 (ψ₀ _ (inf_le_right.trans hW₀U₀) (Or.res inf_le_left m))
          ⟨⟨(x, m), LinearMap.mem_ker.mpr (sub_eq_zero.mpr hx)⟩, rfl⟩⟩⟩

    have isAffineOpen_coverInter : ∀ U : V.affineOpens, IsAffineOpen (U.1 ⊓ W₀) := fun U =>
      Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π U.2 (U₀.2.basicOpen f)
    exact ⟨r, Z₁, hZ₁_lt, P,
      PivotAux.isCoherent_ker δ (PivotAux.isCoherent_prod hc
        (PivotAux.isCoherent_pow r hOc)),
      PivotAux.isQuasicoherent_ker δ (PivotAux.isQuasicoherent_prod hq
        (PivotAux.isQuasicoherent_pow r hOq)) (PivotAux.isQuasicoherent_restrOpen W₀ isAffineOpen_coverInter hq),
      α, β, fun U hU => (hαβbij U hU).1, fun U hU => (hαβbij U hU).2⟩
  have hOr : (O.pow r).CechFinite K :=
    PivotAux.cechFinite_pow K r hO
  have hOrc : (O.pow r).IsCoherent :=
    PivotAux.isCoherent_pow r hOc
  have hOrq : (O.pow r).IsQuasicoherent :=
    PivotAux.isQuasicoherent_pow r hOq

  have hflk : ∀ {F' G' : OModulePresheaf π} (φ : OModulePresheaf.Hom F' G')
      (_ : F'.IsCoherent) (_ : F'.IsQuasicoherent)
      (_ : G'.IsCoherent) (_ : G'.IsQuasicoherent)
      (_ : ∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Z₁ = ∅ →
        Function.Bijective (φ.app U.1)),
      (OModulePresheaf.ker φ).CechFinite K ∧
        (OModulePresheaf.coker φ).CechFinite K := by
    intro F' G' φ hF'c hF'q hG'c hG'q hbij
    exact ⟨ih Z₁ hZ₁_lt _ (PivotAux.isCoherent_ker φ hF'c)
        (PivotAux.isQuasicoherent_ker φ hF'q hG'q)
        (fun U hU => ⟨fun a b => Subtype.ext ((hbij U hU).1 (a.2.trans b.2.symm))⟩),
      ih Z₁ hZ₁_lt _ (PivotAux.isCoherent_coker φ hG'c)
        (PivotAux.isQuasicoherent_coker φ hG'q hF'q)
        (fun U hU => Submodule.Quotient.subsingleton_iff.mpr
          (LinearMap.range_eq_top.mpr (hbij U hU).2))⟩

  obtain ⟨hkβ, hcβ⟩ := hflk β hPc hPq hOrc hOrq hβbij
  have himβ : (OModulePresheaf.im β).CechFinite K :=
    OModulePresheaf.cechFinite_of_affSES_left (OModulePresheaf.imCokerSES β).toAffSES K hOr hcβ
  have hP : P.CechFinite K :=
    OModulePresheaf.cechFinite_of_affSES_mid (OModulePresheaf.kerImSES β).toAffSES K hkβ himβ
  obtain ⟨hkα, hcα⟩ := hflk α hPc hPq hc hq hαbij
  have himα : (OModulePresheaf.im α).CechFinite K :=
    OModulePresheaf.cechFinite_of_affSES_right (OModulePresheaf.kerImSES α).toAffSES K hkα hP
  exact OModulePresheaf.cechFinite_of_affSES_mid (OModulePresheaf.imCokerSES α).toAffSES K himα hcα
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_of_isIntegral_of_ih
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π]
    (K : V.OrderedAffineCover) {Z₀ : TopologicalSpace.Closeds V} (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (hO : (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).CechFinite K)
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
      G.CechFinite K)
    (H : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hc : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι H).IsCoherent)
    (hq : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι H).IsQuasicoherent) :
    (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι H).CechFinite K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_forall_cechFinite_idealPowQuot

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_forall_cechFinite_idealPowQuot.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsLocallyNoetherian Spec Scheme Scheme.IdealSheafData.vanishingIdeal IsSeparated Scheme.IdealSheafData OModulePresheaf.idealPowQuot OModulePresheaf.zero OModulePresheaf OModulePresheaf.cochain OModulePresheaf.CechFinite OModulePresheaf.IsCoherent OModulePresheaf.IsQuasicoherent OModulePresheaf.SupportedIn OModulePresheaf.exists_idealPowSub_eq_bot OModulePresheaf.cechFinite_of_affSES_mid OModulePresheaf.cechFinite_of_affSES_right"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "idealPowSub idealPow idealPowSub_antitone idealPowQuot idealPowSES idealPowZeroSES zero AffSES cochain CechFinite IsCoherent IsQuasicoherent SupportedIn exists_idealPowSub_eq_bot cechFinite_of_affSES_mid cechFinite_of_affSES_right"
namespace G4T
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

universe u

section Wrappers
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
  {F₁ F₂ F₃ : OModulePresheaf π}
theorem cechFinite_of_affSES_mid' (K : V.OrderedAffineCover) (S : AffSES F₁ F₂ F₃) (h₁ : F₁.CechFinite K)
    (h₃ : F₃.CechFinite K) : F₂.CechFinite K := OModulePresheaf.cechFinite_of_affSES_mid S K h₁ h₃
theorem cechFinite_of_affSES_right' (K : V.OrderedAffineCover) (S : AffSES F₁ F₂ F₃) (h₁ : F₁.CechFinite K)
    (h₂ : F₂.CechFinite K) : F₃.CechFinite K := OModulePresheaf.cechFinite_of_affSES_right S K h₁ h₂
end Wrappers

section ZeroBase

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem cechFinite_zero (K : V.OrderedAffineCover) :
    OModulePresheaf.CechFinite (K := K) (OModulePresheaf.zero π) := by
  have hCF : ∀ q, Subsingleton
      (OModulePresheaf.cochain (OModulePresheaf.zero π) K q) :=
    fun q => ⟨fun a b => funext fun s => Subsingleton.elim _ _⟩
  exact ⟨(haveI := hCF 0; ⟨⟨∅, Subsingleton.elim _ _⟩⟩),
    fun i => (haveI := hCF (i + 1); ⟨⟨∅, Subsingleton.elim _ _⟩⟩)⟩

theorem cechFinite_idealPow_of_forall_subsingleton [IsSeparated π]
    (K : V.OrderedAffineCover) (I : V.IdealSheafData) (F : OModulePresheaf π) (N : ℕ)
    (hN : ∀ (q : ℕ) (s : K.Idx q),
      idealPowSub π I F N (K.inter s) = ⊥) :
    OModulePresheaf.CechFinite (K := K) (idealPow π I F N) := by
  have hCF : ∀ q, Subsingleton
      (OModulePresheaf.cochain (idealPow π I F N) K q) := fun q => by
    refine ⟨fun a b => funext fun s => Subtype.ext ?_⟩
    have hav := (Submodule.mem_bot R).mp (hN q s ▸ (a s).2 :
      (idealPowSub π I F N (K.inter s)).subtype (a s) ∈ ⊥)
    have hbv := (Submodule.mem_bot R).mp (hN q s ▸ (b s).2 :
      (idealPowSub π I F N (K.inter s)).subtype (b s) ∈ ⊥)
    exact hav.trans hbv.symm
  exact ⟨(haveI := hCF 0; ⟨⟨∅, Subsingleton.elim _ _⟩⟩),
    fun i => (haveI := hCF (i + 1); ⟨⟨∅, Subsingleton.elim _ _⟩⟩)⟩

theorem exists_cechFinite_idealPow [IsSeparated π] [IsLocallyNoetherian V]
    (K : V.OrderedAffineCover) (Y : Closeds V) (F : OModulePresheaf π)
    (hFc : OModulePresheaf.IsCoherent F) (hFq : OModulePresheaf.IsQuasicoherent F)
    (hFs : OModulePresheaf.SupportedIn F Y) :
    ∃ N, OModulePresheaf.CechFinite (K := K)
      (idealPow π (Scheme.IdealSheafData.vanishingIdeal Y) F N) := by

  let T : Type u := Σ q : Fin (Fintype.card K.ι), K.Idx q
  haveI : Fintype T := inferInstance
  choose Nqs hNqs using fun t : T => OModulePresheaf.exists_idealPowSub_eq_bot π Y F hFc hFq hFs
    ⟨K.inter t.2, K.isAffineOpen_inter π t.2⟩
  refine ⟨Finset.univ.sup Nqs,
    cechFinite_idealPow_of_forall_subsingleton π K _ F _ fun q s => ?_⟩

  rcases lt_or_ge q (Fintype.card K.ι) with hq | hq
  · exact le_bot_iff.mp
      ((hNqs ⟨⟨q, hq⟩, s⟩).symm ▸ idealPowSub_antitone π _ F
        (Finset.le_sup (Finset.mem_univ (⟨⟨q, hq⟩, s⟩ : T))) _)
  · have hcard := Fintype.card_le_of_injective s.1 s.2.injective
    rw [Fintype.card_fin] at hcard; omega

theorem cechFinite_of_forall_cechFinite_idealPowQuot [IsNoetherianRing R] [IsSeparated π]
    [IsLocallyNoetherian V] (K : V.OrderedAffineCover) (Y : Closeds V) (F : OModulePresheaf π)
    (hFc : OModulePresheaf.IsCoherent F) (hFq : OModulePresheaf.IsQuasicoherent F)
    (hFs : OModulePresheaf.SupportedIn F Y)
    (hStep : ∀ k, OModulePresheaf.CechFinite (K := K)
      (idealPowQuot π (Scheme.IdealSheafData.vanishingIdeal Y) F k)) :
    OModulePresheaf.CechFinite (K := K) F := by
  set I := Scheme.IdealSheafData.vanishingIdeal Y
  obtain ⟨N, hN⟩ := exists_cechFinite_idealPow π K Y F hFc hFq hFs

  have hSmul : ∀ j, OModulePresheaf.CechFinite (K := K)
      (idealPow π I F (N - j)) := fun j => by
    induction j with
    | zero => simpa using hN
    | succ j ih =>
      rcases Nat.lt_or_ge j N with hj | hj
      · have heq : N - j = (N - (j + 1)) + 1 := by omega
        exact cechFinite_of_affSES_mid' K
          (idealPowSES π I F (N - (j + 1))) (heq ▸ ih) (hStep _)
      · rw [Nat.sub_eq_zero_of_le (Nat.le_succ_of_le hj)]
        rw [Nat.sub_eq_zero_of_le hj] at ih; exact ih
  exact cechFinite_of_affSES_right' K
    (idealPowZeroSES π I F)
    (cechFinite_zero π K) (by simpa using hSmul N)

end ZeroBase

end AlgebraicGeometry.OModulePresheaf.G4T

end

universe u

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_forall_cechFinite_idealPowQuot.AlgebraicGeometry in
theorem solution {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π] [IsLocallyNoetherian V] (K : V.OrderedAffineCover) (Y : TopologicalSpace.Closeds V) (F : OModulePresheaf π) (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent) (hFs : F.SupportedIn Y) (hStep : ∀ k, (OModulePresheaf.idealPowQuot π (Scheme.IdealSheafData.vanishingIdeal Y) F k).CechFinite K) : F.CechFinite K :=
  AlgebraicGeometry.OModulePresheaf.G4T.cechFinite_of_forall_cechFinite_idealPowQuot π K Y F hFc hFq hFs hStep
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_forall_cechFinite_idealPowQuot
end FermatProofs
end
section

open AlgebraicGeometry

universe u
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_of_forall_cechFinite_idealPowQuot {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π] [IsLocallyNoetherian V] (K : V.OrderedAffineCover) (Y : TopologicalSpace.Closeds V) (F : OModulePresheaf π) (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent) (hFs : F.SupportedIn Y) (hStep : ∀ k, (OModulePresheaf.idealPowQuot π (Scheme.IdealSheafData.vanishingIdeal Y) F k).CechFinite K) : F.CechFinite K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_forall_cechFinite_idealPowQuot.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_forall_integral

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_forall_integral.AlgebraicGeometry TopologicalSpace Opposite"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsLocallyNoetherian IsProper LocallyOfFiniteType.isLocallyNoetherian QuasiCompact LocallyOfFiniteType Spec IsIntegral Scheme Scheme.IdealSheafData.vanishingIdeal QuasiCompact.compactSpace_of_compactSpace IsSeparated IsNoetherian Scheme.IdealSheafData OModulePresheaf.IdealAnnihilates OModulePresheaf.idealAnnihilates_idealPowQuot OModulePresheaf.pushforward OModulePresheaf.pushforwardUnit Scheme.OrderedAffineCover.isAffineOpen_inter Scheme.OrderedAffineCover OModulePresheaf OModulePresheaf.cechFinite_iff OModulePresheaf.hasDevissageStep OModulePresheaf.cechFinite_pushforward_of_isIntegral_of_ih OModulePresheaf.cechFinite_of_forall_cechFinite_idealPowQuot OModulePresheaf.isCoherent_idealPowQuot OModulePresheaf.isQuasicoherent_idealPowQuot OModulePresheaf.supportedIn_idealPowQuot OModulePresheaf.cechFinite_of_affSES_mid"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "IdealAnnihilates idealAnnihilates_idealPowQuot pushforward pushforwardUnit cochain CechFinite cechFinite_iff IsCoherent IsQuasicoherent SupportedIn hasDevissageStep cechFinite_pushforward_of_isIntegral_of_ih cechFinite_of_forall_cechFinite_idealPowQuot isCoherent_idealPowQuot isQuasicoherent_idealPowQuot supportedIn_idealPowQuot cechFinite_of_affSES_mid"
namespace Driver
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

theorem isNoetherian_of_isProper [IsNoetherianRing R] (π : V ⟶ Spec (.of R)) [IsProper π] : IsNoetherian V := by
  haveI : LocallyOfFiniteType π := inferInstance
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of R)) := inferInstance
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian π
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

theorem cechFinite_of_supportedIn_empty (π : V ⟶ Spec (.of R)) [IsSeparated π] (K : V.OrderedAffineCover)
    (F : OModulePresheaf π) {Y : Closeds V} (hY : (Y : Set V) = ∅) (hFs : F.SupportedIn Y) : F.CechFinite K := by
  have hCF : ∀ q, Subsingleton (F.cochain K q) := fun q =>
    ⟨fun a b => funext fun s => @Subsingleton.elim _
      (hFs ⟨_, Scheme.OrderedAffineCover.isAffineOpen_inter π K s⟩ (by rw [hY]; exact Set.inter_empty _)) _ _⟩
  rw [OModulePresheaf.cechFinite_iff]
  refine ⟨?_, fun i => ?_⟩
  · haveI := hCF 0; infer_instance
  · haveI := hCF (i + 1); infer_instance

end AlgebraicGeometry.OModulePresheaf.Driver

open AlgebraicGeometry.OModulePresheaf.Driver in

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π]
    (K : V.OrderedAffineCover)
    (hInt : ∀ Z₀ : TopologicalSpace.Closeds V, (Z₀ : Set V).Nonempty →
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme →
      (∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
        G.CechFinite K) →
      (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).CechFinite K) :
    ∀ (Y : TopologicalSpace.Closeds V) (F : OModulePresheaf π),
      F.IsCoherent → F.IsQuasicoherent → F.SupportedIn Y → F.CechFinite K := by
  haveI : IsSeparated π := inferInstance
  haveI : IsNoetherian V := isNoetherian_of_isProper π
  haveI : IsLocallyNoetherian V := inferInstance
  intro Y
  induction Y using WellFoundedLT.induction with
  | _ Y ihY =>
  intro F hFc hFq hFs
  by_cases hYne : (Y : Set V).Nonempty
  ·
    have hStep : ∀ F' : OModulePresheaf π, F'.IsCoherent → F'.IsQuasicoherent → F'.SupportedIn Y →
        OModulePresheaf.IdealAnnihilates π (Scheme.IdealSheafData.vanishingIdeal Y) F' → F'.CechFinite K := by
      intro F' hFc' hFq' hFs' hAnn'
      obtain ⟨S⟩ := AlgebraicGeometry.OModulePresheaf.hasDevissageStep π F' hFc' hFq' Y hYne hFs' hAnn'
      have hG₃ : S.G₃.CechFinite K := ihY S.Z₁ S.Z₁_lt S.G₃ S.isCoherent_G₃ S.isQuasicoherent_G₃ S.supportedIn_G₃
      have hCP : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal S.Z₀).subschemeι S.H).CechFinite K := by
        rcases lt_or_eq_of_le S.Z₀_le with hlt | heq
        · exact ihY S.Z₀ hlt _ S.isCoherent_pushforward S.isQuasicoherent_pushforward S.supportedIn_pushforward
        · have ih0 : ∀ Y' < S.Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
              G.CechFinite K := fun Y' hY' => ihY Y' (heq ▸ hY')
          exact AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_of_isIntegral_of_ih π K S.Z₀_nonempty
            S.isIntegral (hInt S.Z₀ S.Z₀_nonempty S.isIntegral ih0) ih0 S.H S.isCoherent_pushforward
            S.isQuasicoherent_pushforward
      exact AlgebraicGeometry.OModulePresheaf.cechFinite_of_affSES_mid S.ses K hCP hG₃
    exact AlgebraicGeometry.OModulePresheaf.cechFinite_of_forall_cechFinite_idealPowQuot π K Y F hFc hFq hFs fun k =>
      hStep _ (AlgebraicGeometry.OModulePresheaf.isCoherent_idealPowQuot π _ F k hFc)
        (AlgebraicGeometry.OModulePresheaf.isQuasicoherent_idealPowQuot π _ F k hFq)
        (AlgebraicGeometry.OModulePresheaf.supportedIn_idealPowQuot π _ F k hFs)
        (AlgebraicGeometry.OModulePresheaf.idealAnnihilates_idealPowQuot π _ F k)
  · exact cechFinite_of_supportedIn_empty π K F (Set.not_nonempty_iff_eq_empty.mp hYne) hFs
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_forall_integral
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_of_forall_integral
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π]
    (K : V.OrderedAffineCover)
    (hInt : ∀ Z₀ : TopologicalSpace.Closeds V, (Z₀ : Set V).Nonempty →
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme →
      (∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
        G.CechFinite K) →
      (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).CechFinite K) :
    ∀ (Y : TopologicalSpace.Closeds V) (F : OModulePresheaf π),
      F.IsCoherent → F.IsQuasicoherent → F.SupportedIn Y → F.CechFinite K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_forall_integral.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_preimage_of_ih

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_preimage_of_ih.AlgebraicGeometry TopologicalSpace Opposite"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.map_appLE Scheme.IdealSheafData.coe_support_vanishingIdeal Scheme.Hom Scheme.preimage_basicOpen Spec Scheme.IdealSheafData.range_subschemeι Scheme Scheme.IdealSheafData.vanishingIdeal IsClosedImmersion Scheme.IdealSheafData Scheme.Hom.appLE_eq_app OModulePresheaf OModulePresheaf.cechFinite_pushforward_iff"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "pushforward Hom CechFinite IsCoherent IsQuasicoherent SupportedIn res res_smul res_refl obj res_comp moduleSections cechFinite_pushforward_iff"
namespace Descend
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} (π : V ⟶ Spec (.of R)) (i : Z ⟶ V) [IsClosedImmersion i]
variable (F : OModulePresheaf (i ≫ π))

theorem isCoherent_pushforward (hFc : F.IsCoherent) : (pushforward π i F).IsCoherent := fun U => by
  letI : Module Γ(V, U.1) (F.obj (i ⁻¹ᵁ U.1)) := (pushforward π i F).moduleSections U.1
  letI : Algebra Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) := (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  haveI : IsScalarTower Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) (F.obj (i ⁻¹ᵁ U.1)) :=
    ⟨fun a b x => by show ((i.appLE U.1 _ le_rfl).hom a * b) • x = _; rw [mul_smul]; rfl⟩
  haveI : Module.Finite Γ(V, U.1) Γ(Z, i ⁻¹ᵁ U.1) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => by
      obtain ⟨a, ha⟩ := i.app_surjective U.1 U.2 x
      exact ⟨a, show (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom a = x by rw [Scheme.Hom.appLE_eq_app]; exact ha⟩
  haveI := hFc ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩
  exact Module.Finite.trans (R := Γ(V, U.1)) Γ(Z, i ⁻¹ᵁ U.1) (F.obj (i ⁻¹ᵁ U.1))

theorem isQuasicoherent_pushforward (hFq : F.IsQuasicoherent) : (pushforward π i F).IsQuasicoherent := fun U f => by
  letI : Module Γ(V, U.1) (F.obj (i ⁻¹ᵁ U.1)) := (pushforward π i F).moduleSections U.1
  set g : Γ(Z, i ⁻¹ᵁ U.1) := (i.app U.1).hom f with hg_def
  have hbo : i ⁻¹ᵁ V.basicOpen f = Z.basicOpen g := Scheme.preimage_basicOpen i f
  obtain ⟨hs, ha⟩ := hFq ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ g
  have hpow : ∀ n (y : F.obj (i ⁻¹ᵁ U.1)),
      (f ^ n : Γ(V, U.1)) • y = (g ^ n : Γ(Z, i ⁻¹ᵁ U.1)) • y := fun n y => by
    show (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom (f ^ n) • y = _
    rw [map_pow, Scheme.Hom.appLE_eq_app]
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, y, hny⟩ := hs (F.res hbo.ge (show F.obj (i ⁻¹ᵁ V.basicOpen f) from x))
    refine ⟨n, y, ?_⟩
    have key := congrArg (F.res hbo.le) hny
    rw [← LinearMap.comp_apply, ← F.res_comp, F.res_smul,
      ← LinearMap.comp_apply (g := F.res hbo.ge), ← F.res_comp,
      LinearMap.congr_fun (F.res_refl _) x] at key
    show F.res _ y = (i.appLE (V.basicOpen f) (i ⁻¹ᵁ V.basicOpen f) le_rfl).hom
        ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n))
      • (show F.obj (i ⁻¹ᵁ V.basicOpen f) from x)
    refine key.trans ?_
    congr 1
    rw [← CommRingCat.comp_apply (f := V.presheaf.map _), Scheme.Hom.map_appLE,
      ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp, map_pow, map_pow]
    congr 1
  · refine (ha y ?_).imp fun n hn => (hpow n y).trans hn
    refine (LinearMap.congr_fun (F.res_comp hbo.ge ((Opens.map i.base).monotone (V.basicOpen_le f))) y).trans ?_
    exact (congrArg (F.res hbo.ge)
      (show F.res ((Opens.map i.base).monotone (V.basicOpen_le f)) y = 0 from hy)).trans (map_zero _)

theorem supportedIn_pushforward_image {Y' : Closeds Z} (hFs : F.SupportedIn Y') :
    (pushforward π i F).SupportedIn ⟨i.base '' Y', i.isClosedEmbedding.isClosedMap _ Y'.2⟩ := fun U hU =>
  hFs ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ (by
    refine Set.eq_empty_of_forall_notMem fun x ⟨hxU, hxY'⟩ => ?_
    exact Set.eq_empty_iff_forall_notMem.mp hU (i.base x) ⟨hxU, ⟨x, hxY', rfl⟩⟩)

end AlgebraicGeometry.OModulePresheaf.Descend

open AlgebraicGeometry.OModulePresheaf.Descend in

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover)
    {Z₀ : TopologicalSpace.Closeds V}
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' → G.CechFinite K)
    (F : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent)
    (Y' : TopologicalSpace.Closeds (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme) (hY' : Y' < ⊤)
    (hFs : F.SupportedIn Y') :
    F.CechFinite (K.preimage (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι) := by
  have hrange : Set.range (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base = (Z₀ : Set V) :=
    (Scheme.IdealSheafData.range_subschemeι _).trans (Scheme.IdealSheafData.coe_support_vanishingIdeal Z₀)
  let Y'' : Closeds V := ⟨(Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base '' Y', (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.isClosedEmbedding.isClosedMap _ Y'.2⟩
  have hY''_lt : Y'' < Z₀ := by
    refine lt_of_le_of_ne (fun v ⟨_, _, hvx⟩ => show v ∈ (Z₀ : Set V) from hvx ▸ hrange ▸ Set.mem_range_self _)
      (fun heq => hY'.ne (SetLike.coe_injective (Set.eq_univ_of_forall fun x => ?_)))
    have hx : (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base x ∈ (Y'' : Set V) :=
      heq.symm ▸ (show (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base x ∈ (Z₀ : Set V) from hrange ▸ Set.mem_range_self x)
    obtain ⟨x', hx', hxx'⟩ := hx
    exact (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.isClosedEmbedding.injective hxx' ▸ hx'
  exact (AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_iff (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι F K).mp
    (ih Y'' hY''_lt _ (isCoherent_pushforward π _ F hFc) (isQuasicoherent_pushforward π _ F hFq)
      (supportedIn_pushforward_image π _ F hFs))
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_preimage_of_ih
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_preimage_of_ih
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover)
    {Z₀ : TopologicalSpace.Closeds V}
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' → G.CechFinite K)
    (F : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent)
    (Y' : TopologicalSpace.Closeds (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme) (hY' : Y' < ⊤)
    (hFs : F.SupportedIn Y') :
    F.CechFinite (K.preimage (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_preimage_of_ih.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_isProper
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ
attribute [-instance] ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsProper π]
    (F : OModulePresheaf π) (hc : F.IsCoherent) (hq : F.IsQuasicoherent) (K : V.OrderedAffineCover) :
    F.CechFinite K := by
  refine AlgebraicGeometry.OModulePresheaf.cechFinite_of_forall_integral π K ?_ ⊤ F hc hq ?_
  · intro Z₀ _ hint ih0
    haveI := hint
    haveI : IsProper ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π) := inferInstance
    exact (AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_iff
        (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι (OModulePresheaf.unit _) K).mpr
      (AlgebraicGeometry.OModulePresheaf.cechFinite_unit_of_isIntegral_of_ih
        ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π) (K.preimage _)
        fun F' hc' hq' Y' hY' hs' =>
          AlgebraicGeometry.OModulePresheaf.cechFinite_preimage_of_ih π K ih0 F' hc' hq' Y' hY' hs')
  ·

    intro U hU
    have hUbot : (U : V.Opens) = ⊥ :=
      le_bot_iff.mp fun x hx => (Set.ext_iff.mp hU x).mp ⟨hx, trivial⟩
    haveI : Subsingleton Γ(V, U.1) := hUbot ▸ (inferInstance : Subsingleton Γ(V, (⊥ : V.Opens)))
    exact Module.subsingleton Γ(V, U.1) _
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_isProper
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsProper π]
    (F : OModulePresheaf π) (hc : F.IsCoherent) (hq : F.IsQuasicoherent) (K : V.OrderedAffineCover) :
    F.CechFinite K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_of_isProper.solution
end
