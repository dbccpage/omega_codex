import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoherentBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoChartCech
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.TwoTermComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.CechBaseChangeEquiv
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.ZeroCocyclesGlobalSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.CochainBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.LocallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.ResidueUpperSemicontinuity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.SpreadingFromFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.LocalGenerator
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BaseChangeOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.ProperIntegralConstants
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Trivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardIsomorphismFromOpenCover
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_projective_H0_and_bijective_kerBaseChangeHom_of_isReduced_of_finrank_eq
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace ReducedBaseChangeH0

section FibreDim

variable {R : Type u} [CommRing R]

noncomputable abbrev fibreDim (Q : Type u) [AddCommGroup Q] [Module R Q]
    (𝔭 : PrimeSpectrum R) : ℕ :=
  Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] Q)

variable {Q : Type u} [AddCommGroup Q] [Module R Q]

noncomputable def baseChangeCokerEquiv {P : Type u} [AddCommGroup P] [Module R P]
    (φ : P →ₗ[R] Q) (A : Type u) [CommRing A] [Algebra R A] :
    ((A ⊗[R] Q) ⧸ LinearMap.range (φ.baseChange A)) ≃ₗ[A]
      A ⊗[R] (Q ⧸ LinearMap.range φ) := by
  have hex : Function.Exact φ (LinearMap.range φ).mkQ := LinearMap.exact_map_mkQ_range φ
  have hsurj : Function.Surjective (LinearMap.range φ).mkQ := Submodule.mkQ_surjective _
  have hexA : Function.Exact (φ.baseChange A) ((LinearMap.range φ).mkQ.baseChange A) := by
    have h := lTensor_exact A hex hsurj
    rwa [← LinearMap.baseChange_eq_ltensor, ← LinearMap.baseChange_eq_ltensor] at h
  exact hexA.linearEquivOfSurjective (LinearMap.baseChange_surjective A hsurj)

theorem exists_family_card_eq (𝔭 : PrimeSpectrum R) [Module.Finite R Q] :
    ∃ (ι : Type u) (_ : Fintype ι) (q : ι → Q),
      Fintype.card ι = fibreDim Q 𝔭 ∧
        Subsingleton (𝔭.asIdeal.ResidueField ⊗[R]
          (Q ⧸ LinearMap.range (Fintype.linearCombination R q))) := by
  set K := 𝔭.asIdeal.ResidueField

  have hspan : Submodule.span K (Set.range (TensorProduct.mk R K Q 1)) = ⊤ := by
    have h := (Submodule.baseChange_eq_span (p := (⊤ : Submodule R Q)) (A := K)).symm.trans
      (Submodule.baseChange_top (R := R) (M := Q) (A := K))
    rwa [Submodule.map_coe, Submodule.top_coe, Set.image_univ] at h
  obtain ⟨ι, a, -, hspan', hli⟩ := exists_linearIndependent' (K := K) (TensorProduct.mk R K Q 1)
  rw [hspan] at hspan'
  let b : Module.Basis ι K (K ⊗[R] Q) := Module.Basis.mk hli hspan'.ge
  haveI : IsNoetherian K (K ⊗[R] Q) := IsNoetherian.iff_fg.2 inferInstance
  letI : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  refine ⟨ι, inferInstance, a, (Module.finrank_eq_card_basis b).symm, ?_⟩
  classical
  set φ : (ι → R) →ₗ[R] Q := Fintype.linearCombination R a
  have hrange : LinearMap.range (φ.baseChange K) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨1 ⊗ₜ[R] Pi.single i 1, ?_⟩
    rw [LinearMap.baseChange_tmul, Module.Basis.coe_mk]
    change (1 : K) ⊗ₜ[R] φ (Pi.single i 1) = (1 : K) ⊗ₜ[R] a i
    rw [Fintype.linearCombination_apply_single, one_smul]
  haveI : Subsingleton ((K ⊗[R] Q) ⧸ LinearMap.range (φ.baseChange K)) :=
    Submodule.Quotient.subsingleton_iff.mpr hrange
  exact (baseChangeCokerEquiv φ K).symm.toEquiv.subsingleton

end FibreDim

section TwoTerm

variable {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, u} R)

theorem fibreH0_add_finrank (𝔭 : PrimeSpectrum R) :
    G.fibreH0 𝔭 + Module.finrank R G.C1 =
      Module.finrank R G.C0 + fibreDim (G.C1 ⧸ LinearMap.range G.d) 𝔭 := by
  haveI : Nontrivial R := ⟨⟨0, 1, fun h => 𝔭.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h ▸ 𝔭.asIdeal.zero_mem))⟩⟩
  set K := 𝔭.asIdeal.ResidueField
  set dK := G.d.baseChange K
  have h1 : Module.finrank K (LinearMap.range dK) + Module.finrank K (LinearMap.ker dK) =
      Module.finrank K (K ⊗[R] G.C0) := LinearMap.finrank_range_add_finrank_ker dK
  have h2 : Module.finrank K (K ⊗[R] G.C0) = Module.finrank R G.C0 := Module.finrank_baseChange
  have h3 : Module.finrank K ((K ⊗[R] G.C1) ⧸ LinearMap.range dK) +
      Module.finrank K (LinearMap.range dK) = Module.finrank K (K ⊗[R] G.C1) :=
    Submodule.finrank_quotient_add_finrank _
  have h4 : Module.finrank K (K ⊗[R] G.C1) = Module.finrank R G.C1 := Module.finrank_baseChange
  have h5 : Module.finrank K ((K ⊗[R] G.C1) ⧸ LinearMap.range dK) =
      fibreDim (G.C1 ⧸ LinearMap.range G.d) 𝔭 := (baseChangeCokerEquiv G.d K).finrank_eq
  have h0 : G.fibreH0 𝔭 = Module.finrank K (LinearMap.ker dK) := rfl
  omega

end TwoTerm

section Reduced

variable {R : Type u} [CommRing R]
variable {Q : Type u} [AddCommGroup Q] [Module R Q]

theorem span_range_mk_one (K : Type u) [CommRing K] [Algebra R K] :
    Submodule.span K (Set.range (TensorProduct.mk R K Q 1)) = ⊤ := by
  have h := (Submodule.baseChange_eq_span (p := (⊤ : Submodule R Q)) (A := K)).symm.trans
    (Submodule.baseChange_top (R := R) (M := Q) (A := K))
  rwa [Submodule.map_coe, Submodule.top_coe, Set.image_univ] at h

theorem exists_local_presentation [IsReduced R] [Module.Finite R Q] (μ : ℕ)
    (hconst : ∀ 𝔮 : PrimeSpectrum R, fibreDim Q 𝔮 = μ) (𝔭 : PrimeSpectrum R) :
    ∃ (ι : Type u) (_ : Fintype ι) (q : ι → Q) (g : R), g ∉ 𝔭.asIdeal ∧
      (∀ x : Q, g • x ∈ LinearMap.range (Fintype.linearCombination R q)) ∧
      (∀ b : ι → R, Fintype.linearCombination R q b = 0 → g • b = 0) := by
  classical
  obtain ⟨ι, _, q, hcard, hsub⟩ := exists_family_card_eq (Q := Q) 𝔭
  set φ : (ι → R) →ₗ[R] Q := Fintype.linearCombination R q
  let Q' := Q ⧸ LinearMap.range φ
  have h𝔭 : 𝔭 ∉ Module.support R Q' := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    exact hsub
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.not_subset] at h𝔭
  obtain ⟨g, hgann, hg𝔭⟩ := h𝔭
  have hgQ : ∀ x : Q, g • x ∈ LinearMap.range φ := fun x => by
    have h := (Module.mem_annihilator.mp hgann) (Submodule.Quotient.mk x : Q')
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  refine ⟨ι, inferInstance, q, g, hg𝔭, hgQ, fun b hb => ?_⟩

  funext i
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine IsNilpotent.eq_zero (nilpotent_iff_mem_prime.mpr fun J hJ => ?_)
  by_cases hgJ : g ∈ J
  · exact J.mul_mem_right _ hgJ
  refine J.mul_mem_left _ ?_
  let 𝔮 : PrimeSpectrum R := ⟨J, hJ⟩
  set K := 𝔮.asIdeal.ResidueField

  have hgK : algebraMap R K g ≠ 0 := fun h => hgJ (Ideal.algebraMap_residueField_eq_zero.mp h)
  have hspanK : ⊤ ≤ Submodule.span K (Set.range fun i => (1 : K) ⊗ₜ[R] q i) := by
    rw [← span_range_mk_one K, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := hgQ x
    have hx : (1 : K) ⊗ₜ[R] x = (algebraMap R K g)⁻¹ • ((1 : K) ⊗ₜ[R] (g • x)) := by
      rw [tmul_smul, ← algebraMap_smul K g, smul_smul, inv_mul_cancel₀ hgK, one_smul]
    change (1 : K) ⊗ₜ[R] x ∈ _
    rw [hx, ← hc]
    refine Submodule.smul_mem _ _ ?_
    simp only [φ, Fintype.linearCombination_apply, tmul_sum, tmul_smul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← algebraMap_smul K (c j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hli : LinearIndependent K (fun i => (1 : K) ⊗ₜ[R] q i) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspanK
      (hcard.trans ((hconst 𝔭).trans (hconst 𝔮).symm))

  have hrel : ∑ i, algebraMap R K (b i) • ((1 : K) ⊗ₜ[R] q i) = 0 := by
    have h0 : (1 : K) ⊗ₜ[R] (φ b) = 0 := by rw [hb, tmul_zero]
    simp only [φ, Fintype.linearCombination_apply, tmul_sum, tmul_smul] at h0
    simpa only [algebraMap_smul] using h0
  have hbi : algebraMap R K (b i) = 0 :=
    Fintype.linearIndependent_iff.mp hli (fun i => algebraMap R K (b i)) hrel i
  exact Ideal.algebraMap_residueField_eq_zero.mp hbi

theorem projective_of_isReduced_of_fibreDim_eq [IsReduced R] [Module.FinitePresentation R Q] (μ : ℕ)
    (hconst : ∀ 𝔮 : PrimeSpectrum R, fibreDim Q 𝔮 = μ) : Module.Projective R Q := by
  rw [← Module.freeLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro 𝔭
  let Rp := Localization.AtPrime 𝔭.asIdeal
  rw [Module.mem_freeLocus_iff_tensor 𝔭 Rp]
  obtain ⟨ι, _, q, g, hg𝔭, hgQ, hgker⟩ := exists_local_presentation μ hconst 𝔭
  set φ : (ι → R) →ₗ[R] Q := Fintype.linearCombination R q
  have hunit : IsUnit (algebraMap R Rp g) := IsLocalization.map_units Rp (⟨g, hg𝔭⟩ : 𝔭.asIdeal.primeCompl)
  have halg : ∀ {N : Type u} [AddCommGroup N] [Module R N] (r : R) (x : N),
      (algebraMap R Rp r) ⊗ₜ[R] x = (1 : Rp) ⊗ₜ[R] (r • x) := fun r x => by
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul]

  have hsurj : Function.Surjective (φ.baseChange Rp) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul s x =>
      obtain ⟨c, hc⟩ := hgQ x
      refine ⟨(s * ↑hunit.unit⁻¹) • ((1 : Rp) ⊗ₜ[R] c), ?_⟩
      rw [map_smul, LinearMap.baseChange_tmul, hc, ← halg, smul_tmul', smul_eq_mul, mul_assoc,
        IsUnit.val_inv_mul, mul_one]
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy; obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ a b⟩

  have hinj : Function.Injective (φ.baseChange Rp) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalizedModule.surj 𝔭.asIdeal.primeCompl (TensorProduct.mk R Rp (ι → R) 1) y
    change s • y = (1 : Rp) ⊗ₜ[R] a at e
    have h1 : (TensorProduct.mk R Rp Q 1) (φ a) = 0 := by
      change (1 : Rp) ⊗ₜ[R] φ a = 0
      rw [← LinearMap.baseChange_tmul, ← e, Submonoid.smul_def, LinearMap.map_smul_of_tower, hy, smul_zero]
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff 𝔭.asIdeal.primeCompl (TensorProduct.mk R Rp Q 1)).mp h1
    rw [Submonoid.smul_def, ← map_smul] at ht
    have hgta : (g * (t : R)) • a = 0 := by rw [mul_smul]; exact hgker _ ht
    have hunit' : IsUnit (algebraMap R Rp (g * (t : R))) :=
      IsLocalization.map_units Rp (⟨g * t, 𝔭.asIdeal.primeCompl.mul_mem hg𝔭 t.2⟩ : 𝔭.asIdeal.primeCompl)
    have h2 : (1 : Rp) ⊗ₜ[R] a = 0 := by
      have h3 : algebraMap R Rp (g * (t : R)) • ((1 : Rp) ⊗ₜ[R] a) = 0 := by
        rw [smul_tmul', smul_eq_mul, mul_one, halg, hgta, tmul_zero]
      exact (hunit'.smul_left_cancel).mp (h3.trans (smul_zero _).symm)
    have h4 : s • y = 0 := e.trans h2
    exact IsLocalizedModule.smul_injective (TensorProduct.mk R Rp (ι → R) 1) s
      (h4.trans (smul_zero _).symm)
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (φ.baseChange Rp) ⟨hinj, hsurj⟩)

end Reduced

section TwoTermReduced

variable {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, u} R)

theorem exists_retractions (hQ : Module.Projective R (G.C1 ⧸ LinearMap.range G.d)) :
    (∃ t : G.C0 →ₗ[R] LinearMap.ker G.d, t ∘ₗ (LinearMap.ker G.d).subtype = LinearMap.id) ∧
      (∃ s : G.C1 →ₗ[R] LinearMap.range G.d, s ∘ₗ (LinearMap.range G.d).subtype = LinearMap.id) := by
  set π := (LinearMap.range G.d).mkQ
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id (Submodule.mkQ_surjective _)

  have hs : ∃ s : G.C1 →ₗ[R] LinearMap.range G.d, s ∘ₗ (LinearMap.range G.d).subtype = LinearMap.id := by
    refine ⟨LinearMap.codRestrict (LinearMap.range G.d) (LinearMap.id - σ ∘ₗ π) fun x => ?_, ?_⟩
    · refine (Submodule.Quotient.mk_eq_zero _).mp ?_
      change π (x - σ (π x)) = 0
      rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
    · ext ⟨x, hx⟩
      have hπ : π x = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
      simp [hπ]
  obtain ⟨s, hs'⟩ := hs
  haveI : Module.Projective R (LinearMap.range G.d) := Module.Projective.of_split _ s hs'
  set d' := G.d.rangeRestrict
  obtain ⟨σ₂, hσ₂⟩ := Module.projective_lifting_property d' LinearMap.id (LinearMap.surjective_rangeRestrict _)
  refine ⟨⟨LinearMap.codRestrict (LinearMap.ker G.d) (LinearMap.id - σ₂ ∘ₗ d') fun x => ?_, ?_⟩, ⟨s, hs'⟩⟩
  · rw [← LinearMap.ker_rangeRestrict G.d, LinearMap.mem_ker]
    change d' (x - σ₂ (d' x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hσ₂, LinearMap.id_apply, sub_self]
  · ext ⟨x, hx⟩
    have hd : d' x = 0 := by
      rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict]; exact hx
    simp [hd]

theorem projective_ker_and_bijective_kerBaseChangeHom [IsReduced R] (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum R, G.fibreH0 𝔭 = r) :
    Module.Projective R (LinearMap.ker G.d) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerBaseChangeHom G.d A) := by

  have hfd : ∀ 𝔮 : PrimeSpectrum R,
      fibreDim (G.C1 ⧸ LinearMap.range G.d) 𝔮 = r + Module.finrank R G.C1 - Module.finrank R G.C0 := by
    intro 𝔮
    have h := fibreH0_add_finrank G 𝔮
    rw [hconst 𝔮] at h
    omega
  haveI : Module.FinitePresentation R G.C1 := Module.finitePresentation_of_projective _ _
  haveI : Module.FinitePresentation R (G.C1 ⧸ LinearMap.range G.d) := by
    refine Module.finitePresentation_of_surjective (LinearMap.range G.d).mkQ (Submodule.mkQ_surjective _) ?_
    rw [Submodule.ker_mkQ, ← Submodule.map_top]
    exact Module.Finite.fg_top.map _
  have hQ : Module.Projective R (G.C1 ⧸ LinearMap.range G.d) :=
    projective_of_isReduced_of_fibreDim_eq _ hfd
  obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := exists_retractions G hQ
  refine ⟨Module.Projective.of_split _ t ht, fun A _ _ => ⟨?_, ?_⟩⟩
  ·
    intro x y hxy
    have h := congrArg (t.baseChange A) (congrArg Subtype.val hxy)
    change (t.baseChange A) ((LinearMap.ker G.d).subtype.baseChange A x)
      = (t.baseChange A) ((LinearMap.ker G.d).subtype.baseChange A y) at h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ht,
      LinearMap.baseChange_id, LinearMap.id_apply, LinearMap.id_apply] at h
  ·
    rintro ⟨y, hy⟩
    set d' := G.d.rangeRestrict
    have hex : Function.Exact (LinearMap.ker G.d).subtype d' := by
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
    have hexA : Function.Exact ((LinearMap.ker G.d).subtype.baseChange A) (d'.baseChange A) := by
      have h := lTensor_exact A hex (LinearMap.surjective_rangeRestrict _)
      rwa [← LinearMap.baseChange_eq_ltensor, ← LinearMap.baseChange_eq_ltensor] at h
    have hd'y : d'.baseChange A y = 0 := by
      have hcomp : G.d = (LinearMap.range G.d).subtype ∘ₗ d' := (LinearMap.subtype_comp_codRestrict _ _ _).symm
      have hy' : ((LinearMap.range G.d).subtype.baseChange A) (d'.baseChange A y) = 0 := by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← hcomp]; exact hy
      have h := congrArg (s.baseChange A) hy'
      rwa [map_zero, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id,
        LinearMap.id_apply] at h
    obtain ⟨x, hx⟩ := (hexA y).mp hd'y
    exact ⟨x, Subtype.ext hx⟩

end TwoTermReduced

section KerTransfer

variable {R : Type u} [CommRing R]
variable {K0 K1 C0 C1 : Type u} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

theorem lid_baseChange_apply (f : C0 →ₗ[R] C1) (x : R ⊗[R] C0) :
    TensorProduct.lid R C1 (f.baseChange R x) = f (TensorProduct.lid R C0 x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => rw [LinearMap.baseChange_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
  (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK)

theorem tmul_one_mem_ker {N P : Type u} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] P) (x : LinearMap.ker f) :
    (1 : R) ⊗ₜ[R] (x : N) ∈ LinearMap.ker (f.baseChange R) := by
  rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp x.2, tmul_zero]

theorem kerMap_bijective (h : Function.Bijective (TwoChartCech.kerMapBaseChange dK d ι0 ι1 comm R)) :
    Function.Bijective (TwoChartCech.kerMap dK d ι0 ι1 comm) := by
  constructor
  · intro x y hxy
    have hv : ι0 x = ι0 y := congrArg Subtype.val hxy
    have h1 : TwoChartCech.kerMapBaseChange dK d ι0 ι1 comm R ⟨_, tmul_one_mem_ker dK x⟩
        = TwoChartCech.kerMapBaseChange dK d ι0 ι1 comm R ⟨_, tmul_one_mem_ker dK y⟩ := by
      apply Subtype.ext
      change ι0.baseChange R ((1 : R) ⊗ₜ[R] (x : K0)) = ι0.baseChange R ((1 : R) ⊗ₜ[R] (y : K0))
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hv]
    have h2 := congrArg (fun z => TensorProduct.lid R K0 (Subtype.val z)) (h.1 h1)
    simp only [TensorProduct.lid_tmul, one_smul] at h2
    exact Subtype.ext h2
  · intro y
    obtain ⟨x, hx⟩ := h.2 ⟨_, tmul_one_mem_ker d y⟩
    have hxv : ι0.baseChange R (x : R ⊗[R] K0) = (1 : R) ⊗ₜ[R] (y : C0) := congrArg Subtype.val hx
    refine ⟨⟨TensorProduct.lid R K0 x, ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, ← lid_baseChange_apply, LinearMap.mem_ker.mp x.2, map_zero]
    · change ι0 (TensorProduct.lid R K0 x) = y
      rw [← lid_baseChange_apply, hxv, TensorProduct.lid_tmul, one_smul]

theorem kerMapBaseChange_kerBaseChangeHom (A : Type u) [CommRing A] [Algebra R A]
    (x : A ⊗[R] LinearMap.ker dK) :
    TwoChartCech.kerMapBaseChange dK d ι0 ι1 comm A (TwoChartCech.kerBaseChangeHom dK A x)
      = TwoChartCech.kerBaseChangeHom d A ((TwoChartCech.kerMap dK d ι0 ι1 comm).baseChange A x) := by
  apply Subtype.ext
  change ι0.baseChange A (((LinearMap.ker dK).subtype.baseChange A) x)
    = ((LinearMap.ker d).subtype.baseChange A) ((TwoChartCech.kerMap dK d ι0 ι1 comm).baseChange A x)
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp]
  rfl

theorem bijective_kerBaseChangeHom_of_transfer (A : Type u) [CommRing A] [Algebra R A]
    (hK : Function.Bijective (TwoChartCech.kerBaseChangeHom dK A))
    (hBC : Function.Bijective (TwoChartCech.kerMapBaseChange dK d ι0 ι1 comm A))
    (hMap : Function.Bijective (TwoChartCech.kerMap dK d ι0 ι1 comm)) :
    Function.Bijective (TwoChartCech.kerBaseChangeHom d A) := by
  set e := LinearEquiv.ofBijective (TwoChartCech.kerMap dK d ι0 ι1 comm) hMap
  set eA := e.baseChange R A _ _
  have heA : ∀ x, eA x = (TwoChartCech.kerMap dK d ι0 ι1 comm).baseChange A x := fun x => by
    change (e.toLinearMap.baseChange A) x = _
    congr 2
  have hfun : ⇑(TwoChartCech.kerBaseChangeHom d A)
      = (⇑(TwoChartCech.kerMapBaseChange dK d ι0 ι1 comm A) ∘ ⇑(TwoChartCech.kerBaseChangeHom dK A))
          ∘ ⇑eA.symm := by
    funext y
    obtain ⟨x, rfl⟩ := eA.surjective y
    rw [Function.comp_apply, Function.comp_apply, LinearEquiv.symm_apply_apply, heA,
      kerMapBaseChange_kerBaseChangeHom]
  rw [hfun]
  exact (hBC.comp hK).comp eA.symm.bijective

end KerTransfer

section H0

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (M : V.Modules)
  (K : V.OrderedAffineCover)

def toCochain :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
    Γ(M, ⊤) →ₗ[R] (OModulePresheaf.ofModules π M).cochain K 0 :=
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
  LinearMap.pi fun s => (OModulePresheaf.ofModules π M).res (le_top : K.inter s ≤ ⊤)

theorem toCochain_apply' (x : Γ(M, ⊤)) (s : K.Idx 0) :
    toCochain π M K x s = (OModulePresheaf.ofModules π M).res (le_top : K.inter s ≤ ⊤)
      (show (OModulePresheaf.ofModules π M).obj ⊤ from x) := rfl

theorem d_toCochain (x : Γ(M, ⊤)) :
    (OModulePresheaf.ofModules π M).d K 0 (toCochain π M K x) = 0 := by
  funext s
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, toCochain_apply',
    OModulePresheaf.res_res]
  exact add_neg_cancel _

theorem toCochain_mem (x : Γ(M, ⊤)) : toCochain π M K x ∈ (OModulePresheaf.ofModules π M).H0 K :=
  d_toCochain π M K x

theorem toCochain_injective : Function.Injective (toCochain π M K) := by
  intro x y hxy
  obtain ⟨z, -, huniq⟩ := (OModulePresheaf.d_zero_ofModules_eq_zero_iff_existsUnique π M K _).mp
    (d_toCochain π M K x)
  exact (huniq x fun s => rfl).trans (huniq y fun s => by rw [hxy]; rfl).symm

theorem exists_toCochain_eq (c : (OModulePresheaf.ofModules π M).cochain K 0)
    (hc : c ∈ (OModulePresheaf.ofModules π M).H0 K) : ∃ x : Γ(M, ⊤), toCochain π M K x = c := by
  obtain ⟨x, hx, -⟩ := (OModulePresheaf.d_zero_ofModules_eq_zero_iff_existsUnique π M K c).mp hc
  exact ⟨x, funext fun s => (hx s).symm⟩

def H0Equiv :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
    (OModulePresheaf.ofModules π M).H0 K ≃ₗ[R] Γ(M, ⊤) :=
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
  (LinearEquiv.ofBijective (LinearMap.codRestrict ((OModulePresheaf.ofModules π M).H0 K)
      (toCochain π M K) (toCochain_mem π M K))
    ⟨fun x y h => toCochain_injective π M K (congrArg Subtype.val h),
     fun ⟨c, hc⟩ => by
      obtain ⟨x, rfl⟩ := exists_toCochain_eq π M K c hc
      exact ⟨x, rfl⟩⟩).symm

end H0

section Main

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

theorem main
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M, ⊤) = r)
    (𝒰 : X.OrderedAffineCover) :
    Module.Projective R ((OModulePresheaf.ofModules f M).H0 𝒰) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerBaseChangeHom ((OModulePresheaf.ofModules f M).d 𝒰 0) A) := by
  obtain ⟨G, ι0, ι1, comm, hbij⟩ :=
    OModulePresheaf.exists_twoTermComplex_kerMapBaseChange_bijective_ofModules f M htriv 𝒰

  have hconstG : ∀ 𝔭 : PrimeSpectrum R, G.fibreH0 𝔭 = r := by
    intro 𝔭
    let K := 𝔭.asIdeal.ResidueField
    let p₁ := Limits.pullback.fst f (specMap R K)
    let p₂ := Limits.pullback.snd f (specMap R K)
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom p₂ ((Scheme.Modules.pullback p₁).obj M) ⊤
    obtain ⟨⟨⟨e1⟩, -⟩, -⟩ := OModulePresheaf.nonempty_cech_baseChange_equiv_of_locallyTrivial f 𝒰 M htriv K
    let e2 := H0Equiv p₂ ((Scheme.Modules.pullback p₁).obj M) (𝒰.baseChange f K)
    let e3 := LinearEquiv.ofBijective
      (TwoChartCech.kerMapBaseChange G.d ((OModulePresheaf.ofModules f M).d 𝒰 0) ι0 ι1 comm K) (hbij K)
    exact ((e2.symm.trans (e1.trans e3.symm)).finrank_eq).symm.trans (hconst 𝔭)
  obtain ⟨hproj, hbc⟩ := projective_ker_and_bijective_kerBaseChangeHom G r hconstG
  have hMap := kerMap_bijective G.d ((OModulePresheaf.ofModules f M).d 𝒰 0) ι0 ι1 comm (hbij R)
  refine ⟨?_, fun A _ _ => ?_⟩
  · haveI := hproj
    exact Module.Projective.of_equiv
      (LinearEquiv.ofBijective (TwoChartCech.kerMap G.d ((OModulePresheaf.ofModules f M).d 𝒰 0) ι0 ι1 comm) hMap)
  · exact bijective_kerBaseChangeHom_of_transfer G.d ((OModulePresheaf.ofModules f M).d 𝒰 0) ι0 ι1 comm A
      (hbc A) (hbij A) hMap

end Main

end ReducedBaseChangeH0

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M, ⊤) = r)
    (𝒰 : X.OrderedAffineCover) :
    Module.Projective R ((OModulePresheaf.ofModules f M).H0 𝒰) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerBaseChangeHom ((OModulePresheaf.ofModules f M).d 𝒰 0) A) :=
  ReducedBaseChangeH0.main f M htriv r hconst 𝒰
end S_AlgebraicGeometry_OModulePresheaf_projective_H0_and_bijective_kerBaseChangeHom_of_isReduced_of_finrank_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.OModulePresheaf.projective_H0_and_bijective_kerBaseChangeHom_of_isReduced_of_finrank_eq
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M, ⊤) = r)
    (𝒰 : X.OrderedAffineCover) :
    Module.Projective R ((OModulePresheaf.ofModules f M).H0 𝒰) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerBaseChangeHom ((OModulePresheaf.ofModules f M).d 𝒰 0) A) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_projective_H0_and_bijective_kerBaseChangeHom_of_isReduced_of_finrank_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace ReducedBaseChangeSections

section Cover

def coverOfCompact (X : Scheme.{u}) [CompactSpace X] : X.OrderedAffineCover :=
  let 𝒰 := X.affineCover.finiteSubcover
  { ι := 𝒰.I₀
    instFintype := inferInstance
    instLinearOrder := LinearOrder.lift' (Fintype.equivFin 𝒰.I₀) (Fintype.equivFin 𝒰.I₀).injective
    U := fun i => (𝒰.f i).opensRange
    isAffineOpen := fun i => isAffineOpen_opensRange (𝒰.f i)
    iSup_eq_top := 𝒰.iSup_opensRange }

end Cover

section H0

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (M : V.Modules)
  (K : V.OrderedAffineCover)

def toCochain :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
    Γ(M, ⊤) →ₗ[R] (OModulePresheaf.ofModules π M).cochain K 0 :=
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
  LinearMap.pi fun s => (OModulePresheaf.ofModules π M).res (le_top : K.inter s ≤ ⊤)

theorem toCochain_apply (x : Γ(M, ⊤)) (s : K.Idx 0) :
    toCochain π M K x s = M.presheaf.map (homOfLE (le_top : K.inter s ≤ ⊤)).op x := rfl

theorem toCochain_apply' (x : Γ(M, ⊤)) (s : K.Idx 0) :
    toCochain π M K x s = (OModulePresheaf.ofModules π M).res (le_top : K.inter s ≤ ⊤)
      (show (OModulePresheaf.ofModules π M).obj ⊤ from x) := rfl

theorem d_toCochain (x : Γ(M, ⊤)) :
    (OModulePresheaf.ofModules π M).d K 0 (toCochain π M K x) = 0 := by
  funext s
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, toCochain_apply',
    OModulePresheaf.res_res]
  exact add_neg_cancel _

theorem toCochain_mem (x : Γ(M, ⊤)) : toCochain π M K x ∈ (OModulePresheaf.ofModules π M).H0 K :=
  d_toCochain π M K x

theorem toCochain_injective : Function.Injective (toCochain π M K) := by
  intro x y hxy
  obtain ⟨z, -, huniq⟩ := (OModulePresheaf.d_zero_ofModules_eq_zero_iff_existsUnique π M K _).mp
    (d_toCochain π M K x)
  exact (huniq x fun s => rfl).trans (huniq y fun s => by rw [hxy]; rfl).symm

theorem exists_toCochain_eq (c : (OModulePresheaf.ofModules π M).cochain K 0)
    (hc : c ∈ (OModulePresheaf.ofModules π M).H0 K) : ∃ x : Γ(M, ⊤), toCochain π M K x = c := by
  obtain ⟨x, hx, -⟩ := (OModulePresheaf.d_zero_ofModules_eq_zero_iff_existsUnique π M K c).mp hc
  exact ⟨x, funext fun s => (hx s).symm⟩

end H0

section Unit

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

lemma app_map {N N' : X.Modules} (φ : N ⟶ N') {W W' : X.Opens} (i : W' ⟶ W) (n : Γ(N, W)) :
    φ.app W' (N.presheaf.map i.op n) = N'.presheaf.map i.op (φ.app W n) := by
  have h := φ.mapPresheaf.naturality i.op
  exact ConcreteCategory.congr_hom h n

lemma map_map (N : X.Modules) {W W' W'' : X.Opens} (i : W' ⟶ W) (j : W'' ⟶ W') (k : W'' ⟶ W) (n : Γ(N, W)) :
    N.presheaf.map j.op (N.presheaf.map i.op n) = N.presheaf.map k.op n := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  obtain rfl : k = j ≫ i := Subsingleton.elim _ _
  rfl

abbrev unitApp (M : X.Modules) (U : X.Opens) (e : Γ(M, U)) :
    Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app U e

lemma unitApp_map (M : X.Modules) {U W : X.Opens} (i : W ⟶ U) (k : p ⁻¹ᵁ W ⟶ p ⁻¹ᵁ U) (e : Γ(M, U)) :
    unitApp p M W (M.presheaf.map i.op e)
      = ((Scheme.Modules.pullback p).obj M).presheaf.map k.op (unitApp p M U e) := by
  have h := app_map ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M) i e
  refine h.trans ?_
  obtain rfl : k = (Opens.map p.base).map i := Subsingleton.elim _ _
  rfl

end Unit

section Main

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

theorem main
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M, ⊤) = r)
    (A : Type u) [CommRing A] [Algebra R A]
    {k : ℕ} (τ : Fin k → Γ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤)) :
    ∃ (N : ℕ) (m : Fin (N + 1) → Γ(M, ⊤)) (c : Fin k → Fin (N + 1) → A), ∀ i,
      τ i = ∑ j, ((Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)).appTop
                    ((Scheme.ΓSpecIso (.of A)).inv (c i j))) •
        (show Γ((Scheme.Modules.pullback
                  (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤) from
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app ⊤) (m j)) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := coverOfCompact X
  let p₁ := Limits.pullback.fst f (specMap R A)
  let p₂ := Limits.pullback.snd f (specMap R A)
  let MA : (Limits.pullback f (specMap R A)).Modules := (Scheme.Modules.pullback p₁).obj M
  let F := OModulePresheaf.ofModules f M
  let FA := OModulePresheaf.ofModules p₂ MA
  letI instMulSemiringAction₂ := Scheme.TwoAffineOpenCover.moduleSectionsOfHom p₂ MA ⊤
  letI instM := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f M ⊤

  obtain ⟨-, hbc⟩ :=
    OModulePresheaf.projective_H0_and_bijective_kerBaseChangeHom_of_isReduced_of_finrank_eq f M htriv r hconst 𝒰
  obtain ⟨E, hEd, hEf⟩ := OModulePresheaf.exists_cochain_baseChange_equiv_of_locallyTrivial f 𝒰 M htriv A

  haveI : Module.Finite R (F.H0 𝒰) := (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial f M htriv 𝒰).1
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := F.H0 𝒰)
  have hspanA : Submodule.span A (Set.range fun j => (1 : A) ⊗ₜ[R] g j) = ⊤ := by
    have h := congrArg (Submodule.baseChange A) hg
    rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at h
    exact h

  have hz : ∀ i, ∃ z : A ⊗[R] F.H0 𝒰,
      E 0 (((F.H0 𝒰).subtype.baseChange A) z) = toCochain p₂ MA (𝒰.baseChange f A) (τ i) := by
    intro i
    set c := toCochain p₂ MA (𝒰.baseChange f A) (τ i)
    set y := (E 0).symm c
    have hy : (F.d 𝒰 0).baseChange A y = 0 := by
      apply (E 1).injective
      have h := LinearMap.congr_fun (hEd 0) y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
      rw [map_zero, h]
      change FA.d (𝒰.baseChange f A) 0 (E 0 ((E 0).symm c)) = 0
      rw [LinearEquiv.apply_symm_apply]
      exact d_toCochain p₂ MA (𝒰.baseChange f A) (τ i)
    obtain ⟨z, hz⟩ := (hbc A).2 ⟨y, hy⟩
    refine ⟨z, ?_⟩
    have hzv : ((F.H0 𝒰).subtype.baseChange A) z = y := congrArg Subtype.val hz
    rw [hzv, LinearEquiv.apply_symm_apply]
  choose z hz using hz
  have hcoef : ∀ i, ∃ cv : Fin n → A, ∑ j, cv j • ((1 : A) ⊗ₜ[R] g j) = z i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun A).mp (by rw [hspanA]; exact Submodule.mem_top)
  choose cv hcv using hcoef

  obtain hm : ∀ j, ∃ x : Γ(M, ⊤), toCochain f M 𝒰 x = (g j : F.cochain 𝒰 0) := fun j =>
    exists_toCochain_eq f M 𝒰 _ (g j).2
  choose m hm using hm

  let η : Γ(M, ⊤) → Γ(MA, ⊤) := fun x => unitApp p₁ M ⊤ x

  have hE1 : ∀ j, E 0 ((1 : A) ⊗ₜ[R] (g j : F.cochain 𝒰 0))
      = toCochain p₂ MA (𝒰.baseChange f A) (η (m j)) := by
    intro j
    funext s
    rw [hEf 0 1 (g j : F.cochain 𝒰 0) s, one_smul, ← hm j, toCochain_apply]
    have h2 := unitApp_map p₁ M (homOfLE (le_top : 𝒰.inter s ≤ ⊤))
      (homOfLE (le_top : p₁ ⁻¹ᵁ 𝒰.inter s ≤ p₁ ⁻¹ᵁ ⊤)) (m j)
    change FA.res (𝒰.baseChange_inter_le f A s)
        (unitApp p₁ M (𝒰.inter s) (M.presheaf.map (homOfLE (le_top : 𝒰.inter s ≤ ⊤)).op (m j)))
      = MA.presheaf.map (homOfLE (le_top : (𝒰.baseChange f A).inter s ≤ ⊤)).op (unitApp p₁ M ⊤ (m j))
    rw [h2, OModulePresheaf.ofModules_res_apply]
    exact map_map MA _ _ _ _

  have hτ : ∀ i, τ i = ∑ j, cv i j • η (m j) := by
    intro i
    apply toCochain_injective p₂ MA (𝒰.baseChange f A)
    rw [← hz i, ← hcv i, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul, LinearMap.baseChange_tmul, Submodule.subtype_apply, LinearEquiv.map_smul, hE1 j,
      LinearMap.map_smul]
  refine ⟨n, Fin.cons 0 m, fun i => Fin.cons 0 (cv i), fun i => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_smul, zero_add]
  rw [hτ i]
  refine Finset.sum_congr rfl fun j _ => ?_

  have happ : p₂.appLE ⊤ ⊤ le_top = p₂.app ⊤ := Scheme.Hom.appLE_eq_app p₂
  change ((Scheme.ΓSpecIso (.of A)).inv ≫ p₂.appLE ⊤ ⊤ le_top).hom (cv i j) • η (m j) = _
  rw [happ]
  rfl

end Main

end ReducedBaseChangeSections

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M, ⊤) = r)
    (A : Type u) [CommRing A] [Algebra R A]
    {k : ℕ} (τ : Fin k → Γ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤)) :
    ∃ (N : ℕ) (m : Fin (N + 1) → Γ(M, ⊤)) (c : Fin k → Fin (N + 1) → A), ∀ i,
      τ i = ∑ j, ((Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)).appTop
                    ((Scheme.ΓSpecIso (.of A)).inv (c i j))) •
        (show Γ((Scheme.Modules.pullback
                  (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤) from
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app ⊤) (m j)) :=
  ReducedBaseChangeSections.main f M htriv r hconst A τ
end S_AlgebraicGeometry_Scheme_Modules_exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding OModulePresheaf

theorem AlgebraicGeometry.Scheme.Modules.exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (r : ℕ)
    (hconst : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M, ⊤) = r)
    (A : Type u) [CommRing A] [Algebra R A]
    {k : ℕ} (τ : Fin k → Γ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤)) :
    ∃ (N : ℕ) (m : Fin (N + 1) → Γ(M, ⊤)) (c : Fin k → Fin (N + 1) → A), ∀ i,
      τ i = ∑ j, ((Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)).appTop
                    ((Scheme.ΓSpecIso (.of A)).inv (c i j))) •
        (show Γ((Scheme.Modules.pullback
                  (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤) from
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app ⊤) (m j)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_bijective_smul_of_le_preimage_basicOpen_of_forall_isMaximal
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace SeesawAffine

section Transport

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) {M N : V.Modules}

def sectionsEquivOfIso (e : M ≅ N) :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π N ⊤
    Γ(M, ⊤) ≃ₗ[R] Γ(N, ⊤) :=
  letI := Scheme.TwoAffineOpenCover.algebraOfHom π ⊤
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π N ⊤
  { toFun := fun x => Scheme.Modules.Hom.app e.hom ⊤ x
    invFun := fun y => Scheme.Modules.Hom.app e.inv ⊤ y
    map_add' := fun x y => map_add _ x y
    map_smul' := fun r x => by
      show Scheme.Modules.Hom.app e.hom ⊤ ((algebraMap R Γ(V, ⊤) r) • x)
        = (algebraMap R Γ(V, ⊤) r) • Scheme.Modules.Hom.app e.hom ⊤ x
      exact Scheme.Modules.Hom.app_smul _ _ _
    left_inv := fun x => by
      change (Scheme.Modules.Hom.app e.hom ⊤ ≫ Scheme.Modules.Hom.app e.inv ⊤) x = x
      rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
    right_inv := fun y => by
      change (Scheme.Modules.Hom.app e.inv ⊤ ≫ Scheme.Modules.Hom.app e.hom ⊤) y = y
      rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl }

variable (V) in

def unitSectionsEquiv :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π (SheafOfModules.unit V.ringCatSheaf) ⊤
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π ⊤
    Γ(SheafOfModules.unit V.ringCatSheaf, ⊤) ≃ₗ[R] Γ(V, ⊤) :=
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π (SheafOfModules.unit V.ringCatSheaf) ⊤
  letI := Scheme.TwoAffineOpenCover.algebraOfHom π ⊤
  { toFun := fun x => (show Γ(V, ⊤) from x)
    invFun := fun y => (show Γ(SheafOfModules.unit V.ringCatSheaf, ⊤) from y)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem finrank_eq_one_of_iso_unit {K : Type u} [Field K] {W : Scheme.{u}} (ϖ : W ⟶ Spec (.of K))
    (hO : letI := Scheme.TwoAffineOpenCover.algebraOfHom ϖ ⊤; Function.Bijective (algebraMap K Γ(W, ⊤)))
    (N : W.Modules) (e : N ≅ SheafOfModules.unit W.ringCatSheaf) :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom ϖ N ⊤
    Module.finrank K Γ(N, ⊤) = 1 := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom ϖ ⊤
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom ϖ N ⊤
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom ϖ (SheafOfModules.unit W.ringCatSheaf) ⊤
  let e' : Γ(N, ⊤) ≃ₗ[K] K := (sectionsEquivOfIso ϖ e).trans ((unitSectionsEquiv W ϖ).trans
    (LinearEquiv.ofBijective (Algebra.linearMap K Γ(W, ⊤)) hO).symm)
  rw [e'.finrank_eq, Module.finrank_self]

end Transport

section Frame

variable {W : Scheme.{u}}

lemma app_map {N N' : W.Modules} (φ : N ⟶ N') {U U' : W.Opens} (i : U' ⟶ U) (n : Γ(N, U)) :
    φ.app U' (N.presheaf.map i.op n) = N'.presheaf.map i.op (φ.app U n) := by
  have h := φ.mapPresheaf.naturality i.op
  exact ConcreteCategory.congr_hom h n

abbrev unitOne (U : W.Opens) : Γ((SheafOfModules.unit W.ringCatSheaf : W.Modules), U) :=
  (show Γ(W, U) from 1)

theorem map_unitOne {U U' : W.Opens} (i : U' ⟶ U) :
    (Scheme.Modules.presheaf (SheafOfModules.unit W.ringCatSheaf : W.Modules)).map i.op (unitOne U)
      = unitOne U' := by
  change (W.presheaf.map i.op).hom 1 = 1
  exact map_one _

theorem bijective_smul_map_inv_one (N : W.Modules) (e : N ≅ SheafOfModules.unit W.ringCatSheaf)
    (U : W.Opens) :
    Function.Bijective fun a : Γ(W, U) =>
      a • (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.inv.app ⊤ (unitOne ⊤)) : Γ(N, U)) := by
  have hfun : (fun a : Γ(W, U) =>
      a • (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.inv.app ⊤ (unitOne ⊤)) : Γ(N, U)))
      = (fun a : Γ(W, U) => e.inv.app U (show Γ((SheafOfModules.unit W.ringCatSheaf : W.Modules), U) from a)) := by
    funext a
    rw [← app_map, map_unitOne, ← Scheme.Modules.Hom.app_smul]
    congr 1
    change a * 1 = a
    exact mul_one a
  rw [hfun]
  exact ConcreteCategory.bijective_of_isIso (e.inv.app U)

end Frame

section Jacobson

variable {R : Type u} [CommRing R]

theorem closedPoints_primeSpectrum :
    closedPoints (PrimeSpectrum R) = {𝔪 | 𝔪.asIdeal.IsMaximal} := by
  ext 𝔪
  exact PrimeSpectrum.isClosed_singleton_iff_isMaximal 𝔪

variable [IsJacobsonRing R]

theorem eq_univ_of_isOpen_of_forall_isMaximal {U : Set (PrimeSpectrum R)} (hU : IsOpen U)
    (h : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal → 𝔪 ∈ U) : U = Set.univ := by
  have hZ : closure (Uᶜ ∩ closedPoints (PrimeSpectrum R)) = Uᶜ :=
    JacobsonSpace.closure_inter_closedPoints hU.isClosed_compl
  have hempty : Uᶜ ∩ closedPoints (PrimeSpectrum R) = ∅ := by
    ext 𝔪
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, closedPoints_primeSpectrum, Set.mem_setOf_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h𝔪 hmax
    exact h𝔪 (h 𝔪 hmax)
  rw [hempty, closure_empty] at hZ
  exact Set.compl_empty_iff.mp hZ.symm

theorem eq_one_of_isClosed_of_forall_isMaximal (h : PrimeSpectrum R → ℕ) (h2 : IsClosed {𝔭 | 2 ≤ h 𝔭})
    (h1 : IsClosed {𝔭 | 1 ≤ h 𝔭}) (hmax : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal → h 𝔪 = 1)
    (𝔭 : PrimeSpectrum R) : h 𝔭 = 1 := by
  have hlt : {𝔭 : PrimeSpectrum R | 2 ≤ h 𝔭}ᶜ = Set.univ :=
    eq_univ_of_isOpen_of_forall_isMaximal h2.isOpen_compl fun 𝔪 h𝔪 => by
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, hmax 𝔪 h𝔪]; omega
  have hge : {𝔭 : PrimeSpectrum R | 1 ≤ h 𝔭} = Set.univ := by
    have hZ := JacobsonSpace.closure_inter_closedPoints h1
    have hsub : {𝔭 : PrimeSpectrum R | 1 ≤ h 𝔭} ∩ closedPoints (PrimeSpectrum R)
        = closedPoints (PrimeSpectrum R) := by
      refine Set.inter_eq_right.mpr fun 𝔪 h𝔪 => ?_
      rw [closedPoints_primeSpectrum] at h𝔪
      simp only [Set.mem_setOf_eq, hmax 𝔪 h𝔪, le_refl]
    rw [hsub, closure_closedPoints] at hZ
    exact hZ.symm
  have h𝔭2 : 𝔭 ∈ ({𝔭 : PrimeSpectrum R | 2 ≤ h 𝔭}ᶜ) := hlt ▸ Set.mem_univ 𝔭
  have h𝔭1 : 𝔭 ∈ {𝔭 : PrimeSpectrum R | 1 ≤ h 𝔭} := hge ▸ Set.mem_univ 𝔭
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at h𝔭2 h𝔭1
  omega

end Jacobson

section PullbackSections

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) (L : Y.Modules)
  (K : Type u) [CommRing K] [Algebra R K]

abbrev eta (x : Γ(L, ⊤)) :
    Γ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R K))).obj L, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (Limits.pullback.fst f (specMap R K))).unit.app L).app ⊤ x

theorem eta_add (x y : Γ(L, ⊤)) : eta f L K (x + y) = eta f L K x + eta f L K y := map_add _ x y

theorem eta_sum {ι : Type*} (s : Finset ι) (x : ι → Γ(L, ⊤)) :
    eta f L K (∑ i ∈ s, x i) = ∑ i ∈ s, eta f L K (x i) := map_sum _ x s

theorem eta_smul (s : Γ(Y, ⊤)) (x : Γ(L, ⊤)) :
    eta f L K (s • x) = (Limits.pullback.fst f (specMap R K)).appTop s • eta f L K x :=
  Scheme.Modules.Hom.app_smul _ s x

theorem appTop_snd_algebraMap (b : R) :
    (Limits.pullback.snd f (specMap R K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (algebraMap R K b))
      = (Limits.pullback.fst f (specMap R K)).appTop
          (letI := algebraOfHom f ⊤; algebraMap R Γ(Y, ⊤) b) := by
  letI := algebraOfHom f ⊤
  have h1 : (letI := algebraOfHom f ⊤; algebraMap R Γ(Y, ⊤) b)
      = f.appTop ((Scheme.ΓSpecIso (.of R)).inv b) := by
    have happ : f.appLE ⊤ ⊤ le_top = f.app ⊤ := Scheme.Hom.appLE_eq_app f
    change (f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of R)).inv b) = _
    rw [happ]
  rw [h1]
  change ((Scheme.ΓSpecIso (.of K)).inv ≫ (Limits.pullback.snd f (specMap R K)).appTop)
      (CommRingCat.ofHom (algebraMap R K) b) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫
        (Limits.pullback.fst f (specMap R K)).appTop) b
  rw [← Scheme.Hom.comp_appTop, Limits.pullback.condition, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]
  rfl

end PullbackSections

section Maximal

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

theorem exists_frame_of_isMaximal
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [IsProper f] [Flat f] (L : Y.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hconst : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj L) ⊤
      Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj L, ⊤) = 1)
    (𝔪 : PrimeSpectrum R) (h𝔪 : 𝔪.asIdeal.IsMaximal)
    (e : (Scheme.Modules.pullback (Limits.pullback.fst f (specMap R 𝔪.asIdeal.ResidueField))).obj L ≅
      SheafOfModules.unit (Limits.pullback f (specMap R 𝔪.asIdeal.ResidueField)).ringCatSheaf) :
    ∃ (g : R) (m : Γ(L, ⊤)), g ∉ 𝔪.asIdeal ∧ ∀ V : Y.Opens, V ≤ f ⁻¹ᵁ (PrimeSpectrum.basicOpen g) →
      Function.Bijective fun a : Γ(Y, V) => a • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m : Γ(L, V)) := by
  haveI := h𝔪
  let K := 𝔪.asIdeal.ResidueField
  let p₁ := Limits.pullback.fst f (specMap R K)
  let LK : (Limits.pullback f (specMap R K)).Modules := (Scheme.Modules.pullback p₁).obj L
  let σ : Γ(LK, ⊤) := e.inv.app ⊤ (unitOne ⊤)

  obtain ⟨N, m', c, hc⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq
      f L hL.1 1 hconst K (k := 1) (fun _ => σ)
  have hσ := hc 0

  have hlift : ∀ j, ∃ b : R, algebraMap R K b = c 0 j := fun j =>
    Ideal.algebraMap_residueField_surjective 𝔪.asIdeal (c 0 j)
  choose b hb using hlift
  letI := algebraOfHom f ⊤
  letI := moduleSectionsOfHom f L ⊤
  let m : Γ(L, ⊤) := ∑ j, b j • m' j
  have hm : eta f L K m = σ := by
    rw [hσ, eta_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change eta f L K ((algebraMap R Γ(Y, ⊤) (b j)) • m' j) = _
    rw [eta_smul, ← appTop_snd_algebraMap, hb]

  have hframe : ∀ V' : (Limits.pullback f (specMap R K)).Opens,
      Function.Bijective fun a : Γ(Limits.pullback f (specMap R K), V') =>
        a • (LK.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op (eta f L K m) : Γ(LK, V')) := by
    rw [hm]
    exact bijective_smul_map_inv_one LK e

  obtain ⟨g, hg, hloc⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_basicOpen_forall_exists_frame_of_frame_pullback f L hL
      (ι := Fin 1) (fun _ => m) K 𝔪 (Ideal.ker_algebraMap_residueField 𝔪.asIdeal)
      (fun z => ⟨0, ⊤, trivial, fun V' _ => hframe V'⟩)

  refine ⟨g, m, hg, fun V hV => ?_⟩
  refine AlgebraicGeometry.Scheme.Modules.bijective_smul_of_forall_exists_bijective_smul L m V
    fun x hx => ?_
  obtain ⟨-, U, hxU, hU⟩ := hloc x (hV hx)
  exact ⟨U, hxU, hU⟩

end Maximal

section Main

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

theorem main
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] [IsJacobsonRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [IsProper f] [Flat f]
    (hO : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)) ⊤
      Function.Bijective (algebraMap 𝔭.asIdeal.ResidueField
        Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField), ⊤)))
    (L : Y.Modules) (hL : Scheme.Modules.IsInvertible L)
    (htriv : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal →
      Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔪.asIdeal.ResidueField))).obj L ≅
        SheafOfModules.unit
          (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R 𝔪.asIdeal.ResidueField)).ringCatSheaf))
    (𝔭 : PrimeSpectrum R) :
    ∃ (g : R) (m : Γ(L, ⊤)), g ∉ 𝔭.asIdeal ∧ ∀ V : Y.Opens, V ≤ f ⁻¹ᵁ (PrimeSpectrum.basicOpen g) →
      Function.Bijective fun a : Γ(Y, V) => a • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m : Γ(L, V)) := by

  let h0 : PrimeSpectrum R → ℕ := fun 𝔭 =>
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
      (Limits.pullback.snd f (specMap R 𝔭.asIdeal.ResidueField))
      ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj L) ⊤
    Module.finrank 𝔭.asIdeal.ResidueField
      Γ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj L, ⊤)
  have hSC : ∀ n, IsClosed {𝔭 : PrimeSpectrum R | n ≤ h0 𝔭} := fun n =>
    AlgebraicGeometry.Scheme.Modules.isClosed_setOf_le_finrank_sections_pullback_residueField f L hL.1 n
  have hmax : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal → h0 𝔪 = 1 := fun 𝔪 h𝔪 => by
    obtain ⟨e⟩ := htriv 𝔪 h𝔪
    exact finrank_eq_one_of_iso_unit (Limits.pullback.snd f (specMap R 𝔪.asIdeal.ResidueField)) (hO 𝔪) _ e
  have hconst : ∀ 𝔭, h0 𝔭 = 1 := eq_one_of_isClosed_of_forall_isMaximal h0 (hSC 2) (hSC 1) hmax

  have hloc : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal → ∃ (g : R) (m : Γ(L, ⊤)), g ∉ 𝔪.asIdeal ∧
      ∀ V : Y.Opens, V ≤ f ⁻¹ᵁ (PrimeSpectrum.basicOpen g) →
        Function.Bijective fun a : Γ(Y, V) => a • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m : Γ(L, V)) :=
    fun 𝔪 h𝔪 => by
      obtain ⟨e⟩ := htriv 𝔪 h𝔪
      exact exists_frame_of_isMaximal f L hL hconst 𝔪 h𝔪 e

  let U : Set (PrimeSpectrum R) :=
    ⋃ (𝔪 : PrimeSpectrum R) (h𝔪 : 𝔪.asIdeal.IsMaximal), (PrimeSpectrum.basicOpen (hloc 𝔪 h𝔪).choose : Set _)
  have hU : IsOpen U :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => (PrimeSpectrum.basicOpen _).isOpen
  have hUmax : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal → 𝔪 ∈ U := fun 𝔪 h𝔪 =>
    Set.mem_iUnion₂.mpr ⟨𝔪, h𝔪, (PrimeSpectrum.mem_basicOpen _ _).mpr (hloc 𝔪 h𝔪).choose_spec.choose_spec.1⟩
  have h𝔭U : 𝔭 ∈ U := (eq_univ_of_isOpen_of_forall_isMaximal hU hUmax).symm ▸ Set.mem_univ 𝔭
  obtain ⟨𝔪, h𝔪, h𝔭g⟩ := Set.mem_iUnion₂.mp h𝔭U
  obtain ⟨m, -, hframe⟩ := (hloc 𝔪 h𝔪).choose_spec
  exact ⟨_, m, (PrimeSpectrum.mem_basicOpen _ _).mp h𝔭g, hframe⟩

end Main

end SeesawAffine

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] [IsJacobsonRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [IsProper f] [Flat f]
    (hO : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)) ⊤
      Function.Bijective (algebraMap 𝔭.asIdeal.ResidueField
        Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField), ⊤)))
    (L : Y.Modules) (hL : Scheme.Modules.IsInvertible L)
    (htriv : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal →
      Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔪.asIdeal.ResidueField))).obj L ≅
        SheafOfModules.unit
          (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R 𝔪.asIdeal.ResidueField)).ringCatSheaf))
    (𝔭 : PrimeSpectrum R) :
    ∃ (g : R) (m : Γ(L, ⊤)), g ∉ 𝔭.asIdeal ∧ ∀ V : Y.Opens, V ≤ f ⁻¹ᵁ (PrimeSpectrum.basicOpen g) →
      Function.Bijective fun a : Γ(Y, V) =>
        a • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m : Γ(L, V)) :=
  SeesawAffine.main f hO L hL htriv 𝔭
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_bijective_smul_of_le_preimage_basicOpen_of_forall_isMaximal
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_bijective_smul_of_le_preimage_basicOpen_of_forall_isMaximal
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] [IsJacobsonRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [IsProper f] [Flat f]
    (hO : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)) ⊤
      Function.Bijective (algebraMap 𝔭.asIdeal.ResidueField
        Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField), ⊤)))
    (L : Y.Modules) (hL : Scheme.Modules.IsInvertible L)
    (htriv : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal →
      Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔪.asIdeal.ResidueField))).obj L ≅
        SheafOfModules.unit
          (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R 𝔪.asIdeal.ResidueField)).ringCatSheaf))
    (𝔭 : PrimeSpectrum R) :
    ∃ (g : R) (m : Γ(L, ⊤)), g ∉ 𝔭.asIdeal ∧ ∀ V : Y.Opens, V ≤ f ⁻¹ᵁ (PrimeSpectrum.basicOpen g) →
      Function.Bijective fun a : Γ(Y, V) =>
        a • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m : Γ(L, V)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_bijective_smul_of_le_preimage_basicOpen_of_forall_isMaximal.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_nonempty_pullback_baseChangeSnd_iso_unit_of_forall_point
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec
attribute [-simp] DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

noncomputable section

namespace SeesawLocal

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

section Base

variable (k : Type u) [Field k] {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))

theorem finiteType_sections [LocallyOfFiniteType t] (V : T.Opens) (hV : IsAffineOpen V) :
    letI := algebraOfHom t V
    Algebra.FiniteType k Γ(T, V) := by
  have h1 : (t.appLE ⊤ V le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType t inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  have h2 : ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appLE ⊤ V le_top).hom.FiniteType := by
    rw [CommRingCat.hom_comp]
    exact h1.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  exact h2

theorem bijective_algebraMap_residueField [IsAlgClosed k] (R : Type u) [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (𝔪 : PrimeSpectrum R) (h𝔪 : 𝔪.asIdeal.IsMaximal) :
    Function.Bijective (algebraMap k 𝔪.asIdeal.ResidueField) := by
  haveI : Algebra.FiniteType k 𝔪.asIdeal.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k R _)
      (Ideal.algebraMap_residueField_surjective 𝔪.asIdeal)
  haveI : Module.Finite k 𝔪.asIdeal.ResidueField := finite_of_finite_type_of_isJacobsonRing k _
  haveI : Algebra.IsIntegral k 𝔪.asIdeal.ResidueField := Algebra.IsIntegral.of_finite k _
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem fromSpec_comp (V : T.Opens) (hV : IsAffineOpen V) :
    letI := algebraOfHom t V
    hV.fromSpec ≫ t = specMap k Γ(T, V) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) hV (le_top : V ≤ t ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  exact h.symm

end Base

theorem algebraMap_algebraOfHom_top {R : Type u} [CommRing R] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of R))
    (r : R) :
    (letI := algebraOfHom p ⊤; algebraMap R Γ(Y, ⊤) r) = p.appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
  have happ : p.appLE ⊤ ⊤ le_top = p.app ⊤ := Scheme.Hom.appLE_eq_app p
  change (p.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of R)).inv r) = _
  rw [happ]

theorem bijective_algebraMap_of_iso {R : Type u} [CommRing R] {Y Y' : Scheme.{u}}
    (p : Y ⟶ Spec (.of R)) (p' : Y' ⟶ Spec (.of R)) (e : Y' ≅ Y) (he : p' = e.hom ≫ p)
    (h : letI := algebraOfHom p ⊤; Function.Bijective (algebraMap R Γ(Y, ⊤))) :
    letI := algebraOfHom p' ⊤; Function.Bijective (algebraMap R Γ(Y', ⊤)) := by
  subst he
  have key : (letI := algebraOfHom (e.hom ≫ p) ⊤; (algebraMap R Γ(Y', ⊤) : R → Γ(Y', ⊤))) =
      e.hom.appTop ∘ (letI := algebraOfHom p ⊤; (algebraMap R Γ(Y, ⊤) : R → Γ(Y, ⊤))) := by
    funext r
    simp only [Function.comp_apply, algebraMap_algebraOfHom_top, Scheme.Hom.comp_appTop]
    rfl
  rw [key]
  haveI : IsIso e.hom.appTop := (inferInstance : IsIso (e.hom.app ⊤))
  exact (ConcreteCategory.bijective_of_isIso e.hom.appTop).comp h

section Fibre

variable (k : Type u) [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
  (R : Type u) [CommRing R] [Algebra k R] (K : Type u) [CommRing K] [Algebra R K] [Algebra k K]
  [IsScalarTower k R K]

theorem specMap_comp : specMap R K ≫ specMap k R = specMap k K := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

def fibreIso :
    pullback (pullback.snd c (specMap k R)) (specMap R K) ≅ pullback c (specMap k K) :=
  pullbackLeftPullbackSndIso c (specMap k R) (specMap R K) ≪≫ pullback.congrHom rfl (specMap_comp k R K)

@[reassoc]
theorem fibreIso_hom_snd :
    (fibreIso k c R K).hom ≫ pullback.snd c (specMap k K) =
      pullback.snd (pullback.snd c (specMap k R)) (specMap R K) := by
  simp only [fibreIso, Iso.trans_hom, Category.assoc]
  rw [pullback.congrHom_hom, pullback.lift_snd]
  simp

end Fibre

theorem bijective_algebraMap_sections_fibre (k : Type u) [Field k] {X : Scheme.{u}}
    (c : X ⟶ Spec (CommRingCat.of k)) [IsSeparated c] [QuasiCompact c]
    (hX : letI := algebraOfHom c ⊤; Function.Bijective (algebraMap k Γ(X, ⊤)))
    (R : Type u) [CommRing R] [Algebra k R] (𝔭 : PrimeSpectrum R) :
    letI := algebraOfHom (pullback.snd (pullback.snd c (specMap k R))
      (specMap R 𝔭.asIdeal.ResidueField)) ⊤
    Function.Bijective (algebraMap 𝔭.asIdeal.ResidueField
      Γ(pullback (pullback.snd c (specMap k R)) (specMap R 𝔭.asIdeal.ResidueField), ⊤)) :=
  bijective_algebraMap_of_iso _ _ (fibreIso k c R 𝔭.asIdeal.ResidueField)
    (fibreIso_hom_snd k c R _).symm
    (AlgebraicGeometry.Scheme.bijective_algebraMap_sections_baseChange_of_bijective_of_field k c hX _)

section BC

variable {R : Type u} [CommRing R] {C T T' : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)} (s : SchemeHomOver t' t)

@[reassoc]
theorem baseChangeSnd_fst : baseChangeSnd c s ≫ pullback.fst c t = pullback.fst c t' := by
  unfold baseChangeSnd
  rw [pullback.lift_fst, Category.comp_id]

@[reassoc]
theorem baseChangeSnd_snd : baseChangeSnd c s ≫ pullback.snd c t = pullback.snd c t' ≫ s.1 := by
  unfold baseChangeSnd
  rw [pullback.lift_snd]

theorem isOpenImmersion_baseChangeSnd [IsOpenImmersion s.1] : IsOpenImmersion (baseChangeSnd c s) := by
  unfold baseChangeSnd
  infer_instance

theorem range_baseChangeSnd [IsOpenImmersion s.1] :
    Set.range (baseChangeSnd c s) = pullback.snd c t ⁻¹' Set.range s.1 := by
  unfold baseChangeSnd
  rw [Scheme.Pullback.range_map]
  have h1 : Set.range (𝟙 C) = Set.univ := Set.range_eq_univ.mpr fun x => ⟨x, by simp⟩
  rw [h1, Set.preimage_univ, Set.univ_inter]

end BC

section MaxFibre

variable (k : Type u) [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (R : Type u) [CommRing R] [Algebra k R] (i : Spec (.of R) ⟶ T) (hi : i ≫ t = specMap k R)
    (K : Type u) [Field K] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    (hK : Function.Bijective (algebraMap k K))

def pointOf : Spec (.of k) ⟶ T :=
  Spec.map (CommRingCat.ofHom (((RingEquiv.ofBijective _ hK).symm : K →+* k).comp (algebraMap R K))) ≫ i

include hi in
theorem pointOf_comp : pointOf k R i K hK ≫ t = 𝟙 _ := by
  rw [pointOf, Category.assoc, hi, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : (((RingEquiv.ofBijective _ hK).symm : K →+* k).comp (algebraMap R K)).comp (algebraMap k R) =
      RingHom.id k := by
    ext a
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingHom.id_apply]
    rw [← IsScalarTower.algebraMap_apply]
    exact (RingEquiv.ofBijective _ hK).symm_apply_apply a
  rw [this, CommRingCat.ofHom_id]
  exact Spec.map_id _

omit [Algebra k R] [IsScalarTower k R K] in
theorem specMap_pointOf :
    specMap k K ≫ Spec.map (CommRingCat.ofHom
      (((RingEquiv.ofBijective _ hK).symm : K →+* k).comp (algebraMap R K))) = specMap R K := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  exact (RingEquiv.ofBijective _ hK).apply_symm_apply _

def fibreToPoint :
    pullback (pullback.snd c (specMap k R)) (specMap R K) ⟶ pullback c (𝟙 (Spec (.of k))) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst c (specMap k R)) (pullback.snd _ _ ≫ specMap k K)
    (by rw [Category.assoc, pullback.condition, pullback.condition_assoc, Category.assoc,
          Category.comp_id, specMap_comp])

include hi in

theorem fibreToPoint_comp :
    fibreToPoint k c R K ≫ baseChangeSnd c (⟨pointOf k R i K hK, pointOf_comp k t R i hi K hK⟩ :
        SchemeHomOver (𝟙 _) t) =
      pullback.fst _ _ ≫ baseChangeSnd c (⟨i, hi⟩ : SchemeHomOver (specMap k R) t) := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, baseChangeSnd_fst, baseChangeSnd_fst, fibreToPoint,
      pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, baseChangeSnd_snd, baseChangeSnd_snd, fibreToPoint,
      pullback.lift_snd_assoc]
    change pullback.snd _ _ ≫ specMap k K ≫ Spec.map _ ≫ i = _
    rw [← Category.assoc (specMap k K), specMap_pointOf, ← Category.assoc, ← Category.assoc,
      ← pullback.condition]

theorem nonempty_iso_fibre (L : (pullback c t).Modules)
    (hL : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c
      (⟨pointOf k R i K hK, pointOf_comp k t R i hi K hK⟩ : SchemeHomOver (𝟙 _) t))).obj L ≅
        SheafOfModules.unit (pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf)) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.fst (pullback.snd c (specMap k R)) (specMap R K))).obj
          ((Scheme.Modules.pullback (baseChangeSnd c (⟨i, hi⟩ : SchemeHomOver (specMap k R) t))).obj L) ≅
      SheafOfModules.unit (pullback (pullback.snd c (specMap k R)) (specMap R K)).ringCatSheaf) :=
  ⟨(Scheme.Modules.pullbackComp _ _).app L ≪≫
    (Scheme.Modules.pullbackCongr (fibreToPoint_comp k c t R i hi K hK).symm).app L ≪≫
    ((Scheme.Modules.pullbackComp _ _).app L).symm ≪≫
    (Scheme.Modules.pullback _).mapIso hL.some ≪≫
    Scheme.Modules.pullbackUnitIso _⟩

end MaxFibre

section Final

variable (k : Type u) [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (R : Type u) [CommRing R] [Algebra k R] (i : Spec (.of R) ⟶ T) [IsOpenImmersion i]
    (hi : i ≫ t = specMap k R)

theorem range_eq (g : R) (U : T.Opens) (hU : (U : Set T) = i '' (PrimeSpectrum.basicOpen g).1) :
    Set.range (baseChangeSnd c (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ t) t)) =
      Set.range (((pullback.snd c (specMap k R)) ⁻¹ᵁ (PrimeSpectrum.basicOpen g)).ι ≫
        baseChangeSnd c (⟨i, hi⟩ : SchemeHomOver (specMap k R) t)) := by
  have hcomp : ∀ y, (((pullback.snd c (specMap k R)) ⁻¹ᵁ (PrimeSpectrum.basicOpen g)).ι ≫
      baseChangeSnd c (⟨i, hi⟩ : SchemeHomOver (specMap k R) t)) y =
        baseChangeSnd c (⟨i, hi⟩ : SchemeHomOver (specMap k R) t)
          ((((pullback.snd c (specMap k R)) ⁻¹ᵁ (PrimeSpectrum.basicOpen g)).ι) y) :=
    fun y => Scheme.Hom.comp_apply _ _ y
  have hsnd : ∀ y, pullback.snd c t (baseChangeSnd c (⟨i, hi⟩ : SchemeHomOver (specMap k R) t) y) =
      i (pullback.snd c (specMap k R) y) := fun y => by
    rw [← Scheme.Hom.comp_apply, baseChangeSnd_snd, Scheme.Hom.comp_apply]
  rw [range_baseChangeSnd]
  change pullback.snd c t ⁻¹' Set.range U.ι = _
  rw [Scheme.Opens.range_ι, hU]
  ext z
  constructor
  · rintro ⟨q, hq, hz⟩
    have hz' : z ∈ Set.range (baseChangeSnd c (⟨i, hi⟩ : SchemeHomOver (specMap k R) t)) := by
      rw [range_baseChangeSnd]
      exact ⟨q, hz⟩
    obtain ⟨y, rfl⟩ := hz'
    have hy : pullback.snd c (specMap k R) y = q := by
      apply i.isOpenEmbedding.injective
      rw [← hsnd, hz]
    refine ⟨⟨y, ?_⟩, hcomp _⟩
    change pullback.snd c (specMap k R) y ∈ PrimeSpectrum.basicOpen g
    rw [hy]
    exact hq
  · rintro ⟨y, rfl⟩
    rw [hcomp]
    exact ⟨_, y.2, (hsnd _).symm⟩

theorem nonempty_iso_of_isFrameOn (L : (pullback c t).Modules) (g : R)
    (m : Γ((Scheme.Modules.pullback (baseChangeSnd c (⟨i, hi⟩ : SchemeHomOver (specMap k R) t))).obj L, ⊤))
    (hm : Scheme.Modules.IsFrameOn m ((pullback.snd c (specMap k R)) ⁻¹ᵁ (PrimeSpectrum.basicOpen g)))
    (U : T.Opens) (hU : (U : Set T) = i '' (PrimeSpectrum.basicOpen g).1) :
    Nonempty ((Scheme.Modules.pullback
        (baseChangeSnd c (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ t) t))).obj L ≅
      SheafOfModules.unit (pullback c (U.ι ≫ t)).ringCatSheaf) := by
  obtain ⟨eW⟩ := AlgebraicGeometry.Scheme.Modules.IsFrameOn.nonempty_pullback_iso_unit hm
    ((pullback.snd c (specMap k R)) ⁻¹ᵁ (PrimeSpectrum.basicOpen g)) le_top le_rfl
  haveI := isOpenImmersion_baseChangeSnd c (⟨i, hi⟩ : SchemeHomOver (specMap k R) t)
  haveI := isOpenImmersion_baseChangeSnd c (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ t) t)
  let φ := IsOpenImmersion.isoOfRangeEq _ _ (range_eq k c t R i hi g U hU)
  have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (range_eq k c t R i hi g U hU)
  exact ⟨(Scheme.Modules.pullbackCongr hfac.symm).app L ≪≫
    ((Scheme.Modules.pullbackComp φ.hom _).app L).symm ≪≫
    (Scheme.Modules.pullback φ.hom).mapIso (((Scheme.Modules.pullbackComp _ _).app L).symm ≪≫ eW) ≪≫
    Scheme.Modules.pullbackUnitIso φ.hom⟩

end Final

theorem main (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    [IsProper c] [IsIntegral X]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] [IsReduced T]
    (L : (Limits.pullback c t).Modules) (hL : Scheme.Modules.IsInvertible L)
    (htriv : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) t,
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd c τ)).obj L ≅
        SheafOfModules.unit (Limits.pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf))
    (x : T) :
    ∃ U : T.Opens, x ∈ U ∧ Nonempty ((Scheme.Modules.pullback
        (baseChangeSnd c (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ t) t))).obj L ≅
      SheafOfModules.unit (Limits.pullback c (U.ι ≫ t)).ringCatSheaf) := by

  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : T.Opens) from trivial)
  letI : Algebra k Γ(T, V) := algebraOfHom t V
  haveI : Algebra.FiniteType k Γ(T, V) := finiteType_sections k t V hV
  haveI : IsNoetherianRing Γ(T, V) := Algebra.FiniteType.isNoetherianRing k _
  haveI : IsJacobsonRing Γ(T, V) := isJacobsonRing_of_finiteType (A := k)
  have hi : hV.fromSpec ≫ t = specMap k Γ(T, V) := fromSpec_comp k t V hV

  have hX := AlgebraicGeometry.Scheme.bijective_algebraMap_sections_of_isProper_of_isIntegral k c
  have hO := bijective_algebraMap_sections_fibre k c hX Γ(T, V)
  have hL' : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback
      (baseChangeSnd c (⟨hV.fromSpec, hi⟩ : SchemeHomOver (specMap k Γ(T, V)) t))).obj L) :=
    hL.pullback _

  have htriv' : ∀ 𝔪 : PrimeSpectrum Γ(T, V), 𝔪.asIdeal.IsMaximal →
      Nonempty ((Scheme.Modules.pullback
        (pullback.fst (pullback.snd c (specMap k Γ(T, V))) (specMap Γ(T, V) 𝔪.asIdeal.ResidueField))).obj
          ((Scheme.Modules.pullback
            (baseChangeSnd c (⟨hV.fromSpec, hi⟩ : SchemeHomOver (specMap k Γ(T, V)) t))).obj L) ≅
        SheafOfModules.unit (pullback (pullback.snd c (specMap k Γ(T, V)))
          (specMap Γ(T, V) 𝔪.asIdeal.ResidueField)).ringCatSheaf) := fun 𝔪 h𝔪 =>
    nonempty_iso_fibre k c t Γ(T, V) hV.fromSpec hi 𝔪.asIdeal.ResidueField
      (bijective_algebraMap_residueField k Γ(T, V) 𝔪 h𝔪) L (htriv _)

  obtain ⟨g, m, hg, hframe⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_bijective_smul_of_le_preimage_basicOpen_of_forall_isMaximal
      (pullback.snd c (specMap k Γ(T, V))) hO _ hL' htriv' (hV.primeIdealOf ⟨x, hxV⟩)
  refine ⟨T.basicOpen g, ?_, nonempty_iso_of_isFrameOn k c t Γ(T, V) hV.fromSpec hi L g m
    (fun W hWU hWV => hframe W hWV) (T.basicOpen g) ?_⟩
  · have hx : hV.fromSpec (hV.primeIdealOf ⟨x, hxV⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
    rw [← hx]
    change hV.primeIdealOf ⟨x, hxV⟩ ∈ hV.fromSpec ⁻¹ᵁ (T.basicOpen g)
    rw [hV.fromSpec_preimage_basicOpen]
    exact hg
  · rw [← hV.fromSpec_image_basicOpen]
    rfl

end SeesawLocal

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra in
theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    [IsProper c] [IsIntegral X]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] [IsReduced T]
    (L : (Limits.pullback c t).Modules) (hL : Scheme.Modules.IsInvertible L)
    (htriv : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) t,
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd c τ)).obj L ≅
        SheafOfModules.unit (Limits.pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf))
    (x : T) :
    ∃ U : T.Opens, x ∈ U ∧ Nonempty ((Scheme.Modules.pullback
        (baseChangeSnd c (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ t) t))).obj L ≅
      SheafOfModules.unit (Limits.pullback c (U.ι ≫ t)).ringCatSheaf) :=
  SeesawLocal.main k c t L hL htriv x
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_nonempty_pullback_baseChangeSnd_iso_unit_of_forall_point
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW
attribute [-instance] SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU
attribute [-instance] AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq
attribute [-simp] AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_nonempty_pullback_baseChangeSnd_iso_unit_of_forall_point
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    [IsProper c] [IsIntegral X]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] [IsReduced T]
    (L : (Limits.pullback c t).Modules) (hL : Scheme.Modules.IsInvertible L)
    (htriv : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) t,
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd c τ)).obj L ≅
        SheafOfModules.unit (Limits.pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf))
    (x : T) :
    ∃ U : T.Opens, x ∈ U ∧ Nonempty ((Scheme.Modules.pullback
        (baseChangeSnd c (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ t) t))).obj L ≅
      SheafOfModules.unit (Limits.pullback c (U.ι ≫ t)).ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_nonempty_pullback_baseChangeSnd_iso_unit_of_forall_point.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_forall_pullbackAlong_point
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec
attribute [-simp] DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

namespace SeesawTriviality

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
  [IsProper c] [IsIntegral X] (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] [IsReduced T]

theorem hH0 (A : Type u) [CommRing A] [Algebra k A] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap k A)) ⊤
    Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap k A), ⊤)) :=
  Scheme.bijective_algebraMap_sections_baseChange_of_bijective_of_field k c
    (Scheme.bijective_algebraMap_sections_of_isProper_of_isIntegral k c) A

theorem main (M : RigidifiedLineBundle c ε t)
    (hM : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) t,
      Nonempty ((M.pullbackAlong τ).L ≅
        SheafOfModules.unit (Limits.pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf)) :
    Nonempty (M.L ≅ SheafOfModules.unit (Limits.pullback c t).ringCatSheaf) := by

  have hloc := fun x : T =>
    Scheme.Modules.IsInvertible.exists_nonempty_pullback_baseChangeSnd_iso_unit_of_forall_point k c t M.L
      M.isInvertible hM x
  choose U hxU hU using hloc

  have key := RigidifiedLineBundle.nonempty_iso_of_pullbackAlong_openCover_of_bijective_sections k c ε (hH0 k c) t
    (ι := T) (U := fun x => (U x : Scheme.{u})) (fun x => (U x).ι ≫ t)
    (fun x => (⟨(U x).ι, rfl⟩ : SchemeHomOver ((U x).ι ≫ t) t))
    (fun x => ⟨x, by simpa only [Scheme.Opens.range_ι, SetLike.mem_coe] using hxU x⟩)
    M (RigidifiedLineBundle.unit t)
    (fun x => ⟨(hU x).some ≪≫ (Scheme.Modules.pullbackUnitIso _).symm⟩)
  exact key

end SeesawTriviality

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    [IsProper c] [IsIntegral X] (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] [IsReduced T]
    (M : RigidifiedLineBundle c ε t)
    (hM : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) t,
      Nonempty ((M.pullbackAlong τ).L ≅
        SheafOfModules.unit (Limits.pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf)) :
    Nonempty (M.L ≅ SheafOfModules.unit (Limits.pullback c t).ringCatSheaf) :=
  SeesawTriviality.main k c ε t M hM
end S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_forall_pullbackAlong_point
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app
attribute [-simp] PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    [IsProper c] [IsIntegral X] (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] [IsReduced T]
    (M : RigidifiedLineBundle c ε t)
    (hM : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) t,
      Nonempty ((M.pullbackAlong τ).L ≅
        SheafOfModules.unit (Limits.pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf)) :
    Nonempty (M.L ≅ SheafOfModules.unit (Limits.pullback c t).ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_forall_pullbackAlong_point.solution
end
