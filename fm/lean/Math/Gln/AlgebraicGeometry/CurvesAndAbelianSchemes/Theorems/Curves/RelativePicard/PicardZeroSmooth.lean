import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.AlgebraicallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.StageStructureSheafBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.StageHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.OverlapSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.InvertibleIsoOfSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.StageSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TildePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiCoherent.TildeOfLocallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.ProjectiveSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LineBundles.FiniteAffineSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.GluingInvertibleModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.InvertibleSectionsProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.SubfunctorRepresentability
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Subpresheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.ChartSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.OverTotalPresheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.LocalRepresentability
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurveFiniteMap
section
namespace FermatProofs.S_Module_Projective_exists_baseChange_quotient_iso_of_squareZero

universe u

set_option autoImplicit false
set_option maxHeartbeats 9600000

open TensorProduct Polynomial

theorem solution
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (P : Type u) [AddCommGroup P] [Module (R ⧸ I) P]
    [Module.Projective (R ⧸ I) P] [Module.Finite (R ⧸ I) P] :
    ∃ (P' : Type u) (_ : AddCommGroup P') (_ : Module R P'),
      Module.Projective R P' ∧ Module.Finite R P' ∧
      Nonempty (((R ⧸ I) ⊗[R] P') ≃ₗ[R ⧸ I] P) := by
  classical
  letI : Module R P := Module.compHom P (algebraMap R (R ⧸ I))
  have hPsmul : ∀ (r : R) (p : P), r • p = (Ideal.Quotient.mk I r) • p := fun r p => by
    show (algebraMap R (R⧸I) r) • p = _; rw [Ideal.Quotient.algebraMap_eq]
  letI : IsScalarTower R (R ⧸ I) P :=
    ⟨fun r c p => by
      rw [hPsmul, ← smul_assoc, smul_eq_mul, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def]⟩
  have hII : ∀ a ∈ I, ∀ b ∈ I, a * b = 0 := fun a ha b hb => by
    have h := Ideal.mul_mem_mul ha hb; rwa [← pow_two, hI, Ideal.mem_bot] at h
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (R ⧸ I) P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hfs : ∀ p, f (s p) = p := fun p => LinearMap.congr_fun hs p
  let e : Module.End (R⧸I) (Fin n → R⧸I) := s ∘ₗ f
  have he_idem : e * e = e := LinearMap.ext fun v => by
    show s (f (s (f v))) = s (f v); rw [hfs]
  have hesp : ∀ p, e (s p) = s p := fun p => by
    show s (f (s p)) = s p; rw [hfs]
  let q : (Fin n → R) →ₗ[R] (Fin n → R⧸I) :=
    LinearMap.pi fun i => (Algebra.linearMap R (R⧸I)).comp (LinearMap.proj i)
  have hq_apply : ∀ (v : Fin n → R) i, q v i = Ideal.Quotient.mk I (v i) := fun v i => by
    simp only [q, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Algebra.linearMap_apply, Ideal.Quotient.algebraMap_eq]
  have hq_eq_of_surjective_of_finite_ker : Function.Surjective q := fun w => by
    choose g hg using fun i => Ideal.Quotient.mk_surjective (w i)
    exact ⟨g, funext fun i => (hq_apply g i).trans (hg i)⟩
  have hq_ker : ∀ v, q v = 0 ↔ ∀ i, v i ∈ I := fun v => by
    simp only [funext_iff, hq_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨e', he'⟩ :=
    Module.projective_lifting_property q ((e.restrictScalars R).comp q) hq_eq_of_surjective_of_finite_ker
  have he'_reduce : ∀ v, q (e' v) = e (q v) := fun v => LinearMap.congr_fun he' v
  let η : Module.End R (Fin n → R) := e' * e' - e'
  have hη_ker : ∀ v, q (η v) = 0 := fun v => by
    have : q (e' (e' v)) - q (e' v) = 0 := by
      rw [he'_reduce, he'_reduce, ← Module.End.mul_apply, he_idem, sub_self]
    simpa only [η, Module.End.mul_apply, LinearMap.sub_apply, map_sub] using this
  have hη_I : ∀ v i, η v i ∈ I := fun v i => (hq_ker _).mp (hη_ker v) i
  have hbasis : ∀ (w : Fin n → R), w = ∑ j, (w j) • Pi.single j (1 : R) := fun w => by
    ext k; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hηη : η * η = 0 := LinearMap.ext fun v => funext fun i => by
    simp only [Module.End.mul_apply, LinearMap.zero_apply, Pi.zero_apply]
    conv_lhs => rw [hbasis (η v), map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ => hII (η v j) (hη_I v j) _ (hη_I _ i)
  let e'' : Module.End R (Fin n → R) := 3 • (e' * e') - 2 • (e' * e' * e')
  have he''_reduce : ∀ v, q (e'' v) = e (q v) := fun v => by
    have h1 : q (e' (e' v)) = e (q v) := by
      rw [he'_reduce, he'_reduce, ← Module.End.mul_apply, he_idem]
    have h2 : q (e' (e' (e' v))) = e (q v) := by
      rw [he'_reduce, he'_reduce, he'_reduce, ← Module.End.mul_apply,
        ← Module.End.mul_apply, he_idem, he_idem]
    simp only [e'', LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      map_sub, map_nsmul, h1, h2]
    abel
  have he''_idem : e'' * e'' = e'' := by
    have hφe'' : aeval (R := R) e' (3 * X^2 - 2 * X^3 : R[X]) = e'' := by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, map_ofNat, map_ofNat,
        show (3 : Module.End R (Fin n → R)) = ((3:ℕ) : Module.End R (Fin n → R)) from by norm_cast,
        show (2 : Module.End R (Fin n → R)) = ((2:ℕ) : Module.End R (Fin n → R)) from by norm_cast,
        ← nsmul_eq_mul, ← nsmul_eq_mul, sq, pow_succ, sq]
    have hφη : aeval (R := R) e' (X^2 - X : R[X]) = η := by
      rw [map_sub, map_pow, aeval_X, sq]
    have hpoly : ((3*X^2 - 2*X^3 : R[X])^2 - (3*X^2 - 2*X^3))
        = (X^2 - X)^2 * (4*X^2 - 4*X - 3) := by ring
    have key := congrArg (aeval (R := R) e') hpoly
    rw [map_sub, map_pow, map_mul, map_pow, hφe'', hφη,
      show e''^2 = e''*e'' from sq e'',
      show η^2 = η*η from sq η, hηη, zero_mul, sub_eq_zero] at key
    exact key
  have he''_fix : ∀ v ∈ LinearMap.range e'', e'' v = v := fun v ⟨y, hy⟩ => by
    rw [← hy, ← Module.End.mul_apply, he''_idem]
  refine ⟨LinearMap.range e'', inferInstance, inferInstance, ?_, ?_, ?_⟩
  · refine Module.Projective.of_split (LinearMap.range e'').subtype e''.rangeRestrict ?_
    exact LinearMap.ext fun p' => Subtype.ext (he''_fix p'.val p'.property)
  · exact Module.Finite.range e''
  · set P' : Submodule R (Fin n → R) := LinearMap.range e''
    let α : P' →ₗ[R] P := (f.restrictScalars R) ∘ₗ q ∘ₗ P'.subtype
    have hα_app : ∀ p' : P', α p' = f (q p'.val) := fun _ => rfl
    have hα_surj : Function.Surjective α := fun p => by
      obtain ⟨v, hv⟩ := hq_eq_of_surjective_of_finite_ker (s p)
      exact ⟨⟨e'' v, LinearMap.mem_range_self _ _⟩, by
        rw [hα_app, he''_reduce, hv, hesp, hfs]⟩
    have hα_ker : LinearMap.ker α = I • (⊤ : Submodule R P') := by
      ext p'
      simp only [LinearMap.mem_ker, hα_app]
      constructor
      · intro hp'
        have hqr : q p'.val ∈ LinearMap.range e := by
          obtain ⟨y, hy⟩ := p'.property; exact ⟨q y, by rw [← hy, he''_reduce]⟩
        obtain ⟨w, hw⟩ := hqr
        have hfw : f w = 0 := by
          have : f (s (f w)) = 0 := by change f (e w) = 0; rw [hw]; exact hp'
          rwa [hfs] at this
        have hq0 : q p'.val = 0 := by rw [← hw]; show s (f w) = 0; rw [hfw, map_zero]
        have hcoord : ∀ i, p'.val i ∈ I := (hq_ker _).mp hq0
        rw [Submodule.mem_smul_top_iff]
        show (p' : Fin n → R) ∈ I • P'
        rw [← he''_fix p'.val p'.property, hbasis p'.val, map_sum]
        simp only [map_smul]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem_smul (hcoord i) (LinearMap.mem_range_self _ _)
      · intro hp'
        refine Submodule.smul_induction_on hp' (fun a ha w _ => ?_)
          (fun x y hx hy => by
            show f (q ((x : Fin n → R) + (y : Fin n → R))) = 0
            rw [map_add, map_add, hx, hy, add_zero])
        show f (q (a • (↑w : Fin n → R))) = 0
        have hq0 : q (a • (↑w : Fin n → R)) = 0 := funext fun i => by
          simp only [hq_apply, Pi.smul_apply, smul_eq_mul, map_mul, Pi.zero_apply]
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
        rw [hq0, map_zero]
    let ψ₁ : (R ⧸ I) ⊗[R] P' ≃ₗ[R] P' ⧸ (I • (⊤:Submodule R P')) := quotTensorEquivQuotSMul P' I
    let ψ₂ : (P' ⧸ (I • (⊤:Submodule R P'))) ≃ₗ[R] P :=
      (Submodule.quotEquivOfEq _ _ hα_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective α hα_surj)
    let ψ : (R ⧸ I) ⊗[R] P' ≃ₗ[R] P := ψ₁.trans ψ₂
    refine ⟨⟨⟨⟨ψ, ψ.map_add⟩, ?_⟩, ψ.symm, ψ.left_inv, ψ.right_inv⟩⟩
    intro c z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    simp only [RingHom.id_apply]
    rw [← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul, ψ.map_smul,
      ← IsScalarTower.algebraMap_smul (R⧸I) r (ψ z)]
end S_Module_Projective_exists_baseChange_quotient_iso_of_squareZero
end FermatProofs
end
section

universe u

set_option autoImplicit false

open TensorProduct

theorem Module.Projective.exists_baseChange_quotient_iso_of_squareZero
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (P : Type u) [AddCommGroup P] [Module (R ⧸ I) P]
    [Module.Projective (R ⧸ I) P] [Module.Finite (R ⧸ I) P] :
    ∃ (P' : Type u) (_ : AddCommGroup P') (_ : Module R P'),
      Module.Projective R P' ∧ Module.Finite R P' ∧
      Nonempty (((R ⧸ I) ⊗[R] P') ≃ₗ[R ⧸ I] P) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Projective_exists_baseChange_quotient_iso_of_squareZero.solution
end
section
namespace FermatProofs.ProjectiveSquareZeroLiftEquiv

universe u

set_option autoImplicit false

open TensorProduct

namespace Module p2m_export "Module" "Injective mk restrictScalars Finite.fg_top jacobson Projective projective_lifting_property" namespace Projective p2m_export "Module.Projective" "mk" end Module.Projective
p2m_open_scoped "Module Module.Projective" in

private lemma Module.Projective.le_jacobson_bot_of_sq_eq_bot_aux
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥) :
    I ≤ (⊥ : Ideal R).jacobson := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  have hxx : x * x = 0 := by
    have hmem : x * x ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hx hx
    rw [hI] at hmem
    simpa using hmem
  have hxy : IsNilpotent (x * y) := ⟨2, by
    calc (x * y) ^ 2 = (x * x) * (y * y) := by ring
      _ = 0 := by rw [hxx, zero_mul]⟩
  exact hxy.isUnit_add_one

p2m_open_scoped "Module Module.Projective" in

private lemma Module.Projective.surjective_of_one_tmul_aux
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ≤ (⊥ : Ideal R).jacobson)
    {N M : Type u} [AddCommGroup N] [AddCommGroup M] [Module R N] [Module R M]
    [Module.Finite R M] (f : N →ₗ[R] M)
    (hf : ∀ m : M, ∃ n : N, (1 : R ⧸ I) ⊗ₜ[R] f n = (1 : R ⧸ I) ⊗ₜ[R] m) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hI ?_
  intro m _
  obtain ⟨n, hn⟩ := hf m
  have key : ∀ x : M, quotTensorEquivQuotSMul M I ((1 : R ⧸ I) ⊗ₜ[R] x) =
      Submodule.Quotient.mk x := by
    intro x
    rw [← map_one (Ideal.Quotient.mk I), quotTensorEquivQuotSMul_mk_tmul, one_smul]
  have hq : (Submodule.Quotient.mk (f n) : M ⧸ (I • ⊤ : Submodule R M)) =
      Submodule.Quotient.mk m := by
    rw [← key, ← key, hn]
  have hmem : f n - m ∈ I • (⊤ : Submodule R M) := (Submodule.Quotient.eq _).mp hq
  have hsplit : m = f n - (f n - m) := by abel
  rw [hsplit]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self f n))
    (Submodule.mem_sup_right hmem)

theorem solution
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (P₁ P₂ : Type u) [AddCommGroup P₁] [AddCommGroup P₂] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Finite R P₁]
    [Module.Projective R P₂] [Module.Finite R P₂]
    (e : ((R ⧸ I) ⊗[R] P₁) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] P₂)) :
    ∃ σ' : P₁ ≃ₗ[R] P₂, ∀ p : P₁, (1 : R ⧸ I) ⊗ₜ[R] σ' p = e ((1 : R ⧸ I) ⊗ₜ[R] p) := by

  have hmk₁ : Function.Surjective (TensorProduct.mk R (R ⧸ I) P₁ 1) :=
    TensorProduct.mk_surjective R P₁ (R ⧸ I) Ideal.Quotient.mk_surjective
  have hmk₂ : Function.Surjective (TensorProduct.mk R (R ⧸ I) P₂ 1) :=
    TensorProduct.mk_surjective R P₂ (R ⧸ I) Ideal.Quotient.mk_surjective

  obtain ⟨f, hf⟩ := Module.projective_lifting_property (TensorProduct.mk R (R ⧸ I) P₂ 1)
    ((e.restrictScalars R).toLinearMap ∘ₗ TensorProduct.mk R (R ⧸ I) P₁ 1) hmk₂
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (TensorProduct.mk R (R ⧸ I) P₁ 1)
    ((e.symm.restrictScalars R).toLinearMap ∘ₗ TensorProduct.mk R (R ⧸ I) P₂ 1) hmk₁
  have hf' : ∀ p : P₁, (1 : R ⧸ I) ⊗ₜ[R] f p = e ((1 : R ⧸ I) ⊗ₜ[R] p) := fun p =>
    LinearMap.congr_fun hf p
  have hg' : ∀ q : P₂, (1 : R ⧸ I) ⊗ₜ[R] g q = e.symm ((1 : R ⧸ I) ⊗ₜ[R] q) := fun q =>
    LinearMap.congr_fun hg q

  have hgf : ∀ p : P₁, (1 : R ⧸ I) ⊗ₜ[R] (g ∘ₗ f) p = (1 : R ⧸ I) ⊗ₜ[R] p := fun p => by
    rw [LinearMap.comp_apply, hg', hf', LinearEquiv.symm_apply_apply]
  have hfg : ∀ q : P₂, (1 : R ⧸ I) ⊗ₜ[R] (f ∘ₗ g) q = (1 : R ⧸ I) ⊗ₜ[R] q := fun q => by
    rw [LinearMap.comp_apply, hf', hg', LinearEquiv.apply_symm_apply]

  have hJ := Module.Projective.le_jacobson_bot_of_sq_eq_bot_aux I hI
  have sgf : Function.Surjective (g ∘ₗ f) :=
    Module.Projective.surjective_of_one_tmul_aux I hJ (g ∘ₗ f) fun p => ⟨p, hgf p⟩
  have sfg : Function.Surjective (f ∘ₗ g) :=
    Module.Projective.surjective_of_one_tmul_aux I hJ (f ∘ₗ g) fun q => ⟨q, hfg q⟩

  have igf : Function.Injective (g ∘ₗ f) :=
    OrzechProperty.injective_of_surjective_endomorphism _ sgf
  rw [LinearMap.coe_comp] at igf sfg
  have hbij : Function.Bijective f := ⟨igf.of_comp, sfg.of_comp⟩
  exact ⟨LinearEquiv.ofBijective f hbij, fun p => hf' p⟩
end ProjectiveSquareZeroLiftEquiv
end FermatProofs
end
section

universe u

set_option autoImplicit false

open TensorProduct

theorem Module.Projective.exists_linearEquiv_lift_of_sq_eq_bot
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (P₁ P₂ : Type u) [AddCommGroup P₁] [AddCommGroup P₂] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Finite R P₁]
    [Module.Projective R P₂] [Module.Finite R P₂]
    (e : ((R ⧸ I) ⊗[R] P₁) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] P₂)) :
    ∃ σ' : P₁ ≃ₗ[R] P₂, ∀ p : P₁, (1 : R ⧸ I) ⊗ₜ[R] σ' p = e ((1 : R ⧸ I) ⊗ₜ[R] p) := by p2m_exact_reverting @_root_.FermatProofs.ProjectiveSquareZeroLiftEquiv.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_ideal_pullback_cover_ringEquiv_quotient_appLE_of_squareZero
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

set_option autoImplicit false
set_option maxHeartbeats 16000000

noncomputable section

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_ideal_pullback_cover_ringEquiv_quotient_appLE_of_squareZero.AlgebraicGeometry TensorProduct"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.map_appLE Scheme.Hom Spec Scheme Scheme.Hom.appLE_map RelPicard.baseChangeSnd Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap RelPicard.LocallyOfFinitePresentation₂.stageHom Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Hom.map_appLE Hom mk Hom.appLE_map TwoAffineOpenCover TwoAffineOpenCover.specMap TwoAffineOpenCover.baseChangeSnd_preimage_U0 TwoAffineOpenCover.baseChangeSnd_preimage_U1 TwoAffineOpenCover.baseChangeSnd_preimage_inf"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "specMap cover cover_ρ0_apply cover_ρ1_apply pullback U1 U0 mk exists_stage_baseChangeIsos_structureSheaf baseChangeSnd_preimage_U0 baseChangeSnd_preimage_U1 baseChangeSnd_preimage_inf"
namespace ChartQuotAppLE
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {B : Type u} [CommRing B] (I : Ideal B) (A : Type u) [CommRing A] [Algebra B A]

noncomputable def quotMapEquiv : (A ⧸ (I.map (algebraMap B A))) ≃+* ((B ⧸ I) ⊗[B] A) :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).toRingEquiv.trans
    (Algebra.TensorProduct.comm B A (B ⧸ I)).toRingEquiv

theorem quotMapEquiv_mk (a : A) :
    quotMapEquiv I A (Ideal.Quotient.mk _ a) = (1 : B ⧸ I) ⊗ₜ[B] a := by
  change (Algebra.TensorProduct.comm B A (B ⧸ I))
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I) (Ideal.Quotient.mk _ a)) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, Algebra.TensorProduct.comm_tmul]

end AlgebraicGeometry.Scheme.TwoAffineOpenCover.ChartQuotAppLE

open AlgebraicGeometry.Scheme.TwoAffineOpenCover.ChartQuotAppLE in
open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover _root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_ideal_pullback_cover_ringEquiv_quotient_appLE_of_squareZero.AlgebraicGeometry.Scheme.TwoAffineOpenCover in
theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (hI : I ^ 2 = ⊥) :
    let 𝒱B := 𝒱.pullback c B
    let cB := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
    let 𝒱BI := 𝒱.pullback c (B ⧸ I)
    let cBI := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))
    let σst := RelPicard.baseChangeSnd c (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))
    ∃ (J0 : Ideal (𝒱B.cover cB).A0) (J1 : Ideal (𝒱B.cover cB).A1)
      (J01 : Ideal (𝒱B.cover cB).A01),
      J0 ^ 2 = ⊥ ∧ J1 ^ 2 = ⊥ ∧ J01 ^ 2 = ⊥ ∧
      ∃ (φ0 : (𝒱B.cover cB).A0 ⧸ J0 ≃+* (𝒱BI.cover cBI).A0)
        (φ1 : (𝒱B.cover cB).A1 ⧸ J1 ≃+* (𝒱BI.cover cBI).A1)
        (φ01 : (𝒱B.cover cB).A01 ⧸ J01 ≃+* (𝒱BI.cover cBI).A01),
        (∀ a, φ01 ((Ideal.Quotient.mk J01) ((𝒱B.cover cB).ρ0 a)) =
          (𝒱BI.cover cBI).ρ0 (φ0 ((Ideal.Quotient.mk J0) a))) ∧
        (∀ a, φ01 ((Ideal.Quotient.mk J01) ((𝒱B.cover cB).ρ1 a)) =
          (𝒱BI.cover cBI).ρ1 (φ1 ((Ideal.Quotient.mk J1) a))) ∧
        (∀ a, φ0 ((Ideal.Quotient.mk J0) a) =
          (σst.appLE 𝒱B.U0 𝒱BI.U0
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a) ∧
        (∀ a, φ1 ((Ideal.Quotient.mk J1) a) =
          (σst.appLE 𝒱B.U1 𝒱BI.U1
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a) ∧
        (∀ a, φ01 ((Ideal.Quotient.mk J01) a) =
          (σst.appLE (𝒱B.U0 ⊓ 𝒱B.U1) (𝒱BI.U0 ⊓ 𝒱BI.U1)
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a) := by
  intro 𝒱B cB 𝒱BI cBI σst
  obtain ⟨eR0, eR1, eR01, heR0, heR1, heR01⟩ :=
    exists_stage_baseChangeIsos_structureSheaf 𝒱 c B (B ⧸ I)

  have hmk0 : ∀ a : (𝒱B.cover cB).A0,
      ((quotMapEquiv I (𝒱B.cover cB).A0).trans eR0.toRingEquiv)
        (Ideal.Quotient.mk _ a)
      = (σst.appLE 𝒱B.U0 𝒱BI.U0
          (baseChangeSnd_preimage_U0 𝒱 c (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a :=
    fun a => by rw [RingEquiv.trans_apply, quotMapEquiv_mk]; exact heR0 a
  have hmk1 : ∀ a : (𝒱B.cover cB).A1,
      ((quotMapEquiv I (𝒱B.cover cB).A1).trans eR1.toRingEquiv)
        (Ideal.Quotient.mk _ a)
      = (σst.appLE 𝒱B.U1 𝒱BI.U1
          (baseChangeSnd_preimage_U1 𝒱 c (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a :=
    fun a => by rw [RingEquiv.trans_apply, quotMapEquiv_mk]; exact heR1 a
  have hmk01 : ∀ a : (𝒱B.cover cB).A01,
      ((quotMapEquiv I (𝒱B.cover cB).A01).trans eR01.toRingEquiv)
        (Ideal.Quotient.mk _ a)
      = (σst.appLE (𝒱B.U0 ⊓ 𝒱B.U1) (𝒱BI.U0 ⊓ 𝒱BI.U1)
          (baseChangeSnd_preimage_inf 𝒱 c (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a :=
    fun a => by rw [RingEquiv.trans_apply, quotMapEquiv_mk]; exact heR01 a
  refine ⟨I.map (algebraMap B (𝒱B.cover cB).A0),
          I.map (algebraMap B (𝒱B.cover cB).A1),
          I.map (algebraMap B (𝒱B.cover cB).A01),
          by rw [← Ideal.map_pow, hI, Ideal.map_bot],
          by rw [← Ideal.map_pow, hI, Ideal.map_bot],
          by rw [← Ideal.map_pow, hI, Ideal.map_bot],
          (quotMapEquiv I (𝒱B.cover cB).A0).trans eR0.toRingEquiv,
          (quotMapEquiv I (𝒱B.cover cB).A1).trans eR1.toRingEquiv,
          (quotMapEquiv I (𝒱B.cover cB).A01).trans eR01.toRingEquiv,
          fun a => ?_, fun a => ?_, hmk0, hmk1, hmk01⟩
  ·
    rw [hmk01, hmk0, cover_ρ0_apply, cover_ρ0_apply,
      ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  ·
    rw [hmk01, hmk1, cover_ρ1_apply, cover_ρ1_apply,
      ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
end
end S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_ideal_pullback_cover_ringEquiv_quotient_appLE_of_squareZero
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_ideal_pullback_cover_ringEquiv_quotient_appLE_of_squareZero
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (hI : I ^ 2 = ⊥) :
    let 𝒱B := 𝒱.pullback c B
    let cB := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
    let 𝒱BI := 𝒱.pullback c (B ⧸ I)
    let cBI := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))
    let σst := RelPicard.baseChangeSnd c (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))
    ∃ (J0 : Ideal (𝒱B.cover cB).A0) (J1 : Ideal (𝒱B.cover cB).A1)
      (J01 : Ideal (𝒱B.cover cB).A01),
      J0 ^ 2 = ⊥ ∧ J1 ^ 2 = ⊥ ∧ J01 ^ 2 = ⊥ ∧
      ∃ (φ0 : (𝒱B.cover cB).A0 ⧸ J0 ≃+* (𝒱BI.cover cBI).A0)
        (φ1 : (𝒱B.cover cB).A1 ⧸ J1 ≃+* (𝒱BI.cover cBI).A1)
        (φ01 : (𝒱B.cover cB).A01 ⧸ J01 ≃+* (𝒱BI.cover cBI).A01),
        (∀ a, φ01 ((Ideal.Quotient.mk J01) ((𝒱B.cover cB).ρ0 a)) =
          (𝒱BI.cover cBI).ρ0 (φ0 ((Ideal.Quotient.mk J0) a))) ∧
        (∀ a, φ01 ((Ideal.Quotient.mk J01) ((𝒱B.cover cB).ρ1 a)) =
          (𝒱BI.cover cBI).ρ1 (φ1 ((Ideal.Quotient.mk J1) a))) ∧
        (∀ a, φ0 ((Ideal.Quotient.mk J0) a) =
          (σst.appLE 𝒱B.U0 𝒱BI.U0
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a) ∧
        (∀ a, φ1 ((Ideal.Quotient.mk J1) a) =
          (σst.appLE 𝒱B.U1 𝒱BI.U1
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a) ∧
        (∀ a, φ01 ((Ideal.Quotient.mk J01) a) =
          (σst.appLE (𝒱B.U0 ⊓ 𝒱B.U1) (𝒱BI.U0 ⊓ 𝒱BI.U1)
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_ideal_pullback_cover_ringEquiv_quotient_appLE_of_squareZero.solution
end
section
namespace FermatProofs.OverlapQuotientBaseChangeEquiv

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 16000000

noncomputable section

section N4Transport

variable {R R' : Type u} [CommRing R] [CommRing R']

scoped instance ringHomInvPair_ringEquiv_symm (φ : R ≃+* R') : RingHomInvPair (φ : R →+* R') (φ.symm : R' →+* R) :=
  ⟨RingHom.ext φ.symm_apply_apply, RingHom.ext φ.apply_symm_apply⟩
scoped instance ringHomInvPair_symm_ringEquiv (φ : R ≃+* R') : RingHomInvPair (φ.symm : R' →+* R) (φ : R →+* R') :=
  ⟨RingHom.ext φ.apply_symm_apply, RingHom.ext φ.symm_apply_apply⟩

variable {S S' : Type u} [CommRing S] [CommRing S']

theorem transportAndApply_exists (φR : R ≃+* R') (φS : S ≃+* S')
    (ψ : R →+* S) (ρ : R' →+* S')
    (hcompat : ∀ r, φS (ψ r) = ρ (φR r))
    (M N : Type u) [AddCommGroup M] [Module R' M] [AddCommGroup N] [Module S' N]
    (e : letI : Algebra R' S' := ρ.toAlgebra; S' ⊗[R'] M ≃ₗ[S'] N) :
    letI : Algebra R S := ψ.toAlgebra
    letI : Algebra R' S' := ρ.toAlgebra
    letI : Module R M := Module.compHom M φR.toRingHom
    letI : Module S N := Module.compHom N φS.toRingHom
    ∃ ta : (S ⊗[R] M) ≃ₗ[S] N, ∀ m : M, ta ((1:S) ⊗ₜ[R] m) = e ((1:S') ⊗ₜ[R'] m) := by
  letI : Algebra R S := ψ.toAlgebra
  letI : Algebra R' S' := ρ.toAlgebra
  letI : Module R M := Module.compHom M φR.toRingHom
  letI : Module S N := Module.compHom N φS.toRingHom
  let e1 : S ≃ₛₗ[(φR : R →+* R')] S' :=
    { toFun := φS, map_add' := φS.map_add,
      map_smul' := fun r s => by
        show φS (ψ r * s) = ρ (φR r) * φS s
        rw [map_mul, hcompat],
      invFun := φS.symm, left_inv := φS.symm_apply_apply,
      right_inv := φS.apply_symm_apply }
  let e2 : M ≃ₛₗ[(φR : R →+* R')] M :=
    { toFun := id, map_add' := fun _ _ => rfl,
      map_smul' := fun r m => rfl,
      invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let tc := TensorProduct.congr e1 e2
  have htc_tmul : ∀ (t : S) (m : M), tc (t ⊗ₜ[R] m) = (φS t) ⊗ₜ[R'] m := fun t m => rfl
  have hta_one_tmul : ∀ m : M, e (tc ((1:S) ⊗ₜ[R] m)) = e ((1:S') ⊗ₜ[R'] m) := fun m => by
    rw [htc_tmul, map_one]
  refine ⟨⟨⟨⟨fun x => e (tc x), fun x y => by simp only [map_add]⟩, fun s x => ?_⟩,
    fun n => tc.symm (e.symm n), fun x => by simp, fun n => by simp⟩, hta_one_tmul⟩
  show e (tc (s • x)) = s • e (tc x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul t m =>
    show e (tc ((s * t) ⊗ₜ[R] m)) = φS s • e (tc (t ⊗ₜ[R] m))
    rw [htc_tmul, htc_tmul, ← e.map_smul, TensorProduct.smul_tmul', smul_eq_mul, ← map_mul]

noncomputable def transportAndApply (φR : R ≃+* R') (φS : S ≃+* S')
    (ψ : R →+* S) (ρ : R' →+* S')
    (hcompat : ∀ r, φS (ψ r) = ρ (φR r))
    (M N : Type u) [AddCommGroup M] [Module R' M] [AddCommGroup N] [Module S' N]
    (e : letI : Algebra R' S' := ρ.toAlgebra; S' ⊗[R'] M ≃ₗ[S'] N) :
    letI : Algebra R S := ψ.toAlgebra
    letI : Module R M := Module.compHom M φR.toRingHom
    letI : Module S N := Module.compHom N φS.toRingHom
    (S ⊗[R] M) ≃ₗ[S] N :=
  letI : Algebra R S := ψ.toAlgebra
  letI : Algebra R' S' := ρ.toAlgebra
  letI : Module R M := Module.compHom M φR.toRingHom
  letI : Module S N := Module.compHom N φS.toRingHom
  (transportAndApply_exists φR φS ψ ρ hcompat M N e).choose

theorem transportAndApply_one_tmul (φR : R ≃+* R') (φS : S ≃+* S')
    (ψ : R →+* S) (ρ : R' →+* S')
    (hcompat : ∀ r, φS (ψ r) = ρ (φR r))
    (M N : Type u) [AddCommGroup M] [Module R' M] [AddCommGroup N] [Module S' N]
    (e : letI : Algebra R' S' := ρ.toAlgebra; S' ⊗[R'] M ≃ₗ[S'] N) (m : M) :
    letI : Algebra R S := ψ.toAlgebra
    letI : Algebra R' S' := ρ.toAlgebra
    letI : Module R M := Module.compHom M φR.toRingHom
    letI : Module S N := Module.compHom N φS.toRingHom
    transportAndApply φR φS ψ ρ hcompat M N e ((1:S) ⊗ₜ[R] m) = e ((1:S') ⊗ₜ[R'] m) :=
  letI : Algebra R S := ψ.toAlgebra
  letI : Algebra R' S' := ρ.toAlgebra
  letI : Module R M := Module.compHom M φR.toRingHom
  letI : Module S N := Module.compHom N φS.toRingHom
  (transportAndApply_exists φR φS ψ ρ hcompat M N e).choose_spec m

end N4Transport

theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (𝒱 : C.TwoAffineOpenCover)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B)
    (M : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))).Modules)
    (hM : Scheme.Modules.IsInvertible M)
    (J0 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A0)
    (J1 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A1)
    (J01 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A01) :
    let 𝒱B := 𝒱.pullback c B
    let cB := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
    let 𝒱BI := 𝒱.pullback c (B ⧸ I)
    let cBI := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))
    let A0B := (𝒱B.cover cB).A0
    let A1B := (𝒱B.cover cB).A1
    let A01B := (𝒱B.cover cB).A01
    let P0 := (𝒱BI.sectionsOf cBI M).M0
    let P1 := (𝒱BI.sectionsOf cBI M).M1
    ∀ (φ0 : A0B ⧸ J0 ≃+* (𝒱BI.cover cBI).A0)
      (φ1 : A1B ⧸ J1 ≃+* (𝒱BI.cover cBI).A1)
      (φ01 : A01B ⧸ J01 ≃+* (𝒱BI.cover cBI).A01)
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ0 a)) =
                (𝒱BI.cover cBI).ρ0 (φ0 (Ideal.Quotient.mk J0 a)))
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ1 a)) =
                (𝒱BI.cover cBI).ρ1 (φ1 (Ideal.Quotient.mk J1 a)))
      (P0' : Type u) [AddCommGroup P0'] [Module A0B P0'] [Module.Projective A0B P0']
      (P1' : Type u) [AddCommGroup P1'] [Module A1B P1'] [Module.Projective A1B P1'],
      letI : Module (A0B ⧸ J0) P0 := Module.compHom P0 φ0.toRingHom
      letI : Module (A1B ⧸ J1) P1 := Module.compHom P1 φ1.toRingHom
      ∀ (iso0 : (A0B ⧸ J0) ⊗[A0B] P0' ≃ₗ[A0B ⧸ J0] P0)
        (iso1 : (A1B ⧸ J1) ⊗[A1B] P1' ≃ₗ[A1B ⧸ J1] P1),
      letI : Algebra A0B A01B := (𝒱B.cover cB).ρ0.toRingHom.toAlgebra
      letI : Algebra A1B A01B := (𝒱B.cover cB).ρ1.toRingHom.toAlgebra
      letI : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI M).M01 := Module.compHom _ φ01.toRingHom
      ∃ (iso01₀ : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A0B] P0') ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01)
        (iso01₁ : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A1B] P1') ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01),
        (∀ p : P0', iso01₀ ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A0B] p)) =
              (𝒱BI.sectionsOf cBI M).r0 (iso0 ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p))) ∧
        (∀ p : P1', iso01₁ ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A1B] p)) =
              (𝒱BI.sectionsOf cBI M).r1 (iso1 ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p))) := by
  intro 𝒱B cB 𝒱BI cBI A0B A1B A01B P0 P1 φ0 φ1 φ01 hφρ0 hφρ1
    P0' _ _ _ P1' _ _ _ iso0 iso1

  letI instM0 : Module (A0B ⧸ J0) P0 := Module.compHom P0 φ0.toRingHom
  letI instM1 : Module (A1B ⧸ J1) P1 := Module.compHom P1 φ1.toRingHom
  letI instAlg0 : Algebra A0B A01B := (𝒱B.cover cB).ρ0.toRingHom.toAlgebra
  letI instIsAlgebraicLatticeAt : Algebra A1B A01B := (𝒱B.cover cB).ρ1.toRingHom.toAlgebra

  set Obj2 := (𝒱BI.cover cBI).A0
  set Obj3 := (𝒱BI.cover cBI).A1
  set Obj1 := (𝒱BI.cover cBI).A01
  letI algρ0BI : Algebra Obj2 Obj1 := (𝒱BI.cover cBI).ρ0.toRingHom.toAlgebra
  letI algρ1BI : Algebra Obj3 Obj1 := (𝒱BI.cover cBI).ρ1.toRingHom.toAlgebra

  obtain ⟨rbc0, rbc1, hrbc0, hrbc1⟩ :=
    𝒱BI.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible cBI M hM

  have hker0 : ∀ a ∈ J0, (Ideal.Quotient.mk J01) ((𝒱B.cover cB).ρ0 a) = 0 := by
    intro a ha
    have h := hφρ0 a
    have : φ0 (Ideal.Quotient.mk J0 a) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact map_zero φ0
    rw [this, map_zero] at h
    exact φ01.injective (h.trans (map_zero φ01).symm)
  let ψ0 : A0B ⧸ J0 →+* A01B ⧸ J01 :=
    Ideal.Quotient.lift J0 ((Ideal.Quotient.mk J01).comp (𝒱B.cover cB).ρ0.toRingHom) (by
      intro a ha; simp only [RingHom.comp_apply]; exact hker0 a ha)

  have hψ0 : ∀ x, φ01 (ψ0 x) = (𝒱BI.cover cBI).ρ0 (φ0 x) := by
    intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hφρ0 a

  letI algψ0 : Algebra (A0B ⧸ J0) (A01B ⧸ J01) := ψ0.toAlgebra
  haveI istA0B_qt0_qt01 : IsScalarTower A0B (A0B ⧸ J0) (A01B ⧸ J01) :=
    IsScalarTower.of_algebraMap_eq (fun a => (Ideal.Quotient.lift_mk J0 _ _).symm)

  let e1₀ : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A0B] P0') ≃ₗ[A01B ⧸ J01] (A01B ⧸ J01) ⊗[A0B] P0' :=
    AlgebraTensorModule.cancelBaseChange A0B A01B (A01B ⧸ J01) (A01B ⧸ J01) P0'

  let e2₀ : (A01B ⧸ J01) ⊗[A0B] P0' ≃ₗ[A01B ⧸ J01]
      (A01B ⧸ J01) ⊗[A0B ⧸ J0] ((A0B ⧸ J0) ⊗[A0B] P0') :=
    (AlgebraTensorModule.cancelBaseChange A0B (A0B ⧸ J0) (A01B ⧸ J01) (A01B ⧸ J01) P0').symm

  let e3₀ : (A01B ⧸ J01) ⊗[A0B ⧸ J0] ((A0B ⧸ J0) ⊗[A0B] P0') ≃ₗ[A01B ⧸ J01]
      (A01B ⧸ J01) ⊗[A0B ⧸ J0] P0 :=
    LinearEquiv.baseChange (A0B ⧸ J0) (A01B ⧸ J01) _ _ iso0

  letI : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI M).M01 :=
    Module.compHom (𝒱BI.sectionsOf cBI M).M01 φ01.toRingHom
  let e4₀ : (A01B ⧸ J01) ⊗[A0B ⧸ J0] P0 ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01 :=
    transportAndApply φ0 φ01 ψ0 (𝒱BI.cover cBI).ρ0.toRingHom hψ0 P0 _ rbc0

  have hker1 : ∀ a ∈ J1, (Ideal.Quotient.mk J01) ((𝒱B.cover cB).ρ1 a) = 0 := by
    intro a ha
    have h := hφρ1 a
    have : φ1 (Ideal.Quotient.mk J1 a) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact map_zero φ1
    rw [this, map_zero] at h
    exact φ01.injective (h.trans (map_zero φ01).symm)
  let ψ1 : A1B ⧸ J1 →+* A01B ⧸ J01 :=
    Ideal.Quotient.lift J1 ((Ideal.Quotient.mk J01).comp (𝒱B.cover cB).ρ1.toRingHom) (by
      intro a ha; simp only [RingHom.comp_apply]; exact hker1 a ha)
  have hψ1 : ∀ x, φ01 (ψ1 x) = (𝒱BI.cover cBI).ρ1 (φ1 x) := by
    intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; exact hφρ1 a
  letI algψ1 : Algebra (A1B ⧸ J1) (A01B ⧸ J01) := ψ1.toAlgebra
  haveI : IsScalarTower A1B (A1B ⧸ J1) (A01B ⧸ J01) :=
    IsScalarTower.of_algebraMap_eq (fun a => (Ideal.Quotient.lift_mk J1 _ _).symm)
  let e1₁ : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A1B] P1') ≃ₗ[A01B ⧸ J01] (A01B ⧸ J01) ⊗[A1B] P1' :=
    AlgebraTensorModule.cancelBaseChange A1B A01B (A01B ⧸ J01) (A01B ⧸ J01) P1'
  let e2₁ : (A01B ⧸ J01) ⊗[A1B] P1' ≃ₗ[A01B ⧸ J01]
      (A01B ⧸ J01) ⊗[A1B ⧸ J1] ((A1B ⧸ J1) ⊗[A1B] P1') :=
    (AlgebraTensorModule.cancelBaseChange A1B (A1B ⧸ J1) (A01B ⧸ J01) (A01B ⧸ J01) P1').symm
  let e3₁ : (A01B ⧸ J01) ⊗[A1B ⧸ J1] ((A1B ⧸ J1) ⊗[A1B] P1') ≃ₗ[A01B ⧸ J01]
      (A01B ⧸ J01) ⊗[A1B ⧸ J1] P1 :=
    LinearEquiv.baseChange (A1B ⧸ J1) (A01B ⧸ J01) _ _ iso1
  let e4₁ : (A01B ⧸ J01) ⊗[A1B ⧸ J1] P1 ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01 :=
    transportAndApply φ1 φ01 ψ1 (𝒱BI.cover cBI).ρ1.toRingHom hψ1 P1 _ rbc1

  refine ⟨e1₀.trans (e2₀.trans (e3₀.trans e4₀)),
          e1₁.trans (e2₁.trans (e3₁.trans e4₁)), ?_, ?_⟩
  · intro p
    simp only [LinearEquiv.trans_apply]

    have he1 : e1₀ ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A0B] p)) =
               (1 : A01B ⧸ J01) ⊗ₜ[A0B] p := by
      simp only [e1₀, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    have he2 : e2₀ ((1 : A01B ⧸ J01) ⊗ₜ[A0B] p) =
               (1 : A01B ⧸ J01) ⊗ₜ[A0B ⧸ J0] ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p) := by
      simp only [e2₀]
      rw [LinearEquiv.symm_apply_eq,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    have he3 : e3₀ ((1 : A01B ⧸ J01) ⊗ₜ[A0B ⧸ J0] ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p)) =
               (1 : A01B ⧸ J01) ⊗ₜ[A0B ⧸ J0] iso0 ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p) := by
      simp only [e3₀, LinearEquiv.baseChange_tmul]
    have he4 : e4₀ ((1 : A01B ⧸ J01) ⊗ₜ[A0B ⧸ J0] iso0 ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p)) =
               (𝒱BI.sectionsOf cBI M).r0 (iso0 ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p)) := by
      rw [show e4₀ = transportAndApply φ0 φ01 ψ0 (𝒱BI.cover cBI).ρ0.toRingHom hψ0 P0 _ rbc0 from rfl,
          transportAndApply_one_tmul]
      exact hrbc0 _
    rw [he1, he2, he3, he4]
  · intro p
    simp only [LinearEquiv.trans_apply]

    have he1 : e1₁ ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A1B] p)) =
               (1 : A01B ⧸ J01) ⊗ₜ[A1B] p := by
      simp only [e1₁, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    have he2 : e2₁ ((1 : A01B ⧸ J01) ⊗ₜ[A1B] p) =
               (1 : A01B ⧸ J01) ⊗ₜ[A1B ⧸ J1] ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p) := by
      simp only [e2₁]
      rw [LinearEquiv.symm_apply_eq,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    have he3 : e3₁ ((1 : A01B ⧸ J01) ⊗ₜ[A1B ⧸ J1] ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p)) =
               (1 : A01B ⧸ J01) ⊗ₜ[A1B ⧸ J1] iso1 ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p) := by
      simp only [e3₁, LinearEquiv.baseChange_tmul]
    have he4 : e4₁ ((1 : A01B ⧸ J01) ⊗ₜ[A1B ⧸ J1] iso1 ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p)) =
               (𝒱BI.sectionsOf cBI M).r1 (iso1 ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p)) := by
      rw [show e4₁ = transportAndApply φ1 φ01 ψ1 (𝒱BI.cover cBI).ρ1.toRingHom hψ1 P1 _ rbc1 from rfl,
          transportAndApply_one_tmul]
      exact hrbc1 _
    rw [he1, he2, he3, he4]
end
end OverlapQuotientBaseChangeEquiv
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra TensorProduct

set_option autoImplicit false

theorem AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_linearEquiv_overlap_quotient_baseChange_of_lift
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (𝒱 : C.TwoAffineOpenCover)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B)
    (M : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))).Modules)
    (hM : Scheme.Modules.IsInvertible M)
    (J0 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A0)
    (J1 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A1)
    (J01 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A01) :
    let 𝒱B := 𝒱.pullback c B
    let cB := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
    let 𝒱BI := 𝒱.pullback c (B ⧸ I)
    let cBI := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))
    let A0B := (𝒱B.cover cB).A0
    let A1B := (𝒱B.cover cB).A1
    let A01B := (𝒱B.cover cB).A01
    let P0 := (𝒱BI.sectionsOf cBI M).M0
    let P1 := (𝒱BI.sectionsOf cBI M).M1
    ∀ (φ0 : A0B ⧸ J0 ≃+* (𝒱BI.cover cBI).A0)
      (φ1 : A1B ⧸ J1 ≃+* (𝒱BI.cover cBI).A1)
      (φ01 : A01B ⧸ J01 ≃+* (𝒱BI.cover cBI).A01)
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ0 a)) =
                (𝒱BI.cover cBI).ρ0 (φ0 (Ideal.Quotient.mk J0 a)))
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ1 a)) =
                (𝒱BI.cover cBI).ρ1 (φ1 (Ideal.Quotient.mk J1 a)))
      (P0' : Type u) [AddCommGroup P0'] [Module A0B P0'] [Module.Projective A0B P0']
      (P1' : Type u) [AddCommGroup P1'] [Module A1B P1'] [Module.Projective A1B P1'],
      letI : Module (A0B ⧸ J0) P0 := Module.compHom P0 φ0.toRingHom
      letI : Module (A1B ⧸ J1) P1 := Module.compHom P1 φ1.toRingHom
      ∀ (iso0 : (A0B ⧸ J0) ⊗[A0B] P0' ≃ₗ[A0B ⧸ J0] P0)
        (iso1 : (A1B ⧸ J1) ⊗[A1B] P1' ≃ₗ[A1B ⧸ J1] P1),
      letI : Algebra A0B A01B := (𝒱B.cover cB).ρ0.toRingHom.toAlgebra
      letI : Algebra A1B A01B := (𝒱B.cover cB).ρ1.toRingHom.toAlgebra
      letI : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI M).M01 := Module.compHom _ φ01.toRingHom
      ∃ (iso01₀ : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A0B] P0') ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01)
        (iso01₁ : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A1B] P1') ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01),
        (∀ p : P0', iso01₀ ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A0B] p)) =
              (𝒱BI.sectionsOf cBI M).r0 (iso0 ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p))) ∧
        (∀ p : P1', iso01₁ ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A1B] p)) =
              (𝒱BI.sectionsOf cBI M).r1 (iso1 ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p))) := by p2m_exact_reverting @_root_.FermatProofs.OverlapQuotientBaseChangeEquiv.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_pullback_baseChangeSnd_of_sectionsOf_lift_appLE_of_overlap_iso
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 16000000

noncomputable section

section Helpers
open TensorProduct

variable {B : Type u} [CommRing B] (I : Ideal B)
  {A : Type u} [CommRing A] [Algebra B A] {J : Ideal A}
  {AI : Type u} [CommRing AI] (φ : A ⧸ J ≃+* AI)
  {ML : Type u} [AddCommGroup ML] [Module A ML] [Module B ML] [IsScalarTower B A ML]
  {V : Type u} [AddCommGroup V] [Module AI V] [Module (B ⧸ I) V]
  {P : Type u} [AddCommGroup P] [Module AI P]

noncomputable def quotMapEquiv' {A' : Type u} [CommRing A'] [Algebra B A'] :
    (A' ⧸ (I.map (algebraMap B A'))) ≃+* ((B ⧸ I) ⊗[B] A') :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' I).toRingEquiv.trans
    (Algebra.TensorProduct.comm B A' (B ⧸ I)).toRingEquiv

theorem quotMapEquiv'_mk {A' : Type u} [CommRing A'] [Algebra B A'] (a : A') :
    quotMapEquiv' I (Ideal.Quotient.mk _ a) = (1 : B ⧸ I) ⊗ₜ[B] a := by
  change (Algebra.TensorProduct.comm B A' (B ⧸ I))
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' I) (Ideal.Quotient.mk _ a)) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, Algebra.TensorProduct.comm_tmul]

noncomputable def ofCompHomEquiv
    (e : letI := Module.compHom V φ.toRingHom; letI := Module.compHom P φ.toRingHom
         V ≃ₗ[A ⧸ J] P) :
    V ≃ₗ[AI] P :=
  letI := Module.compHom V φ.toRingHom; letI := Module.compHom P φ.toRingHom
  { toFun := e, invFun := e.symm,
    left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add,
    map_smul' := fun c v => by
      obtain ⟨d, hd⟩ := φ.surjective c
      show e (c • v) = c • e v
      rw [← hd]; exact e.map_smul d v }

theorem ofCompHomEquiv_apply
    (e : letI := Module.compHom V φ.toRingHom; letI := Module.compHom P φ.toRingHom
         V ≃ₗ[A ⧸ J] P) (v : V) :
    letI := Module.compHom V φ.toRingHom; letI := Module.compHom P φ.toRingHom
    ofCompHomEquiv φ e v = e v := rfl

theorem chartQuotEquiv_exists (hJI : J = I.map (algebraMap B A))
    (eS : (B ⧸ I) ⊗[B] ML ≃ₗ[B ⧸ I] V)
    (heSs : ∀ (s : A) (m : ML), eS ((1:B⧸I) ⊗ₜ[B] (s • m)) = φ (Ideal.Quotient.mk J s) • eS ((1:B⧸I) ⊗ₜ[B] m)) :
    letI := Module.compHom V φ.toRingHom
    ∃ cq : (A ⧸ J) ⊗[A] ML ≃ₗ[A ⧸ J] V, ∀ m : ML, cq ((1:A⧸J) ⊗ₜ[A] m) = eS ((1:B⧸I) ⊗ₜ[B] m) := by
  letI := Module.compHom V φ.toRingHom
  letI instAV : Module A V := Module.compHom V (φ.toRingHom.comp (Ideal.Quotient.mk J : A →+* A⧸J))
  haveI : IsScalarTower A (A⧸J) V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

  let u : ML →ₗ[A] V :=
    { toFun := fun m => eS ((1:B⧸I) ⊗ₜ[B] m),
      map_add' := fun m n => by simp only [TensorProduct.tmul_add, map_add],
      map_smul' := fun a m => heSs a m }
  have husurj : Function.Surjective u := by
    intro v
    obtain ⟨x, hx⟩ := eS.surjective v
    obtain ⟨m, hm⟩ := (quotTensorEquivQuotSMul ML I).symm.surjective x
    obtain ⟨m', hm'⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨m', by
      simp only [u, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hx, ← hm, ← hm', quotTensorEquivQuotSMul_symm_mk]⟩
  have hJker : (J • ⊤ : Submodule A ML) ≤ LinearMap.ker u := by
    rw [Submodule.smul_le]
    intro j hj m _
    simp only [LinearMap.mem_ker, u, LinearMap.coe_mk, AddHom.coe_mk]
    rw [heSs j m, Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero, zero_smul]
  let ū : (A⧸J) ⊗[A] ML →ₗ[A] V :=
    ((J • ⊤ : Submodule A ML).liftQ u hJker).comp (quotTensorEquivQuotSMul ML J).toLinearMap
  have hū_one_tmul : ∀ m, ū ((1:A⧸J) ⊗ₜ[A] m) = eS ((1:B⧸I) ⊗ₜ[B] m) := fun m => by
    simp only [ū, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [show (1:A⧸J) ⊗ₜ[A] m = (quotTensorEquivQuotSMul ML J).symm (Submodule.Quotient.mk m) from
          (quotTensorEquivQuotSMul_symm_mk J m).symm,
        LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]
    rfl
  have hūsurj : Function.Surjective ū := fun v => by
    obtain ⟨m, hm⟩ := husurj v; exact ⟨1 ⊗ₜ m, (hū_one_tmul m).trans hm⟩
  have hūinj : Function.Injective ū := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, hq⟩ := (quotTensorEquivQuotSMul ML J).symm.surjective x
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← hq, ← hm, quotTensorEquivQuotSMul_symm_mk] at hx ⊢
    rw [hū_one_tmul] at hx
    have h1 : (1:B⧸I) ⊗ₜ[B] m = (0 : (B⧸I)⊗[B]ML) :=
      eS.injective (hx.trans (map_zero eS).symm)
    have h2 : m ∈ (I • ⊤ : Submodule B ML) := by
      rwa [show (1:B⧸I) ⊗ₜ[B] m = (quotTensorEquivQuotSMul ML I).symm (Submodule.Quotient.mk m) from
        (quotTensorEquivQuotSMul_symm_mk I m).symm,
        EmbeddingLike.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at h1
    have h3 : m ∈ (J • ⊤ : Submodule A ML) := by
      refine Submodule.smul_induction_on h2 (fun i hi n _ => ?_) (fun x y hx hy => add_mem hx hy)
      rw [hJI, show (i • n : ML) = (algebraMap B A i) • n from (algebraMap_smul A i n).symm]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hi) trivial
    rw [show (1:A⧸J) ⊗ₜ[A] m = (quotTensorEquivQuotSMul ML J).symm (Submodule.Quotient.mk m) from
      (quotTensorEquivQuotSMul_symm_mk J m).symm,
      EmbeddingLike.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    exact h3
  have hmapsmul : ∀ (c : A⧸J) (x : (A⧸J)⊗[A]ML), ū (c • x) = (RingHom.id (A⧸J)) c • ū x := by
    intro c x
    simp only [RingHom.id_apply]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective c
    subst ha
    exact ū.map_smul a x
  exact ⟨⟨⟨⟨ū, ū.map_add⟩, hmapsmul⟩, Function.surjInv hūsurj,
          Function.leftInverse_surjInv ⟨hūinj, hūsurj⟩,
          Function.rightInverse_surjInv hūsurj⟩, hū_one_tmul⟩

noncomputable def chartQuotEquiv (hJI : J = I.map (algebraMap B A))
    (eS : (B ⧸ I) ⊗[B] ML ≃ₗ[B ⧸ I] V)
    (heSs : ∀ (s : A) (m : ML), eS ((1:B⧸I) ⊗ₜ[B] (s • m)) = φ (Ideal.Quotient.mk J s) • eS ((1:B⧸I) ⊗ₜ[B] m)) :
    letI := Module.compHom V φ.toRingHom
    (A ⧸ J) ⊗[A] ML ≃ₗ[A ⧸ J] V :=
  letI := Module.compHom V φ.toRingHom
  (chartQuotEquiv_exists I φ hJI eS heSs).choose

theorem chartQuotEquiv_one_tmul (hJI : J = I.map (algebraMap B A))
    (eS : (B ⧸ I) ⊗[B] ML ≃ₗ[B ⧸ I] V)
    (heSs : ∀ (s : A) (m : ML), eS ((1:B⧸I) ⊗ₜ[B] (s • m)) = φ (Ideal.Quotient.mk J s) • eS ((1:B⧸I) ⊗ₜ[B] m))
    (m : ML) :
    letI := Module.compHom V φ.toRingHom
    chartQuotEquiv I φ hJI eS heSs ((1:A⧸J) ⊗ₜ[A] m) = eS ((1:B⧸I) ⊗ₜ[B] m) :=
  letI := Module.compHom V φ.toRingHom
  (chartQuotEquiv_exists I φ hJI eS heSs).choose_spec m

theorem surjective_chartQuotEquiv_one_tmul (hJI : J = I.map (algebraMap B A))
    (eS : (B ⧸ I) ⊗[B] ML ≃ₗ[B ⧸ I] V)
    (heSs : ∀ (s : A) (m : ML), eS ((1:B⧸I) ⊗ₜ[B] (s • m)) = φ (Ideal.Quotient.mk J s) • eS ((1:B⧸I) ⊗ₜ[B] m)) :
    Function.Surjective (fun m : ML => eS ((1:B⧸I) ⊗ₜ[B] m)) := fun v => by
  letI := Module.compHom V φ.toRingHom
  obtain ⟨x, hx⟩ := (chartQuotEquiv I φ hJI eS heSs).surjective v
  obtain ⟨q, hq⟩ := (quotTensorEquivQuotSMul ML J).symm.surjective x
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨m, by rw [← hx, ← hq, ← hm, quotTensorEquivQuotSMul_symm_mk, chartQuotEquiv_one_tmul]⟩

end Helpers

theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (𝒱 : C.TwoAffineOpenCover)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B)
    (ι : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hι : ι.1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (M : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))).Modules)
    (hM : Scheme.Modules.IsInvertible M)
    (J0 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A0)
    (J1 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A1)
    (J01 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A01) :
    let 𝒱B := 𝒱.pullback c B
    let cB := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
    let 𝒱BI := 𝒱.pullback c (B ⧸ I)
    let cBI := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))
    let σst := RelPicard.baseChangeSnd c
      (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))
    let A0B := (𝒱B.cover cB).A0
    let A1B := (𝒱B.cover cB).A1
    let A01B := (𝒱B.cover cB).A01
    let P0 := (𝒱BI.sectionsOf cBI M).M0
    let P1 := (𝒱BI.sectionsOf cBI M).M1
    ∀ (φ0 : A0B ⧸ J0 ≃+* (𝒱BI.cover cBI).A0)
      (φ1 : A1B ⧸ J1 ≃+* (𝒱BI.cover cBI).A1)
      (φ01 : A01B ⧸ J01 ≃+* (𝒱BI.cover cBI).A01)
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ0 a)) =
                (𝒱BI.cover cBI).ρ0 (φ0 (Ideal.Quotient.mk J0 a)))
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ1 a)) =
                (𝒱BI.cover cBI).ρ1 (φ1 (Ideal.Quotient.mk J1 a)))
      (_ : ∀ a, φ0 (Ideal.Quotient.mk J0 a) =
          (σst.appLE 𝒱B.U0 𝒱BI.U0
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a)
      (_ : ∀ a, φ1 (Ideal.Quotient.mk J1 a) =
          (σst.appLE 𝒱B.U1 𝒱BI.U1
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a)
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 a) =
          (σst.appLE (𝒱B.U0 ⊓ 𝒱B.U1) (𝒱BI.U0 ⊓ 𝒱BI.U1)
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a)
      (P0' : Type u) [AddCommGroup P0'] [Module A0B P0']
      (P1' : Type u) [AddCommGroup P1'] [Module A1B P1'],
      letI : Module (A0B ⧸ J0) P0 := Module.compHom P0 φ0.toRingHom
      letI : Module (A1B ⧸ J1) P1 := Module.compHom P1 φ1.toRingHom
      ∀ (iso0 : (A0B ⧸ J0) ⊗[A0B] P0' ≃ₗ[A0B ⧸ J0] P0)
        (iso1 : (A1B ⧸ J1) ⊗[A1B] P1' ≃ₗ[A1B ⧸ J1] P1),
      letI : Algebra A0B A01B := (𝒱B.cover cB).ρ0.toRingHom.toAlgebra
      letI : Algebra A1B A01B := (𝒱B.cover cB).ρ1.toRingHom.toAlgebra
      letI : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI M).M01 := Module.compHom _ φ01.toRingHom
      ∀ (σ' : A01B ⊗[A0B] P0' ≃ₗ[A01B] A01B ⊗[A1B] P1')
        (iso01 : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A0B] P0') ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01)
        (_ : ∀ (p : P0'), iso01 ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A0B] p)) =
              (𝒱BI.sectionsOf cBI M).r0 (iso0 ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p)))
        (_ : ∀ (p : P1'), iso01 ((1 : A01B ⧸ J01) ⊗ₜ[A01B] (σ'.symm ((1 : A01B) ⊗ₜ[A1B] p))) =
              (𝒱BI.sectionsOf cBI M).r1 (iso1 ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p)))
        (L' : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R B)).Modules)
        (_ : Scheme.Modules.IsInvertible L')
        (e0' : (𝒱B.sectionsOf cB L').M0 ≃ₗ[A0B] P0')
        (e1' : (𝒱B.sectionsOf cB L').M1 ≃ₗ[A1B] P1')
        (e01' : (𝒱B.sectionsOf cB L').M01 ≃ₗ[A01B] A01B ⊗[A0B] P0')
        (_ : ∀ m, e01' ((𝒱B.sectionsOf cB L').r0 m) = (1 : A01B) ⊗ₜ[A0B] e0' m)
        (_ : ∀ m, σ' (e01' ((𝒱B.sectionsOf cB L').r1 m)) = (1 : A01B) ⊗ₜ[A1B] e1' m),
        Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ι)).obj L' ≅ M) := by
  intro 𝒱B cB 𝒱BI cBI σst A0B A1B A01B P0 P1 φ0 φ1 φ01 hφρ0 hφρ1 hψ0 hψ1 hψ01
    P0' _ _ P1' _ _ iso0 iso1 σ' iso01 hiso01_r0 hiso01_r1 L' hL' e0' e1' e01' he0' hσ'

  letI : Algebra A0B A01B := (𝒱B.cover cB).ρ0.toRingHom.toAlgebra
  letI : Algebra A1B A01B := (𝒱B.cover cB).ρ1.toRingHom.toAlgebra
  letI : Module (A0B ⧸ J0) P0 := Module.compHom P0 φ0.toRingHom
  letI : Module (A1B ⧸ J1) P1 := Module.compHom P1 φ1.toRingHom
  letI : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI M).M01 := Module.compHom _ φ01.toRingHom
  have hιeq : ι = RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)) :=
    Subtype.ext (hι.trans (by rfl))
  rw [hιeq]
  set σbc := RelPicard.baseChangeSnd c (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))
  have hL'pb : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback σbc).obj L') := hL'.pullback σbc

  obtain ⟨eS0, eS1, eS01, heSr0, heSr1, _, _, _, heSs0, heSs1, hyp395⟩ :=
    AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_stage_sectionsOf_baseChange_equiv_of_locallyTrivial
      𝒱 c B (B ⧸ I) L' hL'.exists_trivialization

  obtain ⟨eR0, eR1, eR01, heR0, heR1, heR01⟩ :=
    AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_stage_baseChangeIsos_structureSheaf
      𝒱 c B (B ⧸ I)

  have hφeR0 : ∀ a, φ0 (Ideal.Quotient.mk J0 a) = eR0 ((1:B⧸I) ⊗ₜ[B] a) :=
    fun a => (hψ0 a).trans (heR0 a).symm
  have hφeR1 : ∀ a, φ1 (Ideal.Quotient.mk J1 a) = eR1 ((1:B⧸I) ⊗ₜ[B] a) :=
    fun a => (hψ1 a).trans (heR1 a).symm
  have hφeR01 : ∀ a, φ01 (Ideal.Quotient.mk J01 a) = eR01 ((1:B⧸I) ⊗ₜ[B] a) :=
    fun a => (hψ01 a).trans (heR01 a).symm

  have hJI_of : ∀ {A' : Type u} [CommRing A'] [Algebra B A'] {J' : Ideal A'} {AI' : Type u}
      [CommRing AI'] [Algebra (B⧸I) AI'] (φ' : A' ⧸ J' ≃+* AI') (eR' : (B⧸I) ⊗[B] A' ≃ₐ[B⧸I] AI'),
      (∀ a, φ' (Ideal.Quotient.mk J' a) = eR' ((1:B⧸I) ⊗ₜ[B] a)) →
      J' = I.map (algebraMap B A') := by
    intro A' _ _ J' AI' _ _ φ' eR' hφeR'
    ext a
    rw [show (a ∈ J') ↔ ((1:B⧸I) ⊗ₜ[B] a = (0 : (B⧸I) ⊗[B] A')) from by
          rw [← Ideal.Quotient.eq_zero_iff_mem, ← (EmbeddingLike.map_eq_zero_iff (f := φ')), hφeR']
          exact EmbeddingLike.map_eq_zero_iff (f := eR'),
        ← quotMapEquiv'_mk I a, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hJ0I : J0 = I.map (algebraMap B A0B) := hJI_of φ0 eR0 hφeR0
  have hJ1I : J1 = I.map (algebraMap B A1B) := hJI_of φ1 eR1 hφeR1
  have hJ01I : J01 = I.map (algebraMap B A01B) := hJI_of φ01 eR01 hφeR01

  have heSs0' : ∀ (s : A0B) (m : _), eS0 ((1:B⧸I) ⊗ₜ[B] (s • m)) =
      φ0 (Ideal.Quotient.mk J0 s) • eS0 ((1:B⧸I) ⊗ₜ[B] m) :=
    fun s m => (heSs0 s m).trans (by rw [hψ0])
  have heSs1' : ∀ (s : A1B) (m : _), eS1 ((1:B⧸I) ⊗ₜ[B] (s • m)) =
      φ1 (Ideal.Quotient.mk J1 s) • eS1 ((1:B⧸I) ⊗ₜ[B] m) :=
    fun s m => (heSs1 s m).trans (by rw [hψ1])
  have hyp396 : ∀ (s : A01B) (m : _), eS01 ((1:B⧸I) ⊗ₜ[B] (s • m)) =
      φ01 (Ideal.Quotient.mk J01 s) • eS01 ((1:B⧸I) ⊗ₜ[B] m) :=
    fun s m => (hyp395 s m).trans (by rw [hψ01])

  letI : Module (A0B ⧸ J0) (𝒱BI.sectionsOf cBI ((Scheme.Modules.pullback σbc).obj L')).M0 :=
    Module.compHom _ φ0.toRingHom
  letI : Module (A1B ⧸ J1) (𝒱BI.sectionsOf cBI ((Scheme.Modules.pullback σbc).obj L')).M1 :=
    Module.compHom _ φ1.toRingHom
  letI : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI ((Scheme.Modules.pullback σbc).obj L')).M01 :=
    Module.compHom _ φ01.toRingHom

  let cq0 := chartQuotEquiv I φ0 hJ0I eS0 heSs0'
  let cq1 := chartQuotEquiv I φ1 hJ1I eS1 heSs1'
  let cq01 := chartQuotEquiv I φ01 hJ01I eS01 hyp396

  let e0 : (𝒱BI.sectionsOf cBI ((Scheme.Modules.pullback σbc).obj L')).M0 ≃ₗ[(𝒱BI.cover cBI).A0]
           (𝒱BI.sectionsOf cBI M).M0 :=
    ofCompHomEquiv φ0 (cq0.symm.trans ((LinearEquiv.baseChange A0B (A0B⧸J0) _ _ e0').trans iso0))
  let e1 : (𝒱BI.sectionsOf cBI ((Scheme.Modules.pullback σbc).obj L')).M1 ≃ₗ[(𝒱BI.cover cBI).A1]
           (𝒱BI.sectionsOf cBI M).M1 :=
    ofCompHomEquiv φ1 (cq1.symm.trans ((LinearEquiv.baseChange A1B (A1B⧸J1) _ _ e1').trans iso1))
  let e01 : (𝒱BI.sectionsOf cBI ((Scheme.Modules.pullback σbc).obj L')).M01 ≃ₗ[(𝒱BI.cover cBI).A01]
            (𝒱BI.sectionsOf cBI M).M01 :=
    ofCompHomEquiv φ01 (cq01.symm.trans ((LinearEquiv.baseChange A01B (A01B⧸J01) _ _ e01').trans iso01))

  have he0_gen : ∀ m, e0 (eS0 ((1:B⧸I) ⊗ₜ[B] m)) = iso0 ((1:A0B⧸J0) ⊗ₜ[A0B] e0' m) := fun m => by
    show iso0 (LinearEquiv.baseChange _ _ _ _ e0' (cq0.symm (eS0 (1 ⊗ₜ m)))) = _
    rw [show cq0.symm (eS0 (1 ⊗ₜ m)) = (1:A0B⧸J0) ⊗ₜ[A0B] m from
          cq0.injective (by rw [LinearEquiv.apply_symm_apply, chartQuotEquiv_one_tmul]),
        LinearEquiv.baseChange_tmul]
  have he1_gen : ∀ m, e1 (eS1 ((1:B⧸I) ⊗ₜ[B] m)) = iso1 ((1:A1B⧸J1) ⊗ₜ[A1B] e1' m) := fun m => by
    show iso1 (LinearEquiv.baseChange _ _ _ _ e1' (cq1.symm (eS1 (1 ⊗ₜ m)))) = _
    rw [show cq1.symm (eS1 (1 ⊗ₜ m)) = (1:A1B⧸J1) ⊗ₜ[A1B] m from
          cq1.injective (by rw [LinearEquiv.apply_symm_apply, chartQuotEquiv_one_tmul]),
        LinearEquiv.baseChange_tmul]
  have overlapIso_one_tmul_gen : ∀ m, e01 (eS01 ((1:B⧸I) ⊗ₜ[B] m)) = iso01 ((1:A01B⧸J01) ⊗ₜ[A01B] e01' m) := fun m => by
    show iso01 (LinearEquiv.baseChange _ _ _ _ e01' (cq01.symm (eS01 (1 ⊗ₜ m)))) = _
    rw [show cq01.symm (eS01 (1 ⊗ₜ m)) = (1:A01B⧸J01) ⊗ₜ[A01B] m from
          cq01.injective (by rw [LinearEquiv.apply_symm_apply, chartQuotEquiv_one_tmul]),
        LinearEquiv.baseChange_tmul]

  refine Scheme.TwoAffineOpenCover.nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible
    𝒱BI cBI ((Scheme.Modules.pullback σbc).obj L') M hL'pb hM e0 e1 e01 ?_ ?_
  ·
    intro v
    obtain ⟨m, rfl⟩ := surjective_chartQuotEquiv_one_tmul I φ0 hJ0I eS0 heSs0' v
    rw [show (𝒱BI.sectionsOf cBI ((Scheme.Modules.pullback σbc).obj L')).r0 (eS0 ((1:B⧸I) ⊗ₜ[B] m))
          = eS01 ((1:B⧸I) ⊗ₜ[B] (𝒱B.sectionsOf cB L').r0 m) from by
        have := heSr0 ((1:B⧸I) ⊗ₜ[B] m); rw [LinearMap.baseChange_tmul] at this; exact this.symm,
      overlapIso_one_tmul_gen, he0', hiso01_r0, he0_gen]
  ·
    intro v
    obtain ⟨m, rfl⟩ := surjective_chartQuotEquiv_one_tmul I φ1 hJ1I eS1 heSs1' v
    rw [show (𝒱BI.sectionsOf cBI ((Scheme.Modules.pullback σbc).obj L')).r1 (eS1 ((1:B⧸I) ⊗ₜ[B] m))
          = eS01 ((1:B⧸I) ⊗ₜ[B] (𝒱B.sectionsOf cB L').r1 m) from by
        have := heSr1 ((1:B⧸I) ⊗ₜ[B] m); rw [LinearMap.baseChange_tmul] at this; exact this.symm,
      overlapIso_one_tmul_gen,
      show e01' ((𝒱B.sectionsOf cB L').r1 m) = σ'.symm ((1:A01B) ⊗ₜ[A1B] e1' m) from
        σ'.injective (by rw [LinearEquiv.apply_symm_apply, hσ']),
      hiso01_r1, he1_gen]
end
end S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_pullback_baseChangeSnd_of_sectionsOf_lift_appLE_of_overlap_iso
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra TensorProduct

set_option autoImplicit false

theorem AlgebraicGeometry.Scheme.TwoAffineOpenCover.nonempty_iso_pullback_baseChangeSnd_of_sectionsOf_lift_appLE_of_overlap_iso
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (𝒱 : C.TwoAffineOpenCover)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B)
    (ι : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hι : ι.1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (M : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))).Modules)
    (hM : Scheme.Modules.IsInvertible M)
    (J0 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A0)
    (J1 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A1)
    (J01 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B))).A01) :
    let 𝒱B := 𝒱.pullback c B
    let cB := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
    let 𝒱BI := 𝒱.pullback c (B ⧸ I)
    let cBI := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))
    let σst := RelPicard.baseChangeSnd c
      (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))
    let A0B := (𝒱B.cover cB).A0
    let A1B := (𝒱B.cover cB).A1
    let A01B := (𝒱B.cover cB).A01
    let P0 := (𝒱BI.sectionsOf cBI M).M0
    let P1 := (𝒱BI.sectionsOf cBI M).M1
    ∀ (φ0 : A0B ⧸ J0 ≃+* (𝒱BI.cover cBI).A0)
      (φ1 : A1B ⧸ J1 ≃+* (𝒱BI.cover cBI).A1)
      (φ01 : A01B ⧸ J01 ≃+* (𝒱BI.cover cBI).A01)
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ0 a)) =
                (𝒱BI.cover cBI).ρ0 (φ0 (Ideal.Quotient.mk J0 a)))
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ1 a)) =
                (𝒱BI.cover cBI).ρ1 (φ1 (Ideal.Quotient.mk J1 a)))
      (_ : ∀ a, φ0 (Ideal.Quotient.mk J0 a) =
          (σst.appLE 𝒱B.U0 𝒱BI.U0
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a)
      (_ : ∀ a, φ1 (Ideal.Quotient.mk J1 a) =
          (σst.appLE 𝒱B.U1 𝒱BI.U1
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a)
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 a) =
          (σst.appLE (𝒱B.U0 ⊓ 𝒱B.U1) (𝒱BI.U0 ⊓ 𝒱BI.U1)
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c
              (RelPicard.LocallyOfFinitePresentation₂.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a)
      (P0' : Type u) [AddCommGroup P0'] [Module A0B P0']
      (P1' : Type u) [AddCommGroup P1'] [Module A1B P1'],
      letI : Module (A0B ⧸ J0) P0 := Module.compHom P0 φ0.toRingHom
      letI : Module (A1B ⧸ J1) P1 := Module.compHom P1 φ1.toRingHom
      ∀ (iso0 : (A0B ⧸ J0) ⊗[A0B] P0' ≃ₗ[A0B ⧸ J0] P0)
        (iso1 : (A1B ⧸ J1) ⊗[A1B] P1' ≃ₗ[A1B ⧸ J1] P1),
      letI : Algebra A0B A01B := (𝒱B.cover cB).ρ0.toRingHom.toAlgebra
      letI : Algebra A1B A01B := (𝒱B.cover cB).ρ1.toRingHom.toAlgebra
      letI : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI M).M01 := Module.compHom _ φ01.toRingHom
      ∀ (σ' : A01B ⊗[A0B] P0' ≃ₗ[A01B] A01B ⊗[A1B] P1')
        (iso01 : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A0B] P0') ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01)
        (_ : ∀ (p : P0'), iso01 ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A0B] p)) =
              (𝒱BI.sectionsOf cBI M).r0 (iso0 ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p)))
        (_ : ∀ (p : P1'), iso01 ((1 : A01B ⧸ J01) ⊗ₜ[A01B] (σ'.symm ((1 : A01B) ⊗ₜ[A1B] p))) =
              (𝒱BI.sectionsOf cBI M).r1 (iso1 ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p)))
        (L' : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R B)).Modules)
        (_ : Scheme.Modules.IsInvertible L')
        (e0' : (𝒱B.sectionsOf cB L').M0 ≃ₗ[A0B] P0')
        (e1' : (𝒱B.sectionsOf cB L').M1 ≃ₗ[A1B] P1')
        (e01' : (𝒱B.sectionsOf cB L').M01 ≃ₗ[A01B] A01B ⊗[A0B] P0')
        (_ : ∀ m, e01' ((𝒱B.sectionsOf cB L').r0 m) = (1 : A01B) ⊗ₜ[A0B] e0' m)
        (_ : ∀ m, σ' (e01' ((𝒱B.sectionsOf cB L').r1 m)) = (1 : A01B) ⊗ₜ[A1B] e1' m),
        Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ι)).obj L' ≅ M) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_pullback_baseChangeSnd_of_sectionsOf_lift_appLE_of_overlap_iso.solution
end
section
namespace FermatProofs.S_Module_Projective_nonempty_linearEquiv_of_baseChange_quotient_of_squareZero

universe u

set_option autoImplicit false
set_option maxHeartbeats 6400000

open TensorProduct

theorem solution
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (P₁ P₂ : Type u) [AddCommGroup P₁] [AddCommGroup P₂] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Finite R P₁]
    [Module.Projective R P₂] [Module.Finite R P₂]
    (e : ((R ⧸ I) ⊗[R] P₁) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] P₂)) :
    Nonempty (P₁ ≃ₗ[R] P₂) := by
  classical
  have hIjac : I ≤ (⊥ : Ideal R).jacobson := by
    rw [Ideal.jacobson_bot]
    refine le_trans (fun a ha => ?_) (nilradical_le_jacobson R)
    exact ⟨2, by have := Ideal.pow_mem_pow ha 2; rw [hI] at this; simpa using this⟩

  have hB : ∀ {P : Type u} [AddCommGroup P] [Module R P] (p : P),
      (1 : R⧸I) ⊗ₜ[R] p = 0 → p ∈ I • (⊤ : Submodule R P) := by
    intro P _ _ p hp
    rw [← Submodule.Quotient.mk_eq_zero]
    have h1 : (quotTensorEquivQuotSMul P I) ((1 : R⧸I) ⊗ₜ[R] p) = Submodule.Quotient.mk p := by
      have := quotTensorEquivQuotSMul_mk_tmul I (1 : R) p
      simpa using this
    rw [← h1, hp, map_zero]
  let q₁ : P₁ →ₗ[R] (R ⧸ I) ⊗[R] P₁ := (TensorProduct.mk R (R ⧸ I) P₁) 1
  let q₂ : P₂ →ₗ[R] (R ⧸ I) ⊗[R] P₂ := (TensorProduct.mk R (R ⧸ I) P₂) 1
  have hqsurj : ∀ {P : Type u} [AddCommGroup P] [Module R P],
      Function.Surjective ((TensorProduct.mk R (R ⧸ I) P) 1) := by
    intro P _ _ z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul r p =>
      obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
      refine ⟨r' • p, ?_⟩
      simp only [TensorProduct.mk_apply]
      rw [← Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add x y hx hy =>
      obtain ⟨px, hpx⟩ := hx; obtain ⟨py, hpy⟩ := hy
      exact ⟨px + py, by simp only [map_add, hpx, hpy]⟩
  obtain ⟨f, hf⟩ :=
    Module.projective_lifting_property q₂ ((e.toLinearMap.restrictScalars R).comp q₁) hqsurj
  obtain ⟨f', hf'⟩ :=
    Module.projective_lifting_property q₁ ((e.symm.toLinearMap.restrictScalars R).comp q₂) hqsurj
  have hff' : ∀ p, q₁ (f' (f p)) = q₁ p := fun p => by
    have h1 : q₂ (f p) = e (q₁ p) := by
      have := congrFun (congrArg DFunLike.coe hf) p; simpa [q₁, q₂] using this
    have h2 : q₁ (f' (f p)) = e.symm (q₂ (f p)) := by
      have := congrFun (congrArg DFunLike.coe hf') (f p); simpa [q₁, q₂] using this
    rw [h2, h1, LinearEquiv.symm_apply_apply]
  have hf'f : ∀ p, q₂ (f (f' p)) = q₂ p := fun p => by
    have h1 : q₁ (f' p) = e.symm (q₂ p) := by
      have := congrFun (congrArg DFunLike.coe hf') p; simpa [q₁, q₂] using this
    have h2 : q₂ (f (f' p)) = e (q₁ (f' p)) := by
      have := congrFun (congrArg DFunLike.coe hf) (f' p); simpa [q₁, q₂] using this
    rw [h2, h1, LinearEquiv.apply_symm_apply]
  have hA : ∀ {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P]
      (N : Submodule R P), N ⊔ I • ⊤ = ⊤ → N = ⊤ := by
    intro P _ _ _ N h
    refine le_antisymm le_top ?_
    exact Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hIjac
      (le_of_eq h.symm)
  have hff'_surj : Function.Surjective (f'.comp f) := by
    rw [← LinearMap.range_eq_top]
    refine hA _ ?_
    rw [eq_top_iff]; intro p _
    have hmem : p - f' (f p) ∈ I • (⊤ : Submodule R P₁) := by
      refine hB _ ?_
      have : q₁ (p - f' (f p)) = 0 := by rw [map_sub, hff' p, sub_self]
      simpa only [q₁, TensorProduct.mk_apply] using this
    exact Submodule.mem_sup.mpr ⟨f' (f p), LinearMap.mem_range.mpr ⟨p, rfl⟩,
      p - f' (f p), hmem, by abel⟩
  have hf'f_surj : Function.Surjective (f.comp f') := by
    rw [← LinearMap.range_eq_top]
    refine hA _ ?_
    rw [eq_top_iff]; intro p _
    have hmem : p - f (f' p) ∈ I • (⊤ : Submodule R P₂) := by
      refine hB _ ?_
      have : q₂ (p - f (f' p)) = 0 := by rw [map_sub, hf'f p, sub_self]
      simpa only [q₂, TensorProduct.mk_apply] using this
    exact Submodule.mem_sup.mpr ⟨f (f' p), LinearMap.mem_range.mpr ⟨p, rfl⟩,
      p - f (f' p), hmem, by abel⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun a b hab =>
      (OrzechProperty.injective_of_surjective_endomorphism (f'.comp f) hff'_surj)
        (by simp only [LinearMap.comp_apply, hab]),
     fun p => let ⟨q, hq⟩ := hf'f_surj p; ⟨f' q, by simpa [LinearMap.comp_apply] using hq⟩⟩
  exact ⟨LinearEquiv.ofBijective f hf_bij⟩
end S_Module_Projective_nonempty_linearEquiv_of_baseChange_quotient_of_squareZero
end FermatProofs
end
section

universe u

set_option autoImplicit false

open TensorProduct

theorem Module.Projective.nonempty_linearEquiv_of_baseChange_quotient_of_squareZero
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (P₁ P₂ : Type u) [AddCommGroup P₁] [AddCommGroup P₂] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Finite R P₁]
    [Module.Projective R P₂] [Module.Finite R P₂]
    (e : ((R ⧸ I) ⊗[R] P₁) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] P₂)) :
    Nonempty (P₁ ≃ₗ[R] P₂) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Projective_nonempty_linearEquiv_of_baseChange_quotient_of_squareZero.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_unit_of_pullback_squareZero

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 32000000

noncomputable section

private theorem proj_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (M : Type u) [AddCommGroup M] [Module S M] [Module.Projective S M] :
    letI : Module R M := Module.compHom M e.toRingHom
    Module.Projective R M := by
  letI : Module R M := Module.compHom M e.toRingHom
  haveI : RingHomInvPair (e.symm : S →+* R) (e : R →+* S) := RingHomInvPair.of_ringEquiv e.symm
  haveI : RingHomInvPair (e : R →+* S) (e.symm : S →+* R) := RingHomInvPair.of_ringEquiv e
  have slEq : M ≃ₛₗ[(e.symm : S →+* R)] M :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl,
      map_smul' := fun s m => by
        simp only [id]
        change s • m = (e (e.symm s)) • m
        rw [e.apply_symm_apply] }
  exact Module.Projective.of_equiv slEq

private theorem fin_of_surj {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (M : Type u) [AddCommGroup M] [Module S M]
    [Module.Finite S M] :
    letI : Module R M := Module.compHom M f
    Module.Finite R M := by
  letI : Module R M := Module.compHom M f
  obtain ⟨s, hs⟩ := ‹Module.Finite S M›.1
  refine ⟨s, ?_⟩
  rw [eq_top_iff]; intro m _
  have hm : m ∈ Submodule.span S (↑s : Set M) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · intro x hx; exact Submodule.subset_span hx
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    obtain ⟨r, hr⟩ := hf a
    have heq : a • x = r • x := by
      show a • x = f r • x; rw [hr]
    rw [heq]; exact Submodule.smul_mem _ r hx

theorem solution
    {B : Type u} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (L : (Spec (CommRingCat.of B)).Modules) (hL : Scheme.Modules.IsInvertible L)
    (h : Nonempty ((Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj L
          ≅ SheafOfModules.unit (Spec (CommRingCat.of (B ⧸ I))).ringCatSheaf)) :
    Nonempty (L ≅ SheafOfModules.unit (Spec (CommRingCat.of B)).ringCatSheaf) := by

  haveI hIso := Scheme.Modules.isIso_fromTildeGamma_of_locallyTrivial
    (R := CommRingCat.of B) L hL.exists_trivialization

  let eL := @asIso _ _ _ _ _ hIso

  have hPtop := Scheme.Modules.projective_sections_of_locallyTrivial (X := Spec (.of B)) L
    hL.exists_trivialization ⟨⊤, isAffineOpen_top _⟩
  have hFtop := Scheme.Modules.finite_sections_of_locallyTrivial (X := Spec (.of B)) L
    hL.exists_trivialization ⟨⊤, isAffineOpen_top _⟩
  let gsi : B ≃+* ↑Γ(Spec (CommRingCat.of B), (⊤ : (Spec (.of B)).Opens)) :=
    (StructureSheaf.globalSectionsIso B).commRingCatIsoToRingEquiv
  haveI hQproj : Module.Projective B
      ↑((moduleSpecΓFunctor (R := CommRingCat.of B)).obj L) := by
    have := proj_of_ringEquiv gsi (↑Γ(L, (⊤ : (Spec (.of B)).Opens)))
    exact this
  haveI hQfin : Module.Finite B
      ↑((moduleSpecΓFunctor (R := CommRingCat.of B)).obj L) := by
    have := fin_of_surj gsi.toRingHom gsi.surjective (↑Γ(L, (⊤ : (Spec (.of B)).Opens)))
    exact this

  let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have e5 :=
    (tilde.pullbackSpecIso φ ((moduleSpecΓFunctor (R := CommRingCat.of B)).obj L)).symm ≪≫
    (Scheme.Modules.pullback (Spec.map φ)).mapIso eL ≪≫
    h.some ≪≫
    (tildeSelf (R := CommRingCat.of (B ⧸ I))).symm

  have e6 := (tilde.fullyFaithfulFunctor (R := CommRingCat.of (B ⧸ I))).preimageIso e5

  let e7 : ((B ⧸ I) ⊗[B] ↑((moduleSpecΓFunctor (R := CommRingCat.of B)).obj L))
      ≃ₗ[B ⧸ I] (B ⧸ I) ⊗[B] B :=
    e6.toLinearEquiv.trans (TensorProduct.AlgebraTensorModule.rid B (B ⧸ I) (B ⧸ I)).symm

  obtain ⟨eQB⟩ := Module.Projective.nonempty_linearEquiv_of_baseChange_quotient_of_squareZero
    I hI (↑((moduleSpecΓFunctor (R := CommRingCat.of B)).obj L)) B e7

  exact ⟨eL.symm ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso (LinearEquiv.toModuleIso eQB) ≪≫
    tildeSelf (R := CommRingCat.of B)⟩

end
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_unit_of_pullback_squareZero
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_unit_of_pullback_squareZero
    {B : Type u} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (L : (Spec (CommRingCat.of B)).Modules) (hL : Scheme.Modules.IsInvertible L)
    (h : Nonempty ((Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj L
          ≅ SheafOfModules.unit (Spec (CommRingCat.of (B ⧸ I))).ringCatSheaf)) :
    Nonempty (L ≅ SheafOfModules.unit (Spec (CommRingCat.of B)).ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_unit_of_pullback_squareZero.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_pullback_rigSection_of_squareZero_of_pullback_iso
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 24000000

theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (ι : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hι : ι.1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (M : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I)))))
    (L' : (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).Modules)
    (hL' : Scheme.Modules.IsInvertible L')
    (isoL : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ι)).obj L' ≅ M.L)) :
    Nonempty
      ((Scheme.Modules.pullback (rigSection c (Spec.map (CommRingCat.ofHom (algebraMap R B))) ε)).obj L'
        ≅ SheafOfModules.unit (Spec (CommRingCat.of B)).ringCatSheaf) := by
  have hεL'inv : Scheme.Modules.IsInvertible
      ((Scheme.Modules.pullback
        (rigSection c (Spec.map (CommRingCat.ofHom (algebraMap R B))) ε)).obj L') :=
    hL'.pullback _

  have step1 :
      (Scheme.Modules.pullback ι.1).obj
        ((Scheme.Modules.pullback
          (rigSection c (Spec.map (CommRingCat.ofHom (algebraMap R B))) ε)).obj L')
        ≅ SheafOfModules.unit (Spec (CommRingCat.of (B ⧸ I))).ringCatSheaf :=
    (Scheme.Modules.pullbackComp _ _).app L' ≪≫
      (Scheme.Modules.pullbackCongr (rigSection_baseChangeSnd c ε ι).symm).app L' ≪≫
      ((Scheme.Modules.pullbackComp _ _).app L').symm ≪≫
      (Scheme.Modules.pullback _).mapIso isoL.some ≪≫
      M.rigidified.some

  have htriv : Nonempty ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj
        ((Scheme.Modules.pullback
          (rigSection c (Spec.map (CommRingCat.ofHom (algebraMap R B))) ε)).obj L')
        ≅ SheafOfModules.unit (Spec (CommRingCat.of (B ⧸ I))).ringCatSheaf) := by
    rw [← hι]; exact ⟨step1⟩
  exact Scheme.Modules.IsInvertible.nonempty_iso_unit_of_pullback_squareZero I hI _ hεL'inv htriv
end S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_pullback_rigSection_of_squareZero_of_pullback_iso
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra TensorProduct

set_option autoImplicit false

theorem AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_iso_unit_pullback_rigSection_of_squareZero_of_pullback_iso
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (ι : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hι : ι.1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (M : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I)))))
    (L' : (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).Modules)
    (hL' : Scheme.Modules.IsInvertible L')
    (isoL : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ι)).obj L' ≅ M.L)) :
    Nonempty
      ((Scheme.Modules.pullback (rigSection c (Spec.map (CommRingCat.ofHom (algebraMap R B))) ε)).obj L'
        ≅ SheafOfModules.unit (Spec (CommRingCat.of B)).ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_pullback_rigSection_of_squareZero_of_pullback_iso.solution
end
section
namespace FermatProofs.S_Module_finrank_baseChange_eq_of_quotient_squareZero_linearEquiv

universe u

open TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem solution
    {R : Type u} [CommRing R] (J : Ideal R) (hJ : J ^ 2 = ⊥)
    {S : Type u} [CommRing S] (φ : R ⧸ J ≃+* S)
    (P : Type u) [AddCommGroup P] [Module S P]
    (P' : Type u) [AddCommGroup P'] [Module R P'] {n : ℕ}
    (hrk : ∀ (K : Type u) [Field K] [Algebra S K], Module.finrank K (K ⊗[S] P) = n) :
    letI : Module (R ⧸ J) P := Module.compHom P φ.toRingHom
    ((R ⧸ J) ⊗[R] P' ≃ₗ[R ⧸ J] P) →
    ∀ (K : Type u) [Field K] [Algebra R K], Module.finrank K (K ⊗[R] P') = n := by
  letI : Module (R ⧸ J) P := Module.compHom P φ.toRingHom
  intro iso K _ _
  have hJK : ∀ x ∈ J, (algebraMap R K) x = 0 := fun x hx => by
    have h2 : (algebraMap R K x) ^ 2 = 0 := by
      rw [← map_pow]
      have : x ^ 2 = 0 := by
        have h := Ideal.pow_mem_pow hx 2; rw [hJ] at h; exact Ideal.mem_bot.mp h
      rw [this, map_zero]
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  letI : Algebra (R ⧸ J) K := (Ideal.Quotient.lift J (algebraMap R K) hJK).toAlgebra
  haveI : IsScalarTower R (R ⧸ J) K := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun a => (Ideal.Quotient.lift_mk J (algebraMap R K) hJK).symm)

  have e1 : K ⊗[R] P' ≃ₗ[K] K ⊗[R ⧸ J] P :=
    (AlgebraTensorModule.cancelBaseChange R (R ⧸ J) K K P').symm.trans
      (LinearEquiv.baseChange (R ⧸ J) K ((R ⧸ J) ⊗[R] P') P iso)
  rw [e1.finrank_eq]

  letI : Algebra S K := ((algebraMap (R ⧸ J) K).comp φ.symm.toRingHom).toAlgebra
  have keyeq : ∀ r : R ⧸ J, (algebraMap S K (φ r) : K) = algebraMap (R ⧸ J) K r := fun r => by
    show algebraMap (R ⧸ J) K (φ.symm (φ r)) = _; rw [φ.symm_apply_apply]

  let fwdAH : K ⊗[R ⧸ J] P →+ K ⊗[S] P := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun k => AddMonoidHom.mk' (fun p => k ⊗ₜ[S] p)
        (fun _ _ => tmul_add k _ _))
      (fun _ _ => AddMonoidHom.ext fun _ => add_tmul _ _ _))
    (fun r k p => by

      show (algebraMap (R ⧸ J) K r * k) ⊗ₜ[S] p = k ⊗ₜ[S] ((φ r : S) • p)
      rw [← keyeq r]
      rw [show algebraMap S K (φ r) * k = (φ r : S) • k from (Algebra.smul_def (φ r) k).symm]
      exact smul_tmul (φ r) k p)
  let bwdAH : K ⊗[S] P →+ K ⊗[R ⧸ J] P := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun k => AddMonoidHom.mk' (fun p => k ⊗ₜ[R ⧸ J] p)
        (fun _ _ => tmul_add k _ _))
      (fun _ _ => AddMonoidHom.ext fun _ => add_tmul _ _ _))
    (fun s k p => by

      show (algebraMap S K s * k) ⊗ₜ[R ⧸ J] p = k ⊗ₜ[R ⧸ J] (s • p)
      have hk : algebraMap S K s * k = (φ.symm s : R ⧸ J) • k := by
        rw [Algebra.smul_def]; rfl
      have hp : (s • p : P) = (φ.symm s : R ⧸ J) • p := by
        show s • p = (φ (φ.symm s) : S) • p; rw [φ.apply_symm_apply]
      rw [hk, hp]; exact smul_tmul (φ.symm s) k p)

  let obj67 : K ⊗[R ⧸ J] P ≃+ K ⊗[S] P :=
    { toFun := fwdAH
      invFun := bwdAH
      left_inv := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul k p => simp [fwdAH, bwdAH, liftAddHom_tmul]
        | add x y hx hy => simp only [map_add, hx, hy]
      right_inv := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul k p => simp [fwdAH, bwdAH, liftAddHom_tmul]
        | add x y hx hy => simp only [map_add, hx, hy]
      map_add' := map_add fwdAH }

  have e2 : K ⊗[R ⧸ J] P ≃ₗ[K] K ⊗[S] P := by
    refine AddEquiv.toLinearEquiv obj67 ?_
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul k p =>
        simp only [obj67, fwdAH, AddEquiv.coe_mk, Equiv.coe_fn_mk, smul_tmul', liftAddHom_tmul,
          AddMonoidHom.mk'_apply]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  rw [e2.finrank_eq]
  exact hrk K
end S_Module_finrank_baseChange_eq_of_quotient_squareZero_linearEquiv
end FermatProofs
end
section

universe u

open TensorProduct

set_option autoImplicit false

theorem Module.finrank_baseChange_eq_of_quotient_squareZero_linearEquiv
    {R : Type u} [CommRing R] (J : Ideal R) (hJ : J ^ 2 = ⊥)
    {S : Type u} [CommRing S] (φ : R ⧸ J ≃+* S)
    (P : Type u) [AddCommGroup P] [Module S P]
    (P' : Type u) [AddCommGroup P'] [Module R P'] {n : ℕ}
    (hrk : ∀ (K : Type u) [Field K] [Algebra S K], Module.finrank K (K ⊗[S] P) = n) :
    letI : Module (R ⧸ J) P := Module.compHom P φ.toRingHom
    ((R ⧸ J) ⊗[R] P' ≃ₗ[R ⧸ J] P) →
    ∀ (K : Type u) [Field K] [Algebra R K], Module.finrank K (K ⊗[R] P') = n := by p2m_exact_reverting @_root_.FermatProofs.S_Module_finrank_baseChange_eq_of_quotient_squareZero_linearEquiv.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_of_squareZero_of_twoAffineOpenCover
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 19200000

theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (𝒱 : C.TwoAffineOpenCover)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (ι : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hι : ι.1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (M : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))) :
    ∃ M' : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R B))),
      Nonempty ((M'.pullbackAlong ι).L ≅ M.L) := by
  classical
  have hPL := @Module.Projective.exists_baseChange_quotient_iso_of_squareZero
  have hPIL := @Module.Projective.exists_linearEquiv_lift_of_sq_eq_bot
  have hGI := @Scheme.TwoAffineOpenCover.exists_isInvertible_sectionsOf_equiv_of_projective
  have hCQ := @Scheme.TwoAffineOpenCover.exists_ideal_pullback_cover_ringEquiv_quotient_appLE_of_squareZero
  have hSF := @Scheme.TwoAffineOpenCover.sectionsOf_isInvertible_projective_finite_finrank
  have hN4 := @Scheme.TwoAffineOpenCover.exists_linearEquiv_overlap_quotient_baseChange_of_lift
  have hN5 := @Scheme.TwoAffineOpenCover.nonempty_iso_pullback_baseChangeSnd_of_sectionsOf_lift_appLE_of_overlap_iso
  have hN6 := @RigidifiedLineBundle.nonempty_iso_unit_pullback_rigSection_of_squareZero_of_pullback_iso
  have hN7 := @Module.finrank_baseChange_eq_of_quotient_squareZero_linearEquiv

  let 𝒱B := 𝒱.pullback c B
  let cB := pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
  let 𝒱BI := 𝒱.pullback c (B ⧸ I)
  let cBI := pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))

  obtain ⟨J0, J1, J01, hJ0, hJ1, hJ01, φ0, φ1, φ01, hφρ0, hφρ1, hψ0, hψ1, hψ01⟩ := hCQ 𝒱 c I hI
  obtain ⟨hproj0, hfin0, hrk0, hproj1, hfin1, hrk1, hproj01, hfin01, hrk01⟩ :=
    hSF 𝒱BI cBI M.L M.isInvertible
  haveI := hproj0; haveI := hfin0; haveI := hproj1; haveI := hfin1
  haveI := hproj01; haveI := hfin01
  set A0B := (𝒱B.cover cB).A0
  set A1B := (𝒱B.cover cB).A1
  set A01B := (𝒱B.cover cB).A01
  set P0 := (𝒱BI.sectionsOf cBI M.L).M0
  set P1 := (𝒱BI.sectionsOf cBI M.L).M1

  letI : Module (A0B ⧸ J0) P0 := Module.compHom P0 φ0.toRingHom
  letI : Module (A1B ⧸ J1) P1 := Module.compHom P1 φ1.toRingHom
  haveI : RingHomInvPair (RingEquiv.toRingHom φ0.symm) (RingEquiv.toRingHom φ0) :=
    ⟨RingHom.ext φ0.apply_symm_apply, RingHom.ext φ0.symm_apply_apply⟩
  haveI : RingHomInvPair (RingEquiv.toRingHom φ0) (RingEquiv.toRingHom φ0.symm) :=
    ⟨RingHom.ext φ0.symm_apply_apply, RingHom.ext φ0.apply_symm_apply⟩
  haveI : RingHomInvPair (RingEquiv.toRingHom φ1.symm) (RingEquiv.toRingHom φ1) :=
    ⟨RingHom.ext φ1.apply_symm_apply, RingHom.ext φ1.symm_apply_apply⟩
  haveI : RingHomInvPair (RingEquiv.toRingHom φ1) (RingEquiv.toRingHom φ1.symm) :=
    ⟨RingHom.ext φ1.symm_apply_apply, RingHom.ext φ1.apply_symm_apply⟩
  haveI : Module.Projective (A0B ⧸ J0) P0 := Module.Projective.of_ringEquiv
    ({ __ := AddEquiv.refl P0
       map_smul' := fun r p => by
         change r • p = φ0 (φ0.symm r) • p; rw [φ0.apply_symm_apply] } :
     P0 ≃ₛₗ[RingEquiv.toRingHom φ0.symm] P0)
  haveI : Module.Projective (A1B ⧸ J1) P1 := Module.Projective.of_ringEquiv
    ({ __ := AddEquiv.refl P1
       map_smul' := fun r p => by
         change r • p = φ1 (φ1.symm r) • p; rw [φ1.apply_symm_apply] } :
     P1 ≃ₛₗ[RingEquiv.toRingHom φ1.symm] P1)
  haveI : Module.Finite (A0B ⧸ J0) P0 := by
    obtain ⟨S, hS⟩ := hfin0.1
    exact ⟨⟨S, Submodule.eq_top_iff'.mpr fun p => by
      have hp : p ∈ Submodule.span (𝒱BI.cover cBI).A0 (S : Set P0) := hS ▸ Submodule.mem_top
      induction hp using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have : (r • x : P0) = (φ0.symm r : A0B ⧸ J0) • x := by
          change r • x = φ0 (φ0.symm r) • x; rw [φ0.apply_symm_apply]
        exact this ▸ Submodule.smul_mem _ _ hx⟩⟩
  haveI : Module.Finite (A1B ⧸ J1) P1 := by
    obtain ⟨S, hS⟩ := hfin1.1
    exact ⟨⟨S, Submodule.eq_top_iff'.mpr fun p => by
      have hp : p ∈ Submodule.span (𝒱BI.cover cBI).A1 (S : Set P1) := hS ▸ Submodule.mem_top
      induction hp using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have : (r • x : P1) = (φ1.symm r : A1B ⧸ J1) • x := by
          change r • x = φ1 (φ1.symm r) • x; rw [φ1.apply_symm_apply]
        exact this ▸ Submodule.smul_mem _ _ hx⟩⟩

  obtain ⟨P0', _, _, hproj0', hfin0', ⟨iso0⟩⟩ := hPL (R := A0B) J0 hJ0 P0
  obtain ⟨P1', _, _, hproj1', hfin1', ⟨iso1⟩⟩ := hPL (R := A1B) J1 hJ1 P1
  haveI := hproj0'; haveI := hfin0'; haveI := hproj1'; haveI := hfin1'

  letI : Algebra A0B A01B := (𝒱B.cover cB).ρ0.toRingHom.toAlgebra
  letI : Algebra A1B A01B := (𝒱B.cover cB).ρ1.toRingHom.toAlgebra
  haveI : Module.Projective A01B (A01B ⊗[A0B] P0') := by
    infer_instance
  haveI : Module.Finite A01B (A01B ⊗[A0B] P0') := by
    infer_instance
  haveI : Module.Projective A01B (A01B ⊗[A1B] P1') := by
    infer_instance
  haveI : Module.Finite A01B (A01B ⊗[A1B] P1') := by
    infer_instance

  letI : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI M.L).M01 := Module.compHom _ φ01.toRingHom
  obtain ⟨iso01₀, iso01₁, hiso01₀_r0, hiso01₁_r1⟩ :=
    hN4 c 𝒱 I M.L M.isInvertible J0 J1 J01 φ0 φ1 φ01 hφρ0 hφρ1 P0' P1' iso0 iso1

  let eN4 : (A01B⧸J01) ⊗[A01B] (A01B ⊗[A0B] P0') ≃ₗ[A01B⧸J01] (A01B⧸J01) ⊗[A01B] (A01B ⊗[A1B] P1') :=
    iso01₀.trans iso01₁.symm
  obtain ⟨σ', hσ'compat⟩ := hPIL (R := A01B) J01 hJ01 (A01B ⊗[A0B] P0') (A01B ⊗[A1B] P1') eN4

  have hσ'symm : ∀ (y : A01B ⊗[A1B] P1'),
      (1:A01B⧸J01) ⊗ₜ[A01B] σ'.symm y = eN4.symm ((1:A01B⧸J01) ⊗ₜ[A01B] y) := fun y => by
    refine eN4.injective ?_
    rw [LinearEquiv.apply_symm_apply, ← hσ'compat, LinearEquiv.apply_symm_apply]
  have hiso01_r1 : ∀ (p : P1'),
      iso01₀ ((1:A01B⧸J01) ⊗ₜ[A01B] (σ'.symm ((1:A01B) ⊗ₜ[A1B] p))) =
      (𝒱BI.sectionsOf cBI M.L).r1 (iso1 ((1:A1B⧸J1) ⊗ₜ[A1B] p)) := fun p => by
    rw [hσ'symm, show eN4.symm = iso01₁.trans iso01₀.symm from rfl, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, hiso01₁_r1]

  have hrk0' : ∀ (K : Type u) [Field K] [Algebra A0B K],
      Module.finrank K (K ⊗[A0B] P0') = 1 :=
    hN7 J0 hJ0 φ0 P0 P0' hrk0 iso0
  have hrk1' : ∀ (K : Type u) [Field K] [Algebra A1B K],
      Module.finrank K (K ⊗[A1B] P1') = 1 :=
    hN7 J1 hJ1 φ1 P1 P1' hrk1 iso1
  obtain ⟨L', hL'inv, e0', e1', e01', he0', he1'⟩ :=
    hGI 𝒱B cB P0' P1' hrk0' hrk1' σ'

  have hPullInv : Scheme.Modules.IsInvertible
    ((Scheme.Modules.pullback (baseChangeSnd c ι)).obj L') := by
    first
    | exact hL'inv.pullback (baseChangeSnd c ι)
    | exact Scheme.Modules.IsInvertible.pullback (baseChangeSnd c ι) hL'inv
    | exact hL'inv.pullback _
  obtain ⟨isoL⟩ : Nonempty
    (((Scheme.Modules.pullback (baseChangeSnd c ι)).obj L') ≅ M.L) :=
    hN5 c 𝒱 I ι hι M.L M.isInvertible J0 J1 J01 φ0 φ1 φ01 hφρ0 hφρ1 hψ0 hψ1 hψ01
      P0' P1' iso0 iso1 σ' iso01₀ hiso01₀_r0 hiso01_r1 L' hL'inv e0' e1' e01' he0' he1'

  obtain ⟨rig⟩ : Nonempty
    ((Scheme.Modules.pullback (rigSection c (Spec.map (CommRingCat.ofHom (algebraMap R B))) ε)).obj L'
      ≅ SheafOfModules.unit (Spec (CommRingCat.of B)).ringCatSheaf) :=
    hN6 c ε I hI ι hι M L' hL'inv ⟨isoL⟩

  let M' : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    ⟨L', hL'inv, ⟨rig⟩⟩
  refine ⟨M', ⟨?_⟩⟩
  exact isoL
end S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_of_squareZero_of_twoAffineOpenCover
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem AlgebraicGeometry.RelPicard.RigidifiedLineBundle.exists_of_squareZero_of_twoAffineOpenCover
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (𝒱 : C.TwoAffineOpenCover)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (ι : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hι : ι.1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (M : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))) :
    ∃ M' : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R B))),
      Nonempty ((M'.pullbackAlong ι).L ≅ M.L) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_exists_of_squareZero_of_twoAffineOpenCover.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_smooth_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.SmoothProperCurve

set_option autoImplicit false
set_option maxHeartbeats 6400000

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (D : RelativePic0Candidate R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [LocallyOfFiniteType D.toBase] :
    Smooth D.toBase := by
  obtain ⟨𝔉, -⟩ := h𝔉 1
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of R)) := inferInstance
  haveI hlfp : LocallyOfFinitePresentation D.toBase := inferInstance
  haveI : IsAffine (Spec (CommRingCat.of R)) := inferInstance
  refine HasRingHomProperty.of_source_openCover (P := @Smooth) D.P.affineCover ?_
  intro i
  haveI : IsAffine (D.P.affineCover.X i) := inferInstance
  haveI hlfp_i : LocallyOfFinitePresentation (D.P.affineCover.f i ≫ D.toBase) :=
    MorphismProperty.IsStableUnderComposition.comp_mem _ _ inferInstance hlfp
  set φ := ((D.P.affineCover.f i ≫ D.toBase).appTop).hom with hφ
  letI := φ.toAlgebra
  refine { formallySmooth := ?fsm, finitePresentation := ?fp }
  case fp =>
    exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mp hlfp_i
  case fsm =>
    refine Algebra.FormallySmooth.of_comp_surjective ?_
    intro B _ _ I hI2 ψ

    letI : Algebra R B := RingHom.toAlgebra
      ((algebraMap (Γ(Spec (CommRingCat.of R), ⊤)) B).comp
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
    have hI_nil : I ≤ _root_.nilradical B := fun a ha =>
      ⟨2, by have h2 := Ideal.pow_mem_pow ha 2; rw [hI2] at h2; simpa using h2⟩
    have hι_comp : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R B)) =
        Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    set ι : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
        (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
      ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)), hι_comp⟩ with hι_def

    let x₀ : Spec (CommRingCat.of (B ⧸ I)) ⟶ D.P.affineCover.X i :=
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (D.P.affineCover.X i).isoSpec.inv
    have hx₀_over : (x₀ ≫ D.P.affineCover.f i) ≫ D.toBase =
        Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))) := by
      have hnat : (D.P.affineCover.X i).isoSpec.inv ≫ (D.P.affineCover.f i ≫ D.toBase) =
          Spec.map ((D.P.affineCover.f i ≫ D.toBase).appTop) ≫
            (Spec (CommRingCat.of R)).isoSpec.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact (Scheme.isoSpec_hom_naturality (D.P.affineCover.f i ≫ D.toBase)).symm
      simp only [x₀, Category.assoc]; rw [hnat, ← Category.assoc, ← Spec.map_comp]

      rw [show (Spec (CommRingCat.of R)).isoSpec.inv =
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv from
          Scheme.isoSpec_Spec_inv (CommRingCat.of R), ← Spec.map_comp]
      congr 1

      ext x
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]

      have h1 : ψ.toRingHom (((D.P.affineCover.f i ≫ D.toBase).appTop).hom
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x)) =
          algebraMap (Γ(Spec (CommRingCat.of R), ⊤)) (B ⧸ I)
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x) := by
        rw [← hφ]; exact (ψ.commutes _).symm |>.symm
      rw [h1]
      rfl
    set g₀ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I)))) D.toBase :=
      ⟨x₀ ≫ D.P.affineCover.f i, hx₀_over⟩ with hg₀_def

    set M := h.poincare.pullbackAlong g₀ with hM_def
    have hM_cut : FibrewiseAlgEquivZero M :=
      (algEquivZeroCut c ε).pullback_mem _ _ g₀ _ h.poincare_mem

    obtain ⟨M', hM'_iso⟩ : ∃ M' : RigidifiedLineBundle c ε
          (Spec.map (CommRingCat.ofHom (algebraMap R B))),
        Nonempty ((M'.pullbackAlong ι).L ≅ M.L) :=
      RigidifiedLineBundle.exists_of_squareZero_of_twoAffineOpenCover
        c ε 𝔉.twoAffineOpenCover I hI2 ι rfl M

    have hM'ι_cut : FibrewiseAlgEquivZero (M'.pullbackAlong ι) :=
      hM_cut.congr ⟨hM'_iso.some.symm⟩
    have hM'_cut : FibrewiseAlgEquivZero M' := by

      intro k _ _ s
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (B ⧸ I)),
          s₀ ≫ ι.1 = s := by
        set φk := (Spec.preimage s).hom with hφk'
        have hker : ∀ a ∈ I, φk a = 0 := fun a ha =>
          isNilpotent_iff_eq_zero.mp ((mem_nilradical.mp (hI_nil ha)).map φk)
        refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I φk hker)), ?_⟩
        rw [show ι.1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) from rfl,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk]
        exact Spec.map_preimage s
      subst hs₀
      have hψ' : pullback.snd c _ ≫ ι.1 = baseChangeSnd c ι ≫ pullback.snd c _ := by
        simp only [baseChangeSnd, pullback.lift_snd]
      let e : Limits.pullback (pullback.snd c
            (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))) s₀ ⟶
          Limits.pullback (pullback.snd c
            (Spec.map (CommRingCat.ofHom (algebraMap R B)))) (s₀ ≫ ι.1) :=
        pullback.map _ _ _ _ (baseChangeSnd c ι) (𝟙 _) ι.1 hψ' (by simp)
      have he : e ≫ fibreAt c _ (s₀ ≫ ι.1) = fibreAt c _ s₀ := by
        simp only [e, fibreAt, pullback.lift_snd, Category.comp_id]
      have hfst : e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ baseChangeSnd c ι := by
        simp only [e, pullback.lift_fst]
      have hsnd : e ≫ pullback.snd _ _ = pullback.snd _ _ := by
        simp only [e, pullback.lift_snd, Category.comp_id]
      have hp : IsPullback (baseChangeSnd c ι) (pullback.snd c _) (pullback.snd c _) ι.1 := by
        refine IsPullback.of_right ?_ hψ'.symm (IsPullback.of_hasPullback c _)
        simp only [baseChangeSnd, pullback.lift_fst, Category.comp_id]
        convert IsPullback.of_hasPullback c
          (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I)))) using 2 <;>
          (try exact ι.2)
      have hpaste : IsPullback (pullback.fst _ _ ≫ baseChangeSnd c ι) (pullback.snd _ s₀)
          (pullback.snd c _) (s₀ ≫ ι.1) :=
        (IsPullback.of_hasPullback _ s₀).paste_horiz hp
      haveI : IsIso e := by
        have heq : e = hpaste.isoPullback.hom := by
          apply pullback.hom_ext
          · rw [hfst, IsPullback.isoPullback_hom_fst]
          · rw [hsnd, IsPullback.isoPullback_hom_snd]
        exact heq ▸ inferInstance
      refine IsAlgEquivZero.of_iso ?_
        ((hM'ι_cut k s₀).pullback (inv e) (by rw [IsIso.inv_comp_eq, he]))
      refine (Scheme.Modules.pullbackComp _ _).app _ ≪≫
        (Scheme.Modules.pullbackComp _ _).app M'.L ≪≫
        (Scheme.Modules.pullbackCongr ?_).app M'.L
      rw [Category.assoc, ← hfst, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

    set g' := h.classify _ M' hM'_cut with hg'_def
    have hg'_comp : postComp g' ι = g₀ := by
      apply h.ext_of_iso

      refine ⟨?_⟩
      calc (h.poincare.pullbackAlong (postComp g' ι)).L
          ≅ (Scheme.Modules.pullback (baseChangeSnd c (postComp g' ι))).obj h.poincare.L := Iso.refl _
        _ ≅ (Scheme.Modules.pullback (baseChangeSnd c ι ≫ baseChangeSnd c g')).obj h.poincare.L :=
            (Scheme.Modules.pullbackCongr (baseChangeSnd_comp c g' ι).symm).app _
        _ ≅ (Scheme.Modules.pullback (baseChangeSnd c ι)).obj
              ((Scheme.Modules.pullback (baseChangeSnd c g')).obj h.poincare.L) :=
            ((Scheme.Modules.pullbackComp _ _).app _).symm
        _ ≅ (Scheme.Modules.pullback (baseChangeSnd c ι)).obj M'.L :=
            (Scheme.Modules.pullback _).mapIso (h.classify_spec _ M' hM'_cut).some
        _ ≅ M.L := hM'_iso.some
        _ ≅ (h.poincare.pullbackAlong g₀).L := Iso.refl _

    have hg₀_eq : g₀.1 = ι.1 ≫ g'.1 := by
      have := congrArg Subtype.val hg'_comp; simp only [postComp] at this; exact this.symm
    have hv_check : x₀ ≫ D.P.affineCover.f i =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ g'.1 := by
      have h1 : (↑g₀ : _ ⟶ D.P) = x₀ ≫ D.P.affineCover.f i := by simp [hg₀_def]
      have h2 : (↑ι : _ ⟶ _) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := rfl
      rw [← h1, ← h2]; exact hg₀_eq
    obtain ⟨w', hw'⟩ : ∃ w' : Spec (CommRingCat.of B) ⟶ D.P.affineCover.X i,
        w' ≫ D.P.affineCover.f i = g'.1 := by

      have hsurj : Function.Surjective
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).base := by
        show Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk I))
        exact (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hI_nil).2
      have hrange : Set.range (g'.1 : _ ⟶ D.P).base ⊆
          Set.range (D.P.affineCover.f i).base := by
        rintro y ⟨p, rfl⟩
        obtain ⟨q, rfl⟩ := hsurj p
        refine ⟨x₀.base q, ?_⟩
        have := congrArg (fun f => (Scheme.Hom.toLRSHom f).base q) hv_check
        simpa using this
      exact ⟨IsOpenImmersion.lift (D.P.affineCover.f i) g'.1 hrange,
        IsOpenImmersion.lift_fac (D.P.affineCover.f i) g'.1 hrange⟩

    have hx₀_eq : x₀ = ι.1 ≫ w' := by
      haveI : Mono (D.P.affineCover.f i) := inferInstance
      rw [← cancel_mono (D.P.affineCover.f i)]
      simp only [Category.assoc, hw', ← hg₀_eq, hg₀_def]
    have hw'_over : w' ≫ (D.P.affineCover.f i ≫ D.toBase) =
        Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
      rw [← Category.assoc, hw']; exact g'.2
    refine ⟨⟨(Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.comp w'.appTop.hom, fun r => ?_⟩, ?_⟩
    ·
      show (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom (w'.appTop.hom (φ r)) =
        algebraMap (Γ(Spec (CommRingCat.of R), ⊤)) B r
      have happ : w'.appTop.hom (φ r) =
          (Spec.map (CommRingCat.ofHom (algebraMap R B))).appTop.hom r := by
        have := congrArg (fun f => (Scheme.Hom.appTop f).hom r) hw'_over
        simp [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, ← hφ] at this
        exact this
      rw [happ]
      have hnat2 := congrArg (fun g => g.hom r)
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R B)))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hnat2
      rw [hnat2]
      show ((algebraMap (Γ(Spec (CommRingCat.of R), ⊤)) B).comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
          ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom r) = _
      simp only [RingHom.comp_apply]
      congr 1
      exact congrArg (fun g => CommRingCat.Hom.hom g r)
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id
    ·
      apply AlgHom.ext; intro a
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.coe_mk,
        RingHom.coe_comp, Function.comp_apply]

      have hx₀_app : x₀.appTop.hom a = (ι.1).appTop.hom (w'.appTop.hom a) := by
        have := congrArg (fun f => (Scheme.Hom.appTop f).hom a) hx₀_eq
        simpa [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using this

      have hι_nat := congrArg (fun g => g.hom (w'.appTop.hom a))
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      simp only [hι_def, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hι_nat
      rw [show (↑ι : _ ⟶ _) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) from rfl] at hx₀_app
      rw [← hι_nat, ← hx₀_app]

      simp only [x₀, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      have hnat3 := congrArg (fun g => g.hom
          (((D.P.affineCover.X i).isoSpec.inv.appTop).hom a))
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ.toRingHom))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hnat3
      rw [hnat3]

      have htri : (D.P.affineCover.X i).isoSpec.inv.appTop ≫
          (Scheme.ΓSpecIso (Γ(D.P.affineCover.X i, ⊤))).hom = 𝟙 _ := by
        rw [show (Scheme.ΓSpecIso (Γ(D.P.affineCover.X i, ⊤))).hom =
            (D.P.affineCover.X i).isoSpec.hom.appTop from
            ((D.P.affineCover.X i).toSpecΓ_appTop).symm,
          ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
      have htria : (Scheme.ΓSpecIso (Γ(D.P.affineCover.X i, ⊤))).hom.hom
          (((D.P.affineCover.X i).isoSpec.inv.appTop).hom a) = a := by
        have := congrArg (fun g => CommRingCat.Hom.hom g a) htri
        simpa using this

      change ψ.toRingHom ((Scheme.ΓSpecIso (Γ(D.P.affineCover.X i, ⊤))).hom.hom
        (((D.P.affineCover.X i).isoSpec.inv.appTop).hom a)) = ψ a
      rw [htria]; rfl
end S_AlgebraicGeometry_RelPicard_smooth_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.SmoothProperCurve

theorem AlgebraicGeometry.RelPicard.smooth_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (D : RelativePic0Candidate R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [LocallyOfFiniteType D.toBase] :
    Smooth D.toBase := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_smooth_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData.solution
end
