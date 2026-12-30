import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.DoubleComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.DoubleComplex.TotalCohomologyOfTranspose
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.DoubleComplex.VanishingOfExactColumns
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CechBicomplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawTranslation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.BoundedCochainTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.FinrankIsoPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DoubleComplexProductCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FibreProductAffineSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.CechStripRankEqualsStalkLengths
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.RegularLocalRingDomain
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.CechCohomology.JacobianAffineCoverCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.EulerCharacteristicLength
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.CechFreeComplexSeesaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.CechStalkCohomologyAnnihilated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegular
section
namespace FermatProofs.S_LinearMap_finite_and_sum_finrank_eq_of_exact_of_exact_of_exact

set_option autoImplicit false

universe u

theorem solution
    {k : Type u} [Field k] (A B Q : ℕ → Type u)
    [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module k (Q n)]
    (f : ∀ n, A n →ₗ[k] B n) (g : ∀ n, B n →ₗ[k] Q n) (δ : ∀ n, Q n →ₗ[k] A (n + 1))
    (hfg : ∀ n, LinearMap.range (f n) = LinearMap.ker (g n))
    (hgδ : ∀ n, LinearMap.range (g n) = LinearMap.ker (δ n))
    (hδf : ∀ n, LinearMap.range (δ n) = LinearMap.ker (f (n + 1)))
    (hA : ∀ n, Module.Finite k (A n)) (hQ : ∀ n, Module.Finite k (Q n))
    (M : ℕ) (hf0 : Function.Injective (f 0)) (hfM : Function.Injective (f M)) :
    (∀ n, Module.Finite k (B n)) ∧
      ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (Module.finrank k (B n) : ℤ) =
        ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (Module.finrank k (A n) : ℤ) +
          ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (Module.finrank k (Q n) : ℤ) := by

  have hB : ∀ n, Module.Finite k (B n) := by
    intro n
    haveI := hA n
    haveI := hQ n
    rw [Module.finite_def]
    apply Submodule.fg_of_fg_map_of_fg_inf_ker (g n)
    · rw [Submodule.map_top]
      exact IsNoetherian.noetherian _
    · rw [top_inf_eq, ← hfg n, LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map _
  refine ⟨hB, ?_⟩

  have key : ∀ n, (Module.finrank k (A n) : ℤ) - Module.finrank k (B n) + Module.finrank k (Q n)
      = Module.finrank k (LinearMap.ker (f n)) + Module.finrank k (LinearMap.ker (f (n + 1))) := by
    intro n
    haveI := hA n
    haveI := hQ n
    haveI := hB n
    haveI := hA (n + 1)
    have h1 := LinearMap.finrank_range_add_finrank_ker (f n)
    have h2 := LinearMap.finrank_range_add_finrank_ker (g n)
    have h3 := LinearMap.finrank_range_add_finrank_ker (δ n)
    rw [← hfg n] at h2
    rw [← hgδ n] at h3
    have h4 : Module.finrank k (LinearMap.range (δ n)) = Module.finrank k (LinearMap.ker (f (n + 1))) := by
      rw [hδf n]
    omega

  have tel : ∀ L : ℕ, ∑ n ∈ Finset.range L,
      (-1 : ℤ) ^ n * ((Module.finrank k (A n) : ℤ) - Module.finrank k (B n) + Module.finrank k (Q n)) =
      (Module.finrank k (LinearMap.ker (f 0)) : ℤ) - (-1 : ℤ) ^ L * Module.finrank k (LinearMap.ker (f L)) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih => rw [Finset.sum_range_succ, ih, key L, pow_succ]; ring
  have hk0 : Module.finrank k (LinearMap.ker (f 0)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hf0, finrank_bot]
  have hkM : Module.finrank k (LinearMap.ker (f M)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hfM, finrank_bot]
  have h := tel M
  rw [hk0, hkM] at h
  simp only [Nat.cast_zero, mul_zero, sub_zero] at h
  have e : ∀ n, (-1 : ℤ) ^ n * (Module.finrank k (B n) : ℤ) =
      ((-1 : ℤ) ^ n * (Module.finrank k (A n) : ℤ) + (-1 : ℤ) ^ n * (Module.finrank k (Q n) : ℤ)) -
        (-1 : ℤ) ^ n * ((Module.finrank k (A n) : ℤ) - Module.finrank k (B n) + Module.finrank k (Q n)) := by
    intro n; ring
  rw [Finset.sum_congr rfl (fun n _ => e n), Finset.sum_sub_distrib, Finset.sum_add_distrib, h, sub_zero]
end S_LinearMap_finite_and_sum_finrank_eq_of_exact_of_exact_of_exact
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem LinearMap.finite_and_sum_finrank_eq_of_exact_of_exact_of_exact
    {k : Type u} [Field k] (A B Q : ℕ → Type u)
    [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module k (Q n)]
    (f : ∀ n, A n →ₗ[k] B n) (g : ∀ n, B n →ₗ[k] Q n) (δ : ∀ n, Q n →ₗ[k] A (n + 1))
    (hfg : ∀ n, LinearMap.range (f n) = LinearMap.ker (g n))
    (hgδ : ∀ n, LinearMap.range (g n) = LinearMap.ker (δ n))
    (hδf : ∀ n, LinearMap.range (δ n) = LinearMap.ker (f (n + 1)))
    (hA : ∀ n, Module.Finite k (A n)) (hQ : ∀ n, Module.Finite k (Q n))
    (M : ℕ) (hf0 : Function.Injective (f 0)) (hfM : Function.Injective (f M)) :
    (∀ n, Module.Finite k (B n)) ∧
      ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (Module.finrank k (B n) : ℤ) =
        ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (Module.finrank k (A n) : ℤ) +
          ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (Module.finrank k (Q n) : ℤ) := by p2m_exact_reverting @_root_.FermatProofs.S_LinearMap_finite_and_sum_finrank_eq_of_exact_of_exact_of_exact.solution
end
section
namespace FermatProofs.S_DoubleComplex_finite_HTot_and_sum_finrank_HTot_eq_sub_of_rowShift

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

open CategoryTheory

namespace ChiColumns

open DoubleComplex

variable {k : Type u} [Field k]

private def _root_.ChiColumns.up (D : Bounded k) : Bounded k where
  C p q := D.C p (q + 1)
  dH p q := D.dH p (q + 1)
  dV p q := D.dV p (q + 1)
  horizontalDifferential_sq p q := D.horizontalDifferential_sq p (q + 1)
  verticalDifferential_sq p q := D.verticalDifferential_sq p (q + 1)
  dHV_comm p q := D.dHV_comm p (q + 1)
  N := D.N
  hBound p q h := D.hBound p (q + 1) (h.imp id Nat.le_succ_of_le)

p2m_export "ChiColumns" "up"
variable (D : Bounded k)

def iotaComp {n : ℕ} (i : Diag (n + 1)) : Tot (up D) n →ₗ[k] D.C i.1.1 i.1.2 :=
  match i with
  | ⟨(_, 0), _⟩ => 0
  | ⟨(p, q' + 1), h⟩ =>
      LinearMap.proj (R := k) (φ := fun j : Diag n => (up D).C j.1.1 j.1.2) ⟨(p, q'), by omega⟩

def iota (n : ℕ) : Tot (up D) n →ₗ[k] Tot D (n + 1) :=
  LinearMap.pi fun i => iotaComp D i

theorem iota_apply_zero {n p : ℕ} (h : p + 0 = n + 1) (c : Tot (up D) n) :
    iota D n c ⟨(p, 0), h⟩ = 0 := by
  simp only [iota, LinearMap.pi_apply, iotaComp, LinearMap.zero_apply]

theorem iota_apply_succ {n p q' : ℕ} (h : p + (q' + 1) = n + 1) (c : Tot (up D) n) :
    iota D n c ⟨(p, q' + 1), h⟩ = c ⟨(p, q'), by omega⟩ := by
  simp only [iota, LinearMap.pi_apply, iotaComp]; rfl

def bottomRowProj (n : ℕ) : Tot D n →ₗ[k] D.C n 0 :=
  LinearMap.proj (R := k) (φ := fun j : Diag n => D.C j.1.1 j.1.2) ⟨(n, 0), by omega⟩

theorem bottomRowProj_apply {n : ℕ} (c : Tot D n) : bottomRowProj D n c = c ⟨(n, 0), by omega⟩ := rfl

theorem dTot_iota (n : ℕ) (c : Tot (up D) n) :
    dTot D (n + 1) (iota D n c) = iota D (n + 1) (dTot (up D) n c) := by
  funext i
  obtain ⟨⟨p, q⟩, h⟩ := i
  cases q with
  | zero =>

    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [iota_apply_zero, dTot_apply_succ_zero, iota_apply_zero, map_zero]
  | succ q' =>
    cases p with
    | zero =>
      obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
      rw [dTot_apply_zero_succ, iota_apply_succ, iota_apply_succ, dTot_apply_zero_succ]
      rfl
    | succ p' =>
      rw [dTot_apply_succ_succ, iota_apply_succ, iota_apply_succ]
      cases q' with
      | zero =>
        rw [iota_apply_zero, dTot_apply_succ_zero, map_zero, smul_zero, add_zero]
        rfl
      | succ q'' =>
        rw [iota_apply_succ, dTot_apply_succ_succ]
        rfl

theorem bottomRowProj_dTot (n : ℕ) (c : Tot D n) :
    bottomRowProj D (n + 1) (dTot D n c) = D.dH n 0 (bottomRowProj D n c) := by
  rw [bottomRowProj_apply, bottomRowProj_apply, dTot_apply_succ_zero]

theorem bottomRowProj_iota (n : ℕ) (c : Tot (up D) n) : bottomRowProj D (n + 1) (iota D n c) = 0 := by
  rw [bottomRowProj_apply, iota_apply_zero]

theorem iota_injective (n : ℕ) : Function.Injective (iota D n) := by
  intro c c' h
  funext i
  obtain ⟨⟨p, q⟩, hi⟩ := i
  have := congrFun h ⟨(p, q + 1), by omega⟩
  rwa [iota_apply_succ, iota_apply_succ] at this

theorem bottomRowProj_surjective (n : ℕ) : Function.Surjective (bottomRowProj D n) := by
  classical
  intro x
  refine ⟨Pi.single (⟨(n, 0), by omega⟩ : Diag n) x, ?_⟩
  rw [bottomRowProj_apply, Pi.single_eq_same]

theorem ker_bottomRowProj_succ (n : ℕ) : LinearMap.ker (bottomRowProj D (n + 1)) = LinearMap.range (iota D n) := by
  apply le_antisymm
  · intro b hb
    rw [LinearMap.mem_ker, bottomRowProj_apply] at hb
    refine ⟨fun j => b ⟨(j.1.1, j.1.2 + 1), by have := j.2; omega⟩, ?_⟩
    funext i
    obtain ⟨⟨p, q⟩, hi⟩ := i
    cases q with
    | zero =>
      obtain rfl : p = n + 1 := by omega
      rw [iota_apply_zero]
      exact hb.symm
    | succ q' =>
      rw [iota_apply_succ]
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker, bottomRowProj_iota]

theorem bottomRowProj_zero_injective : Function.Injective (bottomRowProj D 0) := by
  intro c c' h
  funext i
  obtain ⟨⟨p, q⟩, hi⟩ := i
  obtain rfl : p = 0 := by omega
  obtain rfl : q = 0 := by omega
  rw [bottomRowProj_apply, bottomRowProj_apply] at h
  exact h

section Bridge

variable (K : CochainComplex (ModuleCat.{u} k) ℕ)

theorem homology_equiv (i j l : ℕ) (hi : (ComplexShape.up ℕ).prev j = i) (hl : (ComplexShape.up ℕ).next j = l) :
    Nonempty ((K.homology j) ≃ₗ[k]
      (LinearMap.ker (K.d j l).hom ⧸ (LinearMap.range (K.d i j).hom).comap (LinearMap.ker (K.d j l).hom).subtype)) := by
  let e1 := (K.homologyIsoSc' i j l hi hl).toLinearEquiv
  let e2 := (K.sc' i j l).moduleCatHomologyIso.toLinearEquiv
  refine ⟨(e1.trans e2).trans (Submodule.quotEquivOfEq _ _ ?_)⟩
  change LinearMap.range ((K.sc' i j l).moduleCatToCycles) = _
  rw [ShortComplex.moduleCatToCycles, LinearMap.range_codRestrict]
  rfl

end Bridge

theorem quot_equiv_of_eq {M N P : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] {a a' : M →ₗ[k] N} {b b' : N →ₗ[k] P} (ha : a = a') (hb : b = b') :
    Nonempty ((LinearMap.ker b ⧸ (LinearMap.range a).comap (LinearMap.ker b).subtype) ≃ₗ[k]
      (LinearMap.ker b' ⧸ (LinearMap.range a').comap (LinearMap.ker b').subtype)) := by
  subst ha; subst hb; exact ⟨LinearEquiv.refl k _⟩

theorem quot_equiv_bot_of_eq {M N P : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] {a : M →ₗ[k] N} (ha : a = 0) {b b' : N →ₗ[k] P} (hb : b = b') :
    Nonempty ((LinearMap.ker b ⧸ (LinearMap.range a).comap (LinearMap.ker b).subtype) ≃ₗ[k]
      (LinearMap.ker b' ⧸ (⊥ : Submodule k (LinearMap.ker b')))) := by
  subst ha; subst hb
  refine ⟨Submodule.quotEquivOfEq _ _ ?_⟩
  rw [LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]

noncomputable abbrev Bcx : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of k (Tot D n)) (fun n => ModuleCat.ofHom (dTot D n))
    (fun n => ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, dTot_comp_dTot]; rfl))

noncomputable abbrev Qcx : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of k (D.C n 0)) (fun n => ModuleCat.ofHom (D.dH n 0))
    (fun n => ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, D.horizontalDifferential_sq]; rfl))

def AX : ℕ → ModuleCat.{u} k
  | 0 => ModuleCat.of k PUnit.{u + 1}
  | n + 1 => ModuleCat.of k (Tot (up D) n)

noncomputable def Ad : ∀ n : ℕ, AX D n ⟶ AX D (n + 1)
  | 0 => 0
  | n + 1 => ModuleCat.ofHom (dTot (up D) n)

theorem Ad_sq : ∀ n : ℕ, Ad D n ≫ Ad D (n + 1) = 0
  | 0 => by simp [Ad]
  | n + 1 => by
      show (ModuleCat.ofHom (dTot (up D) n) ≫ ModuleCat.ofHom (dTot (up D) (n + 1)) :
        ModuleCat.of k (Tot (up D) n) ⟶ ModuleCat.of k (Tot (up D) (n + 1 + 1))) = 0
      exact ModuleCat.hom_ext (by
        rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, dTot_comp_dTot]; rfl)

noncomputable abbrev Acx : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (AX D) (Ad D) (Ad_sq D)

theorem Bcx_d (n : ℕ) : (Bcx D).d n (n + 1) = ModuleCat.ofHom (dTot D n) :=
  CochainComplex.of_d (fun n => ModuleCat.of k (Tot D n)) (fun n => ModuleCat.ofHom (dTot D n)) n

theorem Qcx_d (n : ℕ) : (Qcx D).d n (n + 1) = ModuleCat.ofHom (D.dH n 0) :=
  CochainComplex.of_d (fun n => ModuleCat.of k (D.C n 0)) (fun n => ModuleCat.ofHom (D.dH n 0)) n

theorem Acx_d (n : ℕ) : (Acx D).d n (n + 1) = Ad D n :=
  CochainComplex.of_d _ _ n

theorem Acx_d_zero : (Acx D).d 0 1 = 0 := Acx_d D 0

theorem Acx_d_succ (n : ℕ) : (Acx D).d (n + 1) (n + 1 + 1) = ModuleCat.ofHom (dTot (up D) n) :=
  Acx_d D (n + 1)

noncomputable def iotaF : ∀ n : ℕ, (Acx D).X n ⟶ (Bcx D).X n
  | 0 => 0
  | n + 1 => ModuleCat.ofHom (iota D n)

noncomputable def iotaHom : Acx D ⟶ Bcx D :=
  CochainComplex.ofHom (iotaF D) (fun n => by
    cases n with
    | zero =>
      rw [Acx_d]
      simp [iotaF, Ad]
    | succ n =>
      rw [Bcx_d, Acx_d_succ]
      show (ModuleCat.ofHom (iota D n) ≫ ModuleCat.ofHom (dTot D (n + 1)) :
          ModuleCat.of k (Tot (up D) n) ⟶ ModuleCat.of k (Tot D (n + 1 + 1))) =
        ModuleCat.ofHom (dTot (up D) n) ≫ ModuleCat.ofHom (iota D (n + 1))
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
      apply LinearMap.ext
      intro c
      exact dTot_iota D n c)

noncomputable def projHom : Bcx D ⟶ Qcx D :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (bottomRowProj D n)) (fun n => by
    rw [Bcx_d, Qcx_d]
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    apply LinearMap.ext
    intro c
    exact (bottomRowProj_dTot D n c).symm)

noncomputable def SES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk (iotaHom D) (projHom D) (by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => simp [iotaHom, iotaF]
    | succ n =>
      simp only [HomologicalComplex.comp_f, iotaHom, projHom, iotaF, HomologicalComplex.zero_f]
      show (ModuleCat.ofHom (iota D n) ≫ ModuleCat.ofHom (bottomRowProj D (n + 1)) :
          ModuleCat.of k (Tot (up D) n) ⟶ ModuleCat.of k (D.C (n + 1) 0)) = 0
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero]
      apply LinearMap.ext
      intro c
      exact bottomRowProj_iota D n c)

theorem SES_shortExact : (SES D).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  cases n with
  | zero =>
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · apply ShortComplex.Exact.moduleCat_of_range_eq_ker
      change LinearMap.range (0 : (AX D 0) →ₗ[k] Tot D 0) = LinearMap.ker (bottomRowProj D 0)
      rw [LinearMap.range_zero, eq_comm, LinearMap.ker_eq_bot]
      exact bottomRowProj_zero_injective D
    · change Mono (0 : (Acx D).X 0 ⟶ (Bcx D).X 0)
      haveI : Subsingleton ((Acx D).X 0) := by
        change Subsingleton PUnit
        infer_instance
      exact (ModuleCat.mono_iff_injective _).mpr (fun a b _ => Subsingleton.elim a b)
    · exact (ModuleCat.epi_iff_surjective _).mpr (bottomRowProj_surjective D 0)
  | succ n =>
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · apply ShortComplex.Exact.moduleCat_of_range_eq_ker
      exact (ker_bottomRowProj_succ D n).symm
    · exact (ModuleCat.mono_iff_injective _).mpr (iota_injective D n)
    · exact (ModuleCat.epi_iff_surjective _).mpr (bottomRowProj_surjective D (n + 1))

theorem EB (n : ℕ) : Nonempty ((Bcx D).homology n ≃ₗ[k] TotalComplexCohomology D n) := by
  cases n with
  | zero =>
    obtain ⟨e⟩ := homology_equiv (Bcx D) 0 0 (0 + 1) (by simp) (by simp)
    have h0 : ((Bcx D).d 0 0).hom = (0 : Tot D 0 →ₗ[k] Tot D 0) := by
      rw [HomologicalComplex.shape _ _ _ (by simp)]; rfl
    have h1 : ((Bcx D).d 0 (0 + 1)).hom = dTot D 0 := by rw [Bcx_d]; rfl
    obtain ⟨e'⟩ := quot_equiv_bot_of_eq h0 h1
    exact ⟨e.trans e'⟩
  | succ n =>
    obtain ⟨e⟩ := homology_equiv (Bcx D) n (n + 1) (n + 1 + 1) (by simp) (by simp)
    have h0 : ((Bcx D).d n (n + 1)).hom = dTot D n := by rw [Bcx_d]; rfl
    have h1 : ((Bcx D).d (n + 1) (n + 1 + 1)).hom = dTot D (n + 1) := by rw [Bcx_d]; rfl
    obtain ⟨e'⟩ := quot_equiv_of_eq h0 h1
    exact ⟨e.trans e'⟩

theorem EQ (n : ℕ) : Nonempty ((Qcx D).homology n ≃ₗ[k] colH (transpose D) 0 n) := by
  cases n with
  | zero =>
    obtain ⟨e⟩ := homology_equiv (Qcx D) 0 0 (0 + 1) (by simp) (by simp)
    have h0 : ((Qcx D).d 0 0).hom = (0 : D.C 0 0 →ₗ[k] D.C 0 0) := by
      rw [HomologicalComplex.shape _ _ _ (by simp)]; rfl
    have h1 : ((Qcx D).d 0 (0 + 1)).hom = D.dH 0 0 := by rw [Qcx_d]; rfl
    obtain ⟨e'⟩ := quot_equiv_bot_of_eq h0 h1
    exact ⟨e.trans e'⟩
  | succ n =>
    obtain ⟨e⟩ := homology_equiv (Qcx D) n (n + 1) (n + 1 + 1) (by simp) (by simp)
    have h0 : ((Qcx D).d n (n + 1)).hom = D.dH n 0 := by rw [Qcx_d]; rfl
    have h1 : ((Qcx D).d (n + 1) (n + 1 + 1)).hom = D.dH (n + 1) 0 := by rw [Qcx_d]; rfl
    obtain ⟨e'⟩ := quot_equiv_of_eq h0 h1
    exact ⟨e.trans e'⟩

theorem EA (n : ℕ) : Nonempty ((Acx D).homology (n + 1) ≃ₗ[k] TotalComplexCohomology (up D) n) := by
  cases n with
  | zero =>
    obtain ⟨e⟩ := homology_equiv (Acx D) 0 (0 + 1) (0 + 1 + 1) (by simp) (by simp)
    have h0 : ((Acx D).d 0 (0 + 1)).hom = (0 : (AX D 0) →ₗ[k] Tot (up D) 0) := by
      rw [Acx_d]; rfl
    have h1 : ((Acx D).d (0 + 1) (0 + 1 + 1)).hom = dTot (up D) 0 := by rw [Acx_d_succ]; rfl
    obtain ⟨e'⟩ := quot_equiv_bot_of_eq h0 h1
    exact ⟨e.trans e'⟩
  | succ n =>
    obtain ⟨e⟩ := homology_equiv (Acx D) (n + 1) (n + 1 + 1) (n + 1 + 1 + 1) (by simp) (by simp)
    have h0 : ((Acx D).d (n + 1) (n + 1 + 1)).hom = dTot (up D) n := by rw [Acx_d_succ]; rfl
    have h1 : ((Acx D).d (n + 1 + 1) (n + 1 + 1 + 1)).hom = dTot (up D) (n + 1) := by rw [Acx_d_succ]; rfl
    obtain ⟨e'⟩ := quot_equiv_of_eq h0 h1
    exact ⟨e.trans e'⟩

theorem A0_subsingleton : Subsingleton ((Acx D).homology 0) := by
  obtain ⟨e⟩ := homology_equiv (Acx D) 0 0 (0 + 1) (by simp) (by simp)
  haveI : Subsingleton ((Acx D).X 0) := by
    change Subsingleton PUnit
    infer_instance
  exact e.toEquiv.subsingleton

theorem subsingleton_HTot_of_forall (X : Bounded k) (m : ℕ)
    (h : ∀ p q : ℕ, p + q = m → Subsingleton (X.C p q)) : Subsingleton (TotalComplexCohomology X m) := by
  haveI : ∀ i : Diag m, Subsingleton (X.C i.1.1 i.1.2) := fun i => h _ _ i.2
  haveI : Subsingleton (Tot X m) := inferInstance
  infer_instance

theorem subsingleton_HTot_up_top : Subsingleton (TotalComplexCohomology (up D) (2 * D.N - 1)) := by
  apply subsingleton_HTot_of_forall
  intro p q hpq
  change Subsingleton (D.C p (q + 1))
  exact D.hBound p (q + 1) (by omega)

theorem subsingleton_colH_transpose_of_subsingleton (X : Bounded k) (q p : ℕ) (h : Subsingleton (X.C p q)) :
    Subsingleton (colH (transpose X) q p) := by
  haveI : Subsingleton ((transpose X).C q p) := h
  infer_instance

theorem rowPeel
    (hup : ∀ n : ℕ, Module.Finite k (TotalComplexCohomology (up D) n))
    (hrow : ∀ p : ℕ, Module.Finite k (colH (transpose D) 0 p)) :
    (∀ n : ℕ, Module.Finite k (TotalComplexCohomology D n)) ∧
      ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (TotalComplexCohomology D n) : ℤ) =
        ∑ p ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ p * (Module.finrank k (colH (transpose D) 0 p) : ℤ) -
          ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (TotalComplexCohomology (up D) n) : ℤ) := by
  classical
  have hS := SES_shortExact D

  let A : ℕ → Type u := fun n => (Acx D).homology n
  let B : ℕ → Type u := fun n => (Bcx D).homology n
  let Q : ℕ → Type u := fun n => (Qcx D).homology n
  let f : ∀ n, A n →ₗ[k] B n := fun n => (HomologicalComplex.homologyMap (SES D).f n).hom
  let g : ∀ n, B n →ₗ[k] Q n := fun n => (HomologicalComplex.homologyMap (SES D).g n).hom
  let δ : ∀ n, Q n →ₗ[k] A (n + 1) := fun n => (hS.δ n (n + 1) rfl).hom
  have hfg : ∀ n, LinearMap.range (f n) = LinearMap.ker (g n) := fun n =>
    (hS.homology_exact₂ n).moduleCat_range_eq_ker
  have hgδ : ∀ n, LinearMap.range (g n) = LinearMap.ker (δ n) := fun n =>
    (hS.homology_exact₃ n (n + 1) rfl).moduleCat_range_eq_ker
  have hδf : ∀ n, LinearMap.range (δ n) = LinearMap.ker (f (n + 1)) := fun n =>
    (hS.homology_exact₁ n (n + 1) rfl).moduleCat_range_eq_ker

  have hA0 : Subsingleton (A 0) := A0_subsingleton D
  have hA : ∀ n, Module.Finite k (A n) := by
    intro n
    cases n with
    | zero => haveI := hA0; infer_instance
    | succ n =>
      obtain ⟨e⟩ := EA D n
      haveI := hup n
      exact Module.Finite.equiv e.symm
  have hQ : ∀ n, Module.Finite k (Q n) := by
    intro n
    obtain ⟨e⟩ := EQ D n
    haveI := hrow n
    exact Module.Finite.equiv e.symm
  have hf0 : Function.Injective (f 0) := fun a b _ => by haveI := hA0; exact Subsingleton.elim a b

  have hAtop : Subsingleton (A (2 * D.N)) := by
    rcases Nat.eq_zero_or_pos D.N with hN | hN
    · have : 2 * D.N = 0 := by omega
      rw [this]; exact hA0
    · obtain ⟨m, hm⟩ : ∃ m, 2 * D.N = m + 1 := ⟨2 * D.N - 1, by omega⟩
      rw [hm]
      obtain ⟨e⟩ := EA D m
      haveI : Subsingleton (TotalComplexCohomology (up D) m) := by
        have := subsingleton_HTot_up_top D
        rwa [show 2 * D.N - 1 = m by omega] at this
      exact e.toEquiv.subsingleton
  have hfM : Function.Injective (f (2 * D.N)) := fun a b _ => by
    haveI := hAtop; exact Subsingleton.elim a b
  obtain ⟨hB, hsum⟩ := LinearMap.finite_and_sum_finrank_eq_of_exact_of_exact_of_exact A B Q f g δ
    hfg hgδ hδf hA hQ (2 * D.N) hf0 hfM

  have finB : ∀ n, Module.Finite k (TotalComplexCohomology D n) := fun n => by
    obtain ⟨e⟩ := EB D n
    haveI := hB n
    exact Module.Finite.equiv e
  have dB : ∀ n, (Module.finrank k (B n) : ℤ) = Module.finrank k (TotalComplexCohomology D n) := fun n => by
    obtain ⟨e⟩ := EB D n; rw [e.finrank_eq]
  have dQ : ∀ n, (Module.finrank k (Q n) : ℤ) = Module.finrank k (colH (transpose D) 0 n) := fun n => by
    obtain ⟨e⟩ := EQ D n; rw [e.finrank_eq]
  have dA0 : (Module.finrank k (A 0) : ℤ) = 0 := by
    haveI := hA0; rw [Module.finrank_zero_of_subsingleton]; rfl
  have dA : ∀ n, (Module.finrank k (A (n + 1)) : ℤ) = Module.finrank k (TotalComplexCohomology (up D) n) := fun n => by
    obtain ⟨e⟩ := EA D n; rw [e.finrank_eq]
  refine ⟨finB, ?_⟩
  have sB : ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (B n) : ℤ) =
      ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (TotalComplexCohomology D n) : ℤ) :=
    Finset.sum_congr rfl (fun n _ => by rw [dB n])
  have sQ : ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (Q n) : ℤ) =
      ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (colH (transpose D) 0 n) : ℤ) :=
    Finset.sum_congr rfl (fun n _ => by rw [dQ n])
  rw [sB, sQ] at hsum
  rcases Nat.eq_zero_or_pos D.N with hN | hN
  · simp [hN]
  · obtain ⟨m, hm⟩ : ∃ m, 2 * D.N = m + 1 := ⟨2 * D.N - 1, by omega⟩
    have htop : (Module.finrank k (TotalComplexCohomology (up D) m) : ℤ) = 0 := by
      haveI : Subsingleton (TotalComplexCohomology (up D) m) := by
        have := subsingleton_HTot_up_top D
        rwa [show 2 * D.N - 1 = m by omega] at this
      rw [Module.finrank_zero_of_subsingleton]; rfl
    have sA : ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (A n) : ℤ) =
        -∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (TotalComplexCohomology (up D) n) : ℤ) := by
      rw [hm, Finset.sum_range_succ', Finset.sum_range_succ, htop, dA0]
      simp only [mul_zero, add_zero, dA]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [sA] at hsum
    rw [hsum]
    ring

end ChiColumns

theorem solution
    {k : Type u} [Field k] (D : DoubleComplex.Bounded k)
    (hup : ∀ n : ℕ, Module.Finite k (DoubleComplex.TotalComplexCohomology
        ({ C := fun p q => D.C p (q + 1), dH := fun p q => D.dH p (q + 1), dV := fun p q => D.dV p (q + 1),
                horizontalDifferential_sq := fun p q => D.horizontalDifferential_sq p (q + 1), verticalDifferential_sq := fun p q => D.verticalDifferential_sq p (q + 1),
                dHV_comm := fun p q => D.dHV_comm p (q + 1), N := D.N,
                hBound := fun p q h => D.hBound p (q + 1) (h.imp id Nat.le_succ_of_le) } : DoubleComplex.Bounded k) n))
    (hrow : ∀ p : ℕ, Module.Finite k (DoubleComplex.colH (DoubleComplex.transpose D) 0 p)) :
    (∀ n : ℕ, Module.Finite k (DoubleComplex.TotalComplexCohomology D n)) ∧
      ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (DoubleComplex.TotalComplexCohomology D n) : ℤ) =
        ∑ p ∈ Finset.range (2 * D.N),
            (-1 : ℤ) ^ p * (Module.finrank k (DoubleComplex.colH (DoubleComplex.transpose D) 0 p) : ℤ) -
          ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (DoubleComplex.TotalComplexCohomology
            ({ C := fun p q => D.C p (q + 1), dH := fun p q => D.dH p (q + 1), dV := fun p q => D.dV p (q + 1),
                horizontalDifferential_sq := fun p q => D.horizontalDifferential_sq p (q + 1), verticalDifferential_sq := fun p q => D.verticalDifferential_sq p (q + 1),
                dHV_comm := fun p q => D.dHV_comm p (q + 1), N := D.N,
                hBound := fun p q h => D.hBound p (q + 1) (h.imp id Nat.le_succ_of_le) } : DoubleComplex.Bounded k) n) : ℤ) :=
  ChiColumns.rowPeel D hup hrow
end S_DoubleComplex_finite_HTot_and_sum_finrank_HTot_eq_sub_of_rowShift
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem DoubleComplex.finite_HTot_and_sum_finrank_HTot_eq_sub_of_rowShift
    {k : Type u} [Field k] (D : DoubleComplex.Bounded k)
    (hup : ∀ n : ℕ, Module.Finite k (DoubleComplex.TotalComplexCohomology
        ({ C := fun p q => D.C p (q + 1), dH := fun p q => D.dH p (q + 1), dV := fun p q => D.dV p (q + 1),
                horizontalDifferential_sq := fun p q => D.horizontalDifferential_sq p (q + 1), verticalDifferential_sq := fun p q => D.verticalDifferential_sq p (q + 1),
                dHV_comm := fun p q => D.dHV_comm p (q + 1), N := D.N,
                hBound := fun p q h => D.hBound p (q + 1) (h.imp id Nat.le_succ_of_le) } : DoubleComplex.Bounded k) n))
    (hrow : ∀ p : ℕ, Module.Finite k (DoubleComplex.colH (DoubleComplex.transpose D) 0 p)) :
    (∀ n : ℕ, Module.Finite k (DoubleComplex.TotalComplexCohomology D n)) ∧
      ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (DoubleComplex.TotalComplexCohomology D n) : ℤ) =
        ∑ p ∈ Finset.range (2 * D.N),
            (-1 : ℤ) ^ p * (Module.finrank k (DoubleComplex.colH (DoubleComplex.transpose D) 0 p) : ℤ) -
          ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (DoubleComplex.TotalComplexCohomology
            ({ C := fun p q => D.C p (q + 1), dH := fun p q => D.dH p (q + 1), dV := fun p q => D.dV p (q + 1),
                horizontalDifferential_sq := fun p q => D.horizontalDifferential_sq p (q + 1), verticalDifferential_sq := fun p q => D.verticalDifferential_sq p (q + 1),
                dHV_comm := fun p q => D.dHV_comm p (q + 1), N := D.N,
                hBound := fun p q h => D.hBound p (q + 1) (h.imp id Nat.le_succ_of_le) } : DoubleComplex.Bounded k) n) : ℤ) := by p2m_exact_reverting @_root_.FermatProofs.S_DoubleComplex_finite_HTot_and_sum_finrank_HTot_eq_sub_of_rowShift.solution
end
section
namespace FermatProofs.S_DoubleComplex_finite_HTot_and_sum_finrank_HTot_eq_sum_finrank_colH

set_option autoImplicit false

universe u

namespace ChiCol

open DoubleComplex

variable {k : Type u} [Field k]

def up (D : Bounded k) : Bounded k :=
  { C := fun p q => D.C p (q + 1), dH := fun p q => D.dH p (q + 1), dV := fun p q => D.dV p (q + 1),
    horizontalDifferential_sq := fun p q => D.horizontalDifferential_sq p (q + 1), verticalDifferential_sq := fun p q => D.verticalDifferential_sq p (q + 1),
    dHV_comm := fun p q => D.dHV_comm p (q + 1), N := D.N,
    hBound := fun p q h => D.hBound p (q + 1) (h.imp id Nat.le_succ_of_le) }

theorem colH_subsingleton (X : Bounded k) (p q : ℕ) (h : Subsingleton (X.C p q)) :
    Subsingleton (colH X p q) := by
  haveI : Subsingleton (LinearMap.ker (X.dV p q)) := inferInstance
  exact (Submodule.mkQ_surjective (colB X p q)).subsingleton

theorem finrank_colH_eq_zero (X : Bounded k) (p q : ℕ) (h : Subsingleton (X.C p q)) :
    (Module.finrank k (colH X p q) : ℤ) = 0 := by
  haveI := colH_subsingleton X p q h
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

theorem row_form (m : ℕ) : ∀ (D : Bounded k), (∀ p q, m ≤ q → Subsingleton (D.C p q)) →
    (∀ q p, Module.Finite k (colH (transpose D) q p)) →
    (∀ n, Module.Finite k (TotalComplexCohomology D n)) ∧
      ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (TotalComplexCohomology D n) : ℤ) =
        ∑ q ∈ Finset.range D.N, ∑ p ∈ Finset.range D.N,
          (-1 : ℤ) ^ (q + p) * (Module.finrank k (colH (transpose D) q p) : ℤ) := by
  induction m with
  | zero =>
    intro D hz hfin
    have hC : ∀ p q, Subsingleton (D.C p q) := fun p q => hz p q (Nat.zero_le q)
    have hcolH : ∀ p q, Subsingleton (colH D p q) := fun p q => colH_subsingleton D p q (hC p q)
    have hHT : ∀ n, Subsingleton (TotalComplexCohomology D n) := DoubleComplex.subsingleton_totalCohomology_of_exact_columns D hcolH
    refine ⟨fun n => by haveI := hHT n; infer_instance, ?_⟩
    rw [Finset.sum_eq_zero (fun n _ => by
      haveI := hHT n; rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])]
    symm
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
    rw [finrank_colH_eq_zero (transpose D) q p (hC p q), mul_zero]
  | succ m ih =>
    intro D hz hfin
    have hupz : ∀ p q, m ≤ q → Subsingleton ((up D).C p q) := fun p q h => hz p (q + 1) (by omega)
    have hupfin : ∀ q p, Module.Finite k (colH (transpose (up D)) q p) := fun q p => hfin (q + 1) p
    obtain ⟨hupHT, hupsum⟩ := ih (up D) hupz hupfin
    obtain ⟨hHT, hpeel⟩ :=
      DoubleComplex.finite_HTot_and_sum_finrank_HTot_eq_sub_of_rowShift D hupHT (fun p => hfin 0 p)
    refine ⟨hHT, ?_⟩

    have hpeel' : ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (TotalComplexCohomology D n) : ℤ) =
        ∑ p ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ p * (Module.finrank k (colH (transpose D) 0 p) : ℤ) -
          ∑ n ∈ Finset.range (2 * (up D).N), (-1 : ℤ) ^ n * (Module.finrank k (TotalComplexCohomology (up D) n) : ℤ) := hpeel
    rw [hpeel', hupsum]

    have hre : ∀ q p, (Module.finrank k (colH (transpose (up D)) q p) : ℤ) =
        Module.finrank k (colH (transpose D) (q + 1) p) := fun _ _ => rfl
    simp only [hre]
    change ∑ p ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ p * (Module.finrank k (colH (transpose D) 0 p) : ℤ) -
        ∑ q ∈ Finset.range D.N, ∑ p ∈ Finset.range D.N,
          (-1 : ℤ) ^ (q + p) * (Module.finrank k (colH (transpose D) (q + 1) p) : ℤ) = _

    have hvan_row : ∀ q p, D.N ≤ q → (Module.finrank k (colH (transpose D) q p) : ℤ) = 0 :=
      fun q p h => finrank_colH_eq_zero (transpose D) q p (D.hBound p q (Or.inr h))
    have hvan_col : ∀ q p, D.N ≤ p → (Module.finrank k (colH (transpose D) q p) : ℤ) = 0 :=
      fun q p h => finrank_colH_eq_zero (transpose D) q p (D.hBound p q (Or.inl h))

    have hrow0 : ∑ p ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ p * (Module.finrank k (colH (transpose D) 0 p) : ℤ) =
        ∑ p ∈ Finset.range D.N, (-1 : ℤ) ^ p * (Module.finrank k (colH (transpose D) 0 p) : ℤ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (show D.N ≤ 2 * D.N by omega)]
      rw [Finset.sum_eq_zero (s := Finset.Ico D.N (2 * D.N)) (fun p hp => by
        rw [hvan_col 0 p (Finset.mem_Ico.mp hp).1, mul_zero]), add_zero]
    rw [hrow0]
    rcases Nat.eq_zero_or_pos D.N with hN | hN
    · simp [hN]
    · obtain ⟨N', hN'⟩ : ∃ N', D.N = N' + 1 := ⟨D.N - 1, by omega⟩
      rw [hN']
      rw [Finset.sum_range_succ (fun q => ∑ p ∈ Finset.range (N' + 1),
          (-1 : ℤ) ^ (q + p) * (Module.finrank k (colH (transpose D) (q + 1) p) : ℤ)) N']
      rw [Finset.sum_eq_zero (s := Finset.range (N' + 1)) (f := fun p =>
          (-1 : ℤ) ^ (N' + p) * (Module.finrank k (colH (transpose D) (N' + 1) p) : ℤ)) (fun p _ => by
        beta_reduce
        rw [hvan_row (N' + 1) p (by omega), mul_zero]), add_zero]
      rw [Finset.sum_range_succ' (fun q => ∑ p ∈ Finset.range (N' + 1),
          (-1 : ℤ) ^ (q + p) * (Module.finrank k (colH (transpose D) q p) : ℤ)) N']
      have hsign : ∀ q p : ℕ, (-1 : ℤ) ^ (q + 1 + p) = -((-1 : ℤ) ^ (q + p)) := by
        intro q p; rw [show q + 1 + p = (q + p) + 1 by omega, pow_succ]; ring
      simp only [hsign, neg_mul, Finset.sum_neg_distrib, zero_add]
      ring

end ChiCol

open ChiCol DoubleComplex in
theorem solution
    {k : Type u} [Field k] (D : DoubleComplex.Bounded k)
    (hcol : ∀ p q : ℕ, Module.Finite k (DoubleComplex.colH D p q)) :
    (∀ n : ℕ, Module.Finite k (DoubleComplex.TotalComplexCohomology D n)) ∧
      ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (DoubleComplex.TotalComplexCohomology D n) : ℤ) =
        ∑ p ∈ Finset.range D.N, ∑ q ∈ Finset.range D.N,
          (-1 : ℤ) ^ (p + q) * (Module.finrank k (DoubleComplex.colH D p q) : ℤ) := by
  have hTT : transpose (transpose D) = D := by cases D; rfl
  obtain ⟨hfinT, hsumT⟩ := row_form D.N (transpose D)
    (fun p q h => D.hBound q p (Or.inl h)) (fun q p => by rw [hTT]; exact hcol q p)
  have e : ∀ n, TotalComplexCohomology (transpose D) n ≃ₗ[k] TotalComplexCohomology D n :=
    fun n => (DoubleComplex.nonempty_totalCohomology_transpose_equiv D n).some
  have hfin : ∀ n, Module.Finite k (TotalComplexCohomology D n) := fun n => by
    haveI := hfinT n; exact Module.Finite.equiv (e n)
  refine ⟨hfin, ?_⟩
  rw [hTT] at hsumT
  have hsumT' : ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (TotalComplexCohomology (transpose D) n) : ℤ) =
      ∑ q ∈ Finset.range D.N, ∑ p ∈ Finset.range D.N,
        (-1 : ℤ) ^ (q + p) * (Module.finrank k (colH D q p) : ℤ) := hsumT
  rw [← hsumT']
  refine Finset.sum_congr rfl fun n _ => ?_
  haveI := hfinT n
  rw [(e n).finrank_eq]
end S_DoubleComplex_finite_HTot_and_sum_finrank_HTot_eq_sum_finrank_colH
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem DoubleComplex.finite_HTot_and_sum_finrank_HTot_eq_sum_finrank_colH
    {k : Type u} [Field k] (D : DoubleComplex.Bounded k)
    (hcol : ∀ p q : ℕ, Module.Finite k (DoubleComplex.colH D p q)) :
    (∀ n : ℕ, Module.Finite k (DoubleComplex.TotalComplexCohomology D n)) ∧
      ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank k (DoubleComplex.TotalComplexCohomology D n) : ℤ) =
        ∑ p ∈ Finset.range D.N, ∑ q ∈ Finset.range D.N,
          (-1 : ℤ) ^ (p + q) * (Module.finrank k (DoubleComplex.colH D p q) : ℤ) := by p2m_exact_reverting @_root_.FermatProofs.S_DoubleComplex_finite_HTot_and_sum_finrank_HTot_eq_sum_finrank_colH.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_colH_biCech_equiv_pi_cech_restrict

set_option autoImplicit false

universe u

noncomputable section
namespace BiCechColumnHomology

section ColAlg

variable {R : Type u} [CommRing R] {ι : Type u}
  {X : ℕ → Type u} [∀ q, AddCommGroup (X q)] [∀ q, Module R (X q)]
  {Y : ι → ℕ → Type u} [∀ s q, AddCommGroup (Y s q)] [∀ s q, Module R (Y s q)]
  (dX : ∀ q, X q →ₗ[R] X (q + 1)) (dY : ∀ s q, Y s q →ₗ[R] Y s (q + 1))
  (Φ : ∀ q, X q ≃ₗ[R] (∀ s, Y s q))
  (hΦ : ∀ q (x : X q) (s : ι), Φ (q + 1) (dX q x) s = dY s q (Φ q x s))

include hΦ in
lemma Φ_symm_d (q : ℕ) (y : ∀ s, Y s q) :
    dX q ((Φ q).symm y) = (Φ (q + 1)).symm (fun s => dY s q (y s)) := by
  apply (Φ (q + 1)).injective
  funext s
  rw [hΦ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def ker0Map : LinearMap.ker (dX 0) →ₗ[R] (∀ s, LinearMap.ker (dY s 0)) :=
  LinearMap.pi fun s => (LinearMap.proj s ∘ₗ (Φ 0).toLinearMap).restrict (p := LinearMap.ker (dX 0))
    (q := LinearMap.ker (dY s 0)) (fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      show dY s 0 (Φ 0 x s) = 0
      rw [← hΦ, hx, map_zero]; rfl)

lemma ker0Map_apply (x : LinearMap.ker (dX 0)) (s : ι) : (ker0Map dX dY Φ hΦ x s : Y s 0) = Φ 0 x s := rfl

lemma ker0Map_bijective : Function.Bijective (ker0Map dX dY Φ hΦ) := by
  constructor
  · intro x x' h
    apply Subtype.ext
    apply (Φ 0).injective
    funext s
    have := congrArg (fun f => ((f s : LinearMap.ker (dY s 0)) : Y s 0)) h
    simpa only [ker0Map_apply] using this
  · intro y
    refine ⟨⟨(Φ 0).symm (fun s => (y s : Y s 0)), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, Φ_symm_d dX dY Φ hΦ]
      have : (fun s => dY s 0 (y s : Y s 0)) = 0 := funext fun s => (LinearMap.mem_ker.1 (y s).2)
      rw [this, map_zero]
    · funext s
      apply Subtype.ext
      rw [ker0Map_apply, LinearEquiv.apply_symm_apply]

def col0Equiv : (LinearMap.ker (dX 0) ⧸ (⊥ : Submodule R (LinearMap.ker (dX 0)))) ≃ₗ[R] (∀ s, LinearMap.ker (dY s 0)) :=
  (Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.ofBijective _ (ker0Map_bijective dX dY Φ hΦ))

abbrev HB (q : ℕ) : Submodule R (LinearMap.ker (dX (q + 1))) :=
  (LinearMap.range (dX q)).comap (LinearMap.ker (dX (q + 1))).subtype

abbrev CoboundariesInCocycles₂ (s : ι) (q : ℕ) : Submodule R (LinearMap.ker (dY s (q + 1))) :=
  (LinearMap.range (dY s q)).comap (LinearMap.ker (dY s (q + 1))).subtype

def kerSuccMap (q : ℕ) : LinearMap.ker (dX (q + 1)) →ₗ[R] (∀ s, LinearMap.ker (dY s (q + 1)) ⧸ CoboundariesInCocycles₂ dY s q) :=
  LinearMap.pi fun s => (CoboundariesInCocycles₂ dY s q).mkQ ∘ₗ
    ((LinearMap.proj s ∘ₗ (Φ (q + 1)).toLinearMap).restrict (p := LinearMap.ker (dX (q + 1)))
      (q := LinearMap.ker (dY s (q + 1))) (fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        show dY s (q + 1) (Φ (q + 1) x s) = 0
        rw [← hΦ, hx, map_zero]; rfl))

lemma kerSuccMap_apply (q : ℕ) (x : LinearMap.ker (dX (q + 1))) (s : ι) :
    kerSuccMap dX dY Φ hΦ q x s = Submodule.Quotient.mk ⟨Φ (q + 1) x s, by
      rw [LinearMap.mem_ker, ← hΦ, LinearMap.mem_ker.1 x.2, map_zero]; rfl⟩ := rfl

lemma HB_le_ker_kerSuccMap (q : ℕ) : HB dX q ≤ LinearMap.ker (kerSuccMap dX dY Φ hΦ q) := by
  rintro x ⟨w, hw⟩
  rw [LinearMap.mem_ker]
  funext s
  rw [kerSuccMap_apply]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  refine Submodule.mem_comap.2 ⟨Φ q w s, ?_⟩
  rw [Submodule.coe_subtype] at hw
  rw [Submodule.coe_subtype, ← hΦ, hw]

def colSuccMap (q : ℕ) : (LinearMap.ker (dX (q + 1)) ⧸ HB dX q) →ₗ[R] (∀ s, LinearMap.ker (dY s (q + 1)) ⧸ CoboundariesInCocycles₂ dY s q) :=
  (HB dX q).liftQ (kerSuccMap dX dY Φ hΦ q) (HB_le_ker_kerSuccMap dX dY Φ hΦ q)

lemma colSuccMap_bijective (q : ℕ) : Function.Bijective (colSuccMap dX dY Φ hΦ q) := by
  classical
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.mem_ker, colSuccMap, Submodule.liftQ_apply] at hz
      have hs : ∀ s, ∃ w : Y s q, dY s q w = Φ (q + 1) x s := by
        intro s
        have h1 := congrFun hz s
        rw [kerSuccMap_apply] at h1
        have h2 := Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h1)
        rw [Submodule.coe_subtype, LinearMap.mem_range] at h2
        exact h2
      choose w hw using hs
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
      refine ⟨(Φ q).symm w, ?_⟩
      rw [Φ_symm_d dX dY Φ hΦ]
      apply (Φ (q + 1)).injective
      rw [LinearEquiv.apply_symm_apply]
      funext s
      exact hw s
  · intro z
    have hz : ∀ s, ∃ y : LinearMap.ker (dY s (q + 1)), Submodule.Quotient.mk y = z s :=
      fun s => Submodule.Quotient.mk_surjective _ (z s)
    choose y hy using hz
    have hx : (Φ (q + 1)).symm (fun s => (y s : Y s (q + 1))) ∈ LinearMap.ker (dX (q + 1)) := by
      rw [LinearMap.mem_ker, Φ_symm_d dX dY Φ hΦ]
      have : (fun s => dY s (q + 1) (y s : Y s (q + 1))) = 0 := funext fun s => LinearMap.mem_ker.1 (y s).2
      rw [this, map_zero]
    refine ⟨Submodule.Quotient.mk ⟨_, hx⟩, ?_⟩
    rw [colSuccMap, Submodule.liftQ_apply]
    funext s
    rw [kerSuccMap_apply, ← hy s]
    congr 1
    apply Subtype.ext
    show Φ (q + 1) ((Φ (q + 1)).symm fun s => (y s : Y s (q + 1))) s = y s
    rw [LinearEquiv.apply_symm_apply]

def colSuccEquiv (q : ℕ) : (LinearMap.ker (dX (q + 1)) ⧸ HB dX q) ≃ₗ[R] (∀ s, LinearMap.ker (dY s (q + 1)) ⧸ CoboundariesInCocycles₂ dY s q) :=
  LinearEquiv.ofBijective _ (colSuccMap_bijective dX dY Φ hΦ q)

end ColAlg

end BiCechColumnHomology

p2m_open "CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.OModulePresheaf Opposite"

namespace BiCechColumnHomology

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of R)) (N : Z.Modules)
variable (W : Z.Opens) (𝔘 : Z.OrderedOpenFamily) (O : (p : ℕ) → 𝔘.Idx p → Z.Opens)
variable (hOface : ∀ (p : ℕ) (s : 𝔘.Idx (p + 1)) (j : Fin (p + 2)), O (p + 1) s ≤ O p (𝔘.face s j))

noncomputable def δ (p : ℕ) (c : ∀ s : 𝔘.Idx p, (ofModules π N).obj (O p s)) :
    ∀ s : 𝔘.Idx (p + 1), (ofModules π N).obj (O (p + 1) s) :=
  fun s => ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • (ofModules π N).res (hOface p s j) (c (𝔘.face s j))

theorem δ_apply (p : ℕ) (c : ∀ s : 𝔘.Idx p, (ofModules π N).obj (O p s)) (s : 𝔘.Idx (p + 1)) :
    δ π N 𝔘 O hOface p c s
      = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • (ofModules π N).res (hOface p s j) (c (𝔘.face s j)) :=
  rfl

section transport

theorem map_map_eq {A B B' C : Z.Opens} (f : A ⟶ B) (g : B ⟶ C) (f' : A ⟶ B') (g' : B' ⟶ C)
    (x : Γ(N, C)) :
    N.presheaf.map f.op (N.presheaf.map g.op x) = N.presheaf.map f'.op (N.presheaf.map g'.op x) := by
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, Subsingleton.elim (f ≫ g) (f' ≫ g')]

theorem scalar_eq (V : (W : Scheme.{u}).Opens) (r : R) :
    (W.ι.appIso V).inv.hom ((Scheme.TwoAffineOpenCover.algebraOfHom (W.ι ≫ π) V).algebraMap r) =
      (Scheme.TwoAffineOpenCover.algebraOfHom π (W.ι ''ᵁ V)).algebraMap r := by
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom,
    Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.Hom.comp_appLE]
  have h1 : W.ι.appLE (π ⁻¹ᵁ ⊤) V
      (show V ≤ W.ι ⁻¹ᵁ (π ⁻¹ᵁ ⊤) from le_top) =
      Z.presheaf.map (homOfLE (le_top : W.ι ''ᵁ V ≤ ⊤)).op ≫ (W.ι.appIso V).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    rfl
  rw [h1]
  exact Iso.hom_inv_id_apply (W.ι.appIso V) _

theorem smul_eq (V : (W : Scheme.{u}).Opens) (r : R) (y : Γ(N, W.ι ''ᵁ V)) :
    (letI : Module R Γ(N, W.ι ''ᵁ V) :=
        (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).module V; r • y) =
    (letI : Module R Γ(N, W.ι ''ᵁ V) := (OModulePresheaf.ofModules π N).module (W.ι ''ᵁ V); r • y) := by
  show ((W.ι.appIso V).inv.hom ((Scheme.TwoAffineOpenCover.algebraOfHom (W.ι ≫ π) V).algebraMap r)) • y =
    ((Scheme.TwoAffineOpenCover.algebraOfHom π (W.ι ''ᵁ V)).algebraMap r) • y
  rw [scalar_eq]

def eEntry (V₂ : (W : Scheme.{u}).Opens) (V₁ : Z.Opens) (h : W.ι ''ᵁ V₂ = V₁) :
    (OModulePresheaf.ofModules π N).obj V₁ ≃ₗ[R]
      (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).obj V₂ := by
  subst h
  exact
    { toFun := fun x => x
      invFun := fun y => y
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (smul_eq π N W V₂ r x).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem eEntry_apply (V₂ : (W : Scheme.{u}).Opens) (V₁ : Z.Opens) (h : W.ι ''ᵁ V₂ = V₁)
    (x : Γ(N, V₁)) :
    (show Γ(N, W.ι ''ᵁ V₂) from eEntry π N W V₂ V₁ h x) = N.presheaf.map (eqToHom h).op x := by
  subst h
  rw [eqToHom_refl, op_id, N.presheaf.map_id]
  rfl

theorem eEntry_apply_res (V₂ : (W : Scheme.{u}).Opens) (V₁ : Z.Opens) (h : W.ι ''ᵁ V₂ = V₁)
    (x : Γ(N, V₁)) :
    (show Γ(N, W.ι ''ᵁ V₂) from eEntry π N W V₂ V₁ h x) = (OModulePresheaf.ofModules π N).res h.le x := by
  refine (eEntry_apply π N W V₂ V₁ h x).trans ?_
  change N.presheaf.map _ x = N.presheaf.map _ x
  exact congrArg (fun φ => N.presheaf.map (Quiver.Hom.op φ) x) (Subsingleton.elim _ _)

end transport

section reindex

variable {W : Z.Opens} (𝔅 : Z.OrderedOpenFamily) (𝔚 : (W : Scheme.{u}).OrderedAffineCover) (e : 𝔅.ι ≃o 𝔚.ι)
  (h𝔚 : ∀ j : 𝔅.ι, W.ι ''ᵁ 𝔚.U (e j) = W ⊓ 𝔅.U j)

def idxE (q : ℕ) : 𝔅.Idx q ≃ 𝔚.Idx q where
  toFun t := ⟨e ∘ t.1, e.strictMono.comp t.2⟩
  invFun t' := ⟨e.symm ∘ t'.1, e.symm.strictMono.comp t'.2⟩
  left_inv t := Subtype.ext (funext fun j => e.symm_apply_apply (t.1 j))
  right_inv t' := Subtype.ext (funext fun j => e.apply_symm_apply (t'.1 j))

theorem idxE_symm_val (q : ℕ) (t' : 𝔚.Idx q) : ((idxE 𝔅 𝔚 e q).symm t').1 = e.symm ∘ t'.1 := rfl

theorem idxE_symm_face (q : ℕ) (t' : 𝔚.Idx (q + 1)) (j : Fin (q + 2)) :
    (idxE 𝔅 𝔚 e q).symm (𝔚.face t' j) = 𝔅.face ((idxE 𝔅 𝔚 e (q + 1)).symm t') j := rfl

include h𝔚 in
theorem U_eq (j : 𝔅.ι) : 𝔚.U (e j) = W.ι ⁻¹ᵁ (W ⊓ 𝔅.U j) := by
  rw [← h𝔚 j, Scheme.Hom.preimage_image_eq]

include h𝔚 in

theorem image_inter (q : ℕ) (t' : 𝔚.Idx q) :
    W.ι ''ᵁ 𝔚.inter t' = W ⊓ 𝔅.inter ((idxE 𝔅 𝔚 e q).symm t') := by
  have hU : ∀ j : Fin (q + 1), 𝔚.U (t'.1 j) = W.ι ⁻¹ᵁ (W ⊓ 𝔅.U (e.symm (t'.1 j))) := fun j => by
    rw [← U_eq 𝔅 𝔚 e h𝔚 (e.symm (t'.1 j)), OrderIso.apply_symm_apply]
  apply le_antisymm
  · refine le_inf ((Scheme.Hom.image_le_opensRange _ _).trans (Scheme.Opens.opensRange_ι W).le) (le_iInf fun j => ?_)
    refine (Scheme.Hom.image_mono _ (𝔚.inter_le t' j)).trans ?_
    rw [hU j]
    exact (Scheme.Hom.image_preimage_le _ _).trans inf_le_right
  · have hle : W ⊓ 𝔅.inter ((idxE 𝔅 𝔚 e q).symm t') ≤ W := inf_le_left
    have h1 : W.ι ⁻¹ᵁ (W ⊓ 𝔅.inter ((idxE 𝔅 𝔚 e q).symm t')) ≤ 𝔚.inter t' := by
      refine le_iInf fun j => ?_
      rw [hU j]
      exact Scheme.Hom.preimage_mono _ (inf_le_inf_left W (𝔅.inter_le _ j))
    calc W ⊓ 𝔅.inter ((idxE 𝔅 𝔚 e q).symm t')
        = W.ι ''ᵁ (W.ι ⁻¹ᵁ (W ⊓ 𝔅.inter ((idxE 𝔅 𝔚 e q).symm t'))) := by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hle]
      _ ≤ W.ι ''ᵁ 𝔚.inter t' := Scheme.Hom.image_mono _ h1

def Ψ (q : ℕ) : (∀ t : 𝔅.Idx q, (OModulePresheaf.ofModules π N).obj (W ⊓ 𝔅.inter t)) ≃ₗ[R]
    (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).cochain 𝔚 q :=
  (LinearEquiv.piCongrLeft' R (fun t : 𝔅.Idx q => (OModulePresheaf.ofModules π N).obj (W ⊓ 𝔅.inter t))
      (idxE 𝔅 𝔚 e q)).trans
    (LinearEquiv.piCongrRight fun t' => eEntry π N W (𝔚.inter t') _ (image_inter 𝔅 𝔚 e h𝔚 q t'))

theorem Ψ_apply (q : ℕ) (c : ∀ t : 𝔅.Idx q, (OModulePresheaf.ofModules π N).obj (W ⊓ 𝔅.inter t)) (t' : 𝔚.Idx q) :
    Ψ π N 𝔅 𝔚 e h𝔚 q c t' = eEntry π N W (𝔚.inter t') _ (image_inter 𝔅 𝔚 e h𝔚 q t') (c ((idxE 𝔅 𝔚 e q).symm t')) :=
  rfl

theorem Ψ_δ (q : ℕ) (c : ∀ t : 𝔅.Idx q, (OModulePresheaf.ofModules π N).obj (W ⊓ 𝔅.inter t)) (t' : 𝔚.Idx (q + 1)) :
    Ψ π N 𝔅 𝔚 e h𝔚 (q + 1) (δ π N 𝔅 (fun q t => W ⊓ 𝔅.inter t) (fun q t j => inf_le_inf_left W (𝔅.inter_le_inter_face t j)) q c) t' =
      (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).d 𝔚 q (Ψ π N 𝔅 𝔚 e h𝔚 q c) t' := by
  rw [Ψ_apply]
  change (show Γ(N, W.ι ''ᵁ _) from eEntry π N W _ _ _ (δ π N 𝔅 (fun q t => W ⊓ 𝔅.inter t) _ q c _)) = _
  rw [eEntry_apply_res, δ_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  congr 1
  rw [Ψ_apply]
  change N.presheaf.map _ (N.presheaf.map _ _) =
    N.presheaf.map _ (show Γ(N, W.ι ''ᵁ _) from eEntry π N W _ _ _ (c _))
  rw [eEntry_apply_res]
  exact map_map_eq N _ _ _ _ (c (𝔅.face ((idxE 𝔅 𝔚 e (q + 1)).symm t') j))

end reindex

end BiCechColumnHomology

namespace BiCechColumnHomology

section assemble

variable {R : Type u} [CommRing R]

def curryEquiv {α β : Type u} (M : α × β → Type u) [∀ ab, AddCommGroup (M ab)] [∀ ab, Module R (M ab)] :
    (∀ ab, M ab) ≃ₗ[R] (∀ a b, M (a, b)) where
  toFun c a b := c (a, b)
  invFun C ab := C ab.1 ab.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {Z : Scheme.{u}} (π : Z ⟶ Spec (.of R)) (N : Z.Modules) (𝔄 𝔅 : Z.OrderedOpenFamily) (p : ℕ)
  (𝔚 : ∀ s : 𝔄.Idx p, ((𝔄.inter s : Z.Opens) : Scheme.{u}).OrderedAffineCover)
  (e : ∀ s : 𝔄.Idx p, 𝔅.ι ≃o (𝔚 s).ι)
  (h𝔚 : ∀ (s : 𝔄.Idx p) (j : 𝔅.ι), (𝔄.inter s).ι ''ᵁ (𝔚 s).U (e s j) = 𝔄.inter s ⊓ 𝔅.U j)

def colΦ (q : ℕ) : OModulePresheaf.BiCech.C (OModulePresheaf.ofModules π N) 𝔄 𝔅 p q ≃ₗ[R]
    (∀ s : 𝔄.Idx p, (OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).cochain (𝔚 s) q) :=
  (curryEquiv (R := R) (fun st : 𝔄.Idx p × 𝔅.Idx q => (OModulePresheaf.ofModules π N).obj (𝔄.inter st.1 ⊓ 𝔅.inter st.2))).trans
    (LinearEquiv.piCongrRight fun s => Ψ π N 𝔅 (𝔚 s) (e s) (h𝔚 s) q)

theorem colΦ_apply (q : ℕ) (x : OModulePresheaf.BiCech.C (OModulePresheaf.ofModules π N) 𝔄 𝔅 p q) (s : 𝔄.Idx p) :
    colΦ π N 𝔄 𝔅 p 𝔚 e h𝔚 q x s = Ψ π N 𝔅 (𝔚 s) (e s) (h𝔚 s) q (fun t => x (s, t)) := rfl

theorem columnComparison_verticalDiff (q : ℕ) (x : OModulePresheaf.BiCech.C (OModulePresheaf.ofModules π N) 𝔄 𝔅 p q) (s : 𝔄.Idx p) :
    colΦ π N 𝔄 𝔅 p 𝔚 e h𝔚 (q + 1) (OModulePresheaf.BiCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 p q x) s =
      (OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).d (𝔚 s) q
        (colΦ π N 𝔄 𝔅 p 𝔚 e h𝔚 q x s) := by
  rw [colΦ_apply, colΦ_apply]
  funext t'
  have hδ : (fun t => OModulePresheaf.BiCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 p q x (s, t)) =
      δ π N 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (fun q t j => inf_le_inf_left (𝔄.inter s) (𝔅.inter_le_inter_face t j))
        q (fun t => x (s, t)) := by
    funext t
    rw [OModulePresheaf.BiCech.verticalDifferential_apply, δ_apply]
  rw [hδ, Ψ_δ]

end assemble

end BiCechColumnHomology

open BiCechColumnHomology in
theorem solution
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) (N : Z.Modules)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (p : ℕ)
    (𝔚 : ∀ s : 𝔄.Idx p, ((𝔄.inter s : Z.Opens) : Scheme.{u}).OrderedAffineCover)
    (e : ∀ s : 𝔄.Idx p, 𝔅.ι ≃o (𝔚 s).ι)
    (h𝔚 : ∀ (s : 𝔄.Idx p) (j : 𝔅.ι), (𝔄.inter s).ι ''ᵁ (𝔚 s).U (e s j) = 𝔄.inter s ⊓ 𝔅.U j) :
    Nonempty (DoubleComplex.colH ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) p 0 ≃ₗ[R]
        (∀ s : 𝔄.Idx p, ↥((OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).H0 (𝔚 s)))) ∧
      ∀ q : ℕ, Nonempty (DoubleComplex.colH ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) p (q + 1) ≃ₗ[R]
        (∀ s : 𝔄.Idx p, (OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).HSucc (𝔚 s) q)) :=
  ⟨⟨BiCechColumnHomology.col0Equiv (fun q => OModulePresheaf.BiCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 p q)
      (fun s q => (OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).d (𝔚 s) q)
      (BiCechColumnHomology.colΦ π N 𝔄 𝔅 p 𝔚 e h𝔚) (fun q x s => BiCechColumnHomology.columnComparison_verticalDiff π N 𝔄 𝔅 p 𝔚 e h𝔚 q x s)⟩,
    fun q => ⟨BiCechColumnHomology.colSuccEquiv (fun q => OModulePresheaf.BiCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 p q)
      (fun s q => (OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).d (𝔚 s) q)
      (BiCechColumnHomology.colΦ π N 𝔄 𝔅 p 𝔚 e h𝔚) (fun q x s => BiCechColumnHomology.columnComparison_verticalDiff π N 𝔄 𝔅 p 𝔚 e h𝔚 q x s) q⟩⟩

end
end S_AlgebraicGeometry_OModulePresheaf_nonempty_colH_biCech_equiv_pi_cech_restrict
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.nonempty_colH_biCech_equiv_pi_cech_restrict
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) (N : Z.Modules)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (p : ℕ)
    (𝔚 : ∀ s : 𝔄.Idx p, ((𝔄.inter s : Z.Opens) : Scheme.{u}).OrderedAffineCover)
    (e : ∀ s : 𝔄.Idx p, 𝔅.ι ≃o (𝔚 s).ι)
    (h𝔚 : ∀ (s : 𝔄.Idx p) (j : 𝔅.ι), (𝔄.inter s).ι ''ᵁ (𝔚 s).U (e s j) = 𝔄.inter s ⊓ 𝔅.U j) :
    Nonempty (DoubleComplex.colH ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) p 0 ≃ₗ[R]
        (∀ s : 𝔄.Idx p, ↥((OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).H0 (𝔚 s)))) ∧
      ∀ q : ℕ, Nonempty (DoubleComplex.colH ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) p (q + 1) ≃ₗ[R]
        (∀ s : 𝔄.Idx p, (OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).HSucc (𝔚 s) q)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_colH_biCech_equiv_pi_cech_restrict.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_OrderedOpenFamily_exists_orderedAffineCover_inter_image_eq_inf

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace IntersectionAffineCover

variable {Z : Scheme.{u}} (W : Z.Opens) (𝔘 : Z.OrderedOpenFamily)

def coverW (hUaff : ∀ j, IsAffineOpen (𝔘.U j ⊓ W)) (hcovW : W ≤ ⨆ j, 𝔘.U j) :
    (W : Scheme.{u}).OrderedAffineCover where
  ι := 𝔘.ι
  U j := W.ι ⁻¹ᵁ (𝔘.U j ⊓ W)
  isAffineOpen j := (hUaff j).preimage_of_isOpenImmersion W.ι
    (by rw [Scheme.Opens.opensRange_ι]; exact inf_le_right)
  iSup_eq_top := by
    apply eq_top_iff.mpr
    intro x _
    have hxW : W.ι.base x ∈ W := x.2
    have hx : W.ι.base x ∈ (⨆ j, 𝔘.U j) := hcovW hxW
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨j, ⟨hj, hxW⟩⟩

theorem coverW_U (hUaff : ∀ j, IsAffineOpen (𝔘.U j ⊓ W)) (hcovW : W ≤ ⨆ j, 𝔘.U j) (j : 𝔘.ι) :
    (coverW W 𝔘 hUaff hcovW).U j = W.ι ⁻¹ᵁ (𝔘.U j ⊓ W) := rfl

theorem image_coverW_U (hUaff : ∀ j, IsAffineOpen (𝔘.U j ⊓ W)) (hcovW : W ≤ ⨆ j, 𝔘.U j) (j : 𝔘.ι) :
    W.ι ''ᵁ (coverW W 𝔘 hUaff hcovW).U j = W ⊓ 𝔘.U j := by
  rw [coverW_U, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  rw [inf_comm (𝔘.U j) W, ← inf_assoc, inf_idem]

end IntersectionAffineCover

theorem solution
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j)) (hcov : ⨆ j, 𝔅.U j = ⊤) (p : ℕ) :
    ∃ (𝔚 : ∀ s : 𝔄.Idx p, ((𝔄.inter s : Z.Opens) : Scheme.{u}).OrderedAffineCover)
      (e : ∀ s : 𝔄.Idx p, 𝔅.ι ≃o (𝔚 s).ι),
      ∀ (s : 𝔄.Idx p) (j : 𝔅.ι), (𝔄.inter s).ι ''ᵁ (𝔚 s).U (e s j) = 𝔄.inter s ⊓ 𝔅.U j := by
  classical

  have hsep : ∀ (A B : Z.Opens), IsAffineOpen A → IsAffineOpen B → IsAffineOpen (A ⊓ B) :=
    fun A B hA' hB => isAffineHom_diagonal_iff.mp
      (inferInstance : IsAffineHom (CategoryTheory.Limits.pullback.diagonal π))
      ⊤ (isAffineOpen_top _) A (by simp) B (by simp) hA' hB

  have hUaff : ∀ (s : 𝔄.Idx p) (j : 𝔅.ι), IsAffineOpen (𝔅.U j ⊓ 𝔄.inter s) := by
    intro s j
    have h : (⨅ i : Fin (p + 1), 𝔄.U (s.1 i) ⊓ 𝔅.U j) ∈ setOf IsAffineOpen :=
      InfClosed.iInf_mem_of_nonempty (s := setOf IsAffineOpen)
        (fun _ h _ h' => hsep _ _ h h') (f := fun i : Fin (p + 1) => 𝔄.U (s.1 i) ⊓ 𝔅.U j)
        (fun i => isAffineOpen_coverInter _ _)
    have e : (⨅ i : Fin (p + 1), 𝔄.U (s.1 i) ⊓ 𝔅.U j) = 𝔅.U j ⊓ 𝔄.inter s :=
      le_antisymm
        (le_inf ((iInf_le _ 0).trans inf_le_right)
          (le_iInf fun i => (iInf_le _ i).trans inf_le_left))
        (le_iInf fun i => le_inf (inf_le_right.trans (𝔄.inter_le s i)) inf_le_left)
    rw [← e]
    exact h
  have hcovW : ∀ s : 𝔄.Idx p, 𝔄.inter s ≤ ⨆ j, 𝔅.U j := fun s => by rw [hcov]; exact le_top
  exact ⟨fun s => IntersectionAffineCover.coverW (𝔄.inter s) 𝔅 (hUaff s) (hcovW s), fun s => OrderIso.refl _,
    fun s j => IntersectionAffineCover.image_coverW_U (𝔄.inter s) 𝔅 (hUaff s) (hcovW s) j⟩
end S_AlgebraicGeometry_Scheme_OrderedOpenFamily_exists_orderedAffineCover_inter_image_eq_inf
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.OrderedOpenFamily.exists_orderedAffineCover_inter_image_eq_inf
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j)) (hcov : ⨆ j, 𝔅.U j = ⊤) (p : ℕ) :
    ∃ (𝔚 : ∀ s : 𝔄.Idx p, ((𝔄.inter s : Z.Opens) : Scheme.{u}).OrderedAffineCover)
      (e : ∀ s : 𝔄.Idx p, 𝔅.ι ≃o (𝔚 s).ι),
      ∀ (s : 𝔄.Idx p) (j : 𝔅.ι), (𝔄.inter s).ι ''ᵁ (𝔚 s).U (e s j) = 𝔄.inter s ⊓ 𝔅.U j := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_OrderedOpenFamily_exists_orderedAffineCover_inter_image_eq_inf.solution
end
section
namespace FermatProofs.S_Finset_sum_neg_one_pow_mul_sum_strictMono_sum_ite_eq_sum

set_option autoImplicit false

universe u v

open Finset

namespace AltChainCount

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

theorem card_filter_strictMono_eq_choose (P : Finset ι) (p : ℕ)
    [DecidablePred (fun s : {s : Fin (p + 1) → ι // StrictMono s} => ∀ j, s.1 j ∈ P)] :
    (univ.filter (fun s : {s : Fin (p + 1) → ι // StrictMono s} => ∀ j, s.1 j ∈ P)).card = P.card.choose (p + 1) := by
  classical
  rw [← Finset.card_powersetCard (p + 1) P]
  refine Finset.card_bij (fun s _ => (univ : Finset (Fin (p + 1))).image s.1) ?_ ?_ ?_
  · intro s hs
    rw [mem_filter] at hs
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hx
      exact hs.2 j
    · rw [card_image_of_injective _ s.2.injective, card_univ, Fintype.card_fin]
  · intro s hs s' hs' heq
    have heq' : (univ : Finset (Fin (p + 1))).image s.1 = (univ : Finset (Fin (p + 1))).image s'.1 := heq
    apply Subtype.ext
    have h1 : ∀ j, s.1 j ∈ (univ : Finset (Fin (p + 1))).image s.1 := fun j => mem_image_of_mem _ (mem_univ j)
    have h2 : ∀ j, s'.1 j ∈ (univ : Finset (Fin (p + 1))).image s.1 := fun j => by
      rw [heq']; exact mem_image_of_mem _ (mem_univ j)
    have hc : ((univ : Finset (Fin (p + 1))).image s.1).card = p + 1 := by
      rw [card_image_of_injective _ s.2.injective, card_univ, Fintype.card_fin]
    rw [orderEmbOfFin_unique hc h1 s.2, orderEmbOfFin_unique hc h2 s'.2]
  · intro t ht
    rw [mem_powersetCard] at ht
    refine ⟨⟨t.orderEmbOfFin ht.2, (t.orderEmbOfFin ht.2).strictMono⟩, ?_, ?_⟩
    · rw [mem_filter]
      exact ⟨mem_univ _, fun j => ht.1 (orderEmbOfFin_mem t ht.2 j)⟩
    · apply coe_injective
      rw [coe_image, coe_univ, Set.image_univ]
      exact range_orderEmbOfFin t ht.2

theorem sum_neg_one_pow_mul_card_filter_eq_one (P : Finset ι) (hP : P.Nonempty) (N : ℕ)
    (hN : Fintype.card ι ≤ N)
    [∀ p, DecidablePred (fun s : {s : Fin (p + 1) → ι // StrictMono s} => ∀ j, s.1 j ∈ P)] :
    ∑ p ∈ range N, (-1 : ℤ) ^ p *
      ((univ.filter (fun s : {s : Fin (p + 1) → ι // StrictMono s} => ∀ j, s.1 j ∈ P)).card : ℤ) = 1 := by
  have hm : P.card ≠ 0 := by rw [Finset.card_ne_zero]; exact hP
  have hmN : P.card ≤ N := (card_le_univ P).trans hN
  simp_rw [card_filter_strictMono_eq_choose]
  have key : ∑ j ∈ range (P.card + 1), (-1 : ℤ) ^ j * (P.card.choose j : ℤ) = 0 :=
    Int.alternating_sum_range_choose_of_ne hm
  have hvan : ∀ j, P.card < j → (P.card.choose j : ℤ) = 0 := fun j hj => by
    rw [Nat.choose_eq_zero_of_lt hj]; rfl
  have h1 : ∑ p ∈ range N, (-1 : ℤ) ^ p * (P.card.choose (p + 1) : ℤ) =
      ∑ p ∈ range P.card, (-1 : ℤ) ^ p * (P.card.choose (p + 1) : ℤ) := by
    obtain ⟨d, rfl⟩ : ∃ d, N = P.card + d := ⟨N - P.card, by omega⟩
    rw [Finset.sum_range_add]
    conv_rhs => rw [← add_zero (∑ p ∈ range P.card, (-1 : ℤ) ^ p * (P.card.choose (p + 1) : ℤ))]
    congr 1
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [hvan _ (by omega), mul_zero]
  rw [h1]
  rw [Finset.sum_range_succ'] at key
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] at key
  have : ∑ p ∈ range P.card, (-1 : ℤ) ^ (p + 1) * (P.card.choose (p + 1) : ℤ) =
      -∑ p ∈ range P.card, (-1 : ℤ) ^ p * (P.card.choose (p + 1) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [this] at key
  linarith

end AltChainCount

open Classical in

theorem solution
    {ι : Type u} [Fintype ι] [LinearOrder ι] {β : Type v} (T : Finset β) (a : β → ℤ)
    (mem : ι → β → Prop) (hcov : ∀ y ∈ T, ∃ i, mem i y) (N : ℕ) (hN : Fintype.card ι ≤ N) :
    ∑ p ∈ Finset.range N, (-1 : ℤ) ^ p *
        ∑ s : {s : Fin (p + 1) → ι // StrictMono s}, ∑ y ∈ T, (if ∀ j, mem (s.1 j) y then a y else 0) =
      ∑ y ∈ T, a y := by
  classical

  have hx : ∀ p : ℕ, ∑ s : {s : Fin (p + 1) → ι // StrictMono s}, ∑ y ∈ T, (if ∀ j, mem (s.1 j) y then a y else 0) =
      ∑ y ∈ T, a y * ((univ.filter (fun s : {s : Fin (p + 1) → ι // StrictMono s} =>
        ∀ j, s.1 j ∈ univ.filter (fun i => mem i y))).card : ℤ) := by
    intro p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  simp_rw [hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  have hP : (univ.filter (fun i => mem i y)).Nonempty := by
    obtain ⟨i, hi⟩ := hcov y hy
    exact ⟨i, by simp [hi]⟩
  have := AltChainCount.sum_neg_one_pow_mul_card_filter_eq_one (univ.filter (fun i => mem i y)) hP N hN
  calc ∑ p ∈ range N, (-1 : ℤ) ^ p * (a y * ((univ.filter (fun s : {s : Fin (p + 1) → ι // StrictMono s} =>
          ∀ j, s.1 j ∈ univ.filter (fun i => mem i y))).card : ℤ))
      = a y * ∑ p ∈ range N, (-1 : ℤ) ^ p * ((univ.filter (fun s : {s : Fin (p + 1) → ι // StrictMono s} =>
          ∀ j, s.1 j ∈ univ.filter (fun i => mem i y))).card : ℤ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
    _ = a y := by rw [this, mul_one]
end S_Finset_sum_neg_one_pow_mul_sum_strictMono_sum_ite_eq_sum
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open Classical in

theorem Finset.sum_neg_one_pow_mul_sum_strictMono_sum_ite_eq_sum
    {ι : Type u} [Fintype ι] [LinearOrder ι] {β : Type v} (T : Finset β) (a : β → ℤ)
    (mem : ι → β → Prop) (hcov : ∀ y ∈ T, ∃ i, mem i y) (N : ℕ) (hN : Fintype.card ι ≤ N) :
    ∑ p ∈ Finset.range N, (-1 : ℤ) ^ p *
        ∑ s : {s : Fin (p + 1) → ι // StrictMono s}, ∑ y ∈ T, (if ∀ j, mem (s.1 j) y then a y else 0) =
      ∑ y ∈ T, a y := by p2m_exact_reverting @_root_.FermatProofs.S_Finset_sum_neg_one_pow_mul_sum_strictMono_sum_ite_eq_sum.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_eulerChar_mumfordBundle_tensor_pullback_snd_eq_sum_alternating_length_of_forall_mem
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
attribute [-instance] AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued
attribute [-instance] AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U
attribute [-simp] ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply
attribute [-simp] AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv
attribute [-simp] AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd
attribute [-simp] FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply
attribute [-simp] AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq
attribute [-simp] AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply
attribute [-simp] TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace MumfordBundleEulerLength

theorem finrank_HTot_eq_zero {k : Type _} [Field k] (D : DoubleComplex.Bounded k) (n : ℕ)
    (hn : 2 * D.N ≤ n + 1) : Module.finrank k (DoubleComplex.TotalComplexCohomology D n) = 0 := by
  haveI hC : ∀ i : DoubleComplex.Diag n, Subsingleton (D.C i.1.1 i.1.2) := fun i =>
    D.hBound _ _ (by have := i.2; omega)
  haveI : Subsingleton (DoubleComplex.Tot D n) := inferInstance
  haveI : Subsingleton (LinearMap.ker (DoubleComplex.dTot D n)) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  haveI : Subsingleton (DoubleComplex.TotalComplexCohomology D n) := ⟨fun a b => by
    induction a using Submodule.Quotient.induction_on
    induction b using Submodule.Quotient.induction_on
    exact congrArg _ (Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

theorem cechFinrank_eq_zero_of_card_le {R : Type _} [Field R] {V : Scheme} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (𝔚 : V.OrderedAffineCover) (i : ℕ) (h : Fintype.card 𝔚.ι ≤ i) :
    F.cechFinrank 𝔚 i = 0 := by
  haveI hE : IsEmpty (𝔚.Idx i) := ⟨fun s => by
    have := Fintype.card_le_of_injective _ s.2.injective
    simp only [Fintype.card_fin] at this
    omega⟩
  haveI : Subsingleton (F.cochain 𝔚 i) := inferInstance
  cases i with
  | zero =>
    rw [OModulePresheaf.cechFinrank_zero]
    haveI : Subsingleton ↥(F.H0 𝔚) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Module.finrank_zero_of_subsingleton
  | succ m =>
    rw [OModulePresheaf.cechFinrank_succ]
    haveI : Subsingleton (LinearMap.ker (F.d 𝔚 (m + 1))) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    haveI : Subsingleton (F.HSucc 𝔚 m) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on
      induction b using Submodule.Quotient.induction_on
      exact congrArg _ (Subsingleton.elim _ _)⟩
    exact Module.finrank_zero_of_subsingleton

theorem mem_iInf_fin {X : Type _} [TopologicalSpace X] {n : ℕ} (U : Fin (n + 1) → TopologicalSpace.Opens X)
    (x : X) : x ∈ (⨅ j, U j) ↔ ∀ j, x ∈ U j := by
  constructor
  · intro hx j; exact (iInf_le U j) hx
  · intro hx
    rw [← Finset.inf_univ_eq_iInf, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf,
      Finset.inf_set_eq_iInter]
    simp only [Function.comp_apply, Set.mem_iInter, Finset.mem_univ, forall_true_left, SetLike.mem_coe]
    exact hx

noncomputable def len (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (M : A.Modules) {KM : Scheme.{0}} (κ : KM ⟶ A) (N : A.Modules)
    (𝒦 : A.OrderedAffineCover) (y' : KM) (q : ℕ) : ℕ :=
    letI y : A := κ.base y'
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
    match q with
    | 0 => (Module.length R (G.H0 𝒦R)).toNat
    | i + 1 => (Module.length R (G.HSucc 𝒦R i)).toNat

theorem finrank_eq_sum_of_equiv_pi {k : Type _} [Field k] {ι : Type _} [Fintype ι] {V : Type _}
    [AddCommMonoid V] [Module k V] {W : ι → Type _} [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    [hW : ∀ i, Module.Finite k (W i)] (e : V ≃ₗ[k] ∀ i, W i) :
    Module.finrank k V = ∑ i, Module.finrank k (W i) := by
  letI gW : ∀ i, AddCommGroup (W i) := fun i => Module.addCommMonoidToAddCommGroup k
  haveI : ∀ i, Module.Free k (W i) := fun i => Module.Free.of_divisionRing k (W i)
  rw [e.finrank_eq, Module.finrank_pi_fintype]

theorem len_zero (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (M : A.Modules) {KM : Scheme.{0}} (κ : KM ⟶ A) (N : A.Modules)
    (𝒦 : A.OrderedAffineCover) (y' : KM) :
    len K f L M κ N 𝒦 y' 0 =
    letI y : A := κ.base y'
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
    (Module.length R (G.H0 𝒦R)).toNat := rfl

theorem len_succ (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (M : A.Modules) {KM : Scheme.{0}} (κ : KM ⟶ A) (N : A.Modules)
    (𝒦 : A.OrderedAffineCover) (y' : KM) (i : ℕ) :
    len K f L M κ N 𝒦 y' (i + 1) =
    letI y : A := κ.base y'
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
    (Module.length R (G.HSucc 𝒦R i)).toNat := rfl

theorem alt_sum_succ (a : ℕ → ℤ) (g : ℕ) :
    ∑ q ∈ Finset.range (g + 1), (-1 : ℤ) ^ q * a q = a 0 + ∑ i ∈ Finset.range g, (-1 : ℤ) ^ (i + 1) * a (i + 1) := by
  rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm]

theorem main
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1)
    (T : Finset KM) (hT : ∀ y' : KM, y' ∈ T)
    (𝔚 : (pullback f f).OrderedAffineCover) :
    ((OModulePresheaf.ofModules (pullback.fst f f ≫ f)
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)).eulerChar 𝔚 : ℤ) =
      ∑ y' ∈ T,
        letI y : A := κ.base y'
        letI R : Type := ↥(A.presheaf.stalk y)
        letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
        letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
        letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
        letI FR : (pullback f tR).Modules :=
          (Scheme.Modules.pullback (sliceAt f xR)).obj
            (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
        letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
        letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
        letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
        (((Module.length R (G.H0 𝒦R)).toNat : ℤ) +
          ∑ i ∈ Finset.range g, (-1) ^ (i + 1) * ((Module.length R (G.HSucc 𝒦R i)).toNat : ℤ)) := by
  classical

  haveI : IsProper f := hA.proper
  let p1 := pullback.fst f f
  let p2 := pullback.snd f f
  let π := p1 ≫ f
  haveI : IsProper π := inferInstance
  haveI : IsSeparated π := inferInstance
  let F : (pullback f f).Modules := mumfordBundle f L M ⊗ (Scheme.Modules.pullback p2).obj N
  have hΛ : Scheme.Modules.IsInvertible (mumfordBundle f L M) := by
    unfold mumfordBundle
    exact Scheme.Modules.IsInvertible.tensor_monoidalV2 (hM.pullback _)
      (Scheme.Modules.IsInvertible.tensor_monoidalV2 (hM.dual_monoidalV2.1.pullback _)
        (hM.dual_monoidalV2.1.pullback _))
  have hF : Scheme.Modules.IsInvertible F := Scheme.Modules.IsInvertible.tensor_monoidalV2 hΛ (hN.pullback p2)

  let 𝔄 := 𝒦.preimageFamily p2
  let 𝔅 := 𝒦.preimageFamily p1
  have isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j) := fun i j => by
    rw [inf_comm]
    exact (Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback f f p1 p2
      (IsPullback.of_hasPullback f f) (𝒦.U j) (𝒦.isAffineOpen j) (𝒦.U i) (𝒦.isAffineOpen i)).1
  have hcov𝔅 : ⨆ j, 𝔅.U j = ⊤ := by
    show ⨆ j, p1 ⁻¹ᵁ 𝒦.U j = ⊤
    rw [← Scheme.Hom.preimage_iSup, 𝒦.iSup_eq_top]; rfl
  have hcov : ⨆ ij : 𝔄.ι × 𝔅.ι, 𝔄.U ij.1 ⊓ 𝔅.U ij.2 = ⊤ := by
    apply le_antisymm le_top
    intro z _
    have h1 : p2.base z ∈ (⊤ : A.Opens) := trivial
    have h2 : p1.base z ∈ (⊤ : A.Opens) := trivial
    rw [← 𝒦.iSup_eq_top] at h1 h2
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h1
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h2
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i, j), ⟨hi, hj⟩⟩
  let P := 𝔄.prodCover 𝔅 isAffineOpen_coverInter hcov
  have hind : ∀ n, (OModulePresheaf.ofModules π F).cechFinrank 𝔚 n =
      (OModulePresheaf.ofModules π F).cechFinrank P n := fun n => by
    have a := OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso π (𝟙 _) F hF 𝔚 𝔚 n
    have b := OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso π (𝟙 _) F hF 𝔚 P n
    exact a.symm.trans b

  have hqc : (OModulePresheaf.ofModules π F).IsQuasicoherent :=
    OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial π F hF.1
  obtain ⟨⟨e0⟩, esucc⟩ :=
    OModulePresheaf.nonempty_HTot_biCech_equiv_prodCover_of_isQuasicoherent π F hqc 𝔄 𝔅 isAffineOpen_coverInter hcov
  let D := (OModulePresheaf.ofModules π F).biCech 𝔄 𝔅
  have hDN : D.N = g + 1 := by
    show max (Fintype.card 𝒦.ι) (Fintype.card 𝒦.ι) = g + 1
    rw [max_self, h𝒦]
  have hrk : ∀ n, (OModulePresheaf.ofModules π F).cechFinrank P n = Module.finrank K (DoubleComplex.TotalComplexCohomology D n) := by
    intro n
    cases n with
    | zero => rw [OModulePresheaf.cechFinrank_zero]; exact e0.finrank_eq.symm
    | succ m =>
      obtain ⟨em⟩ := esucc m
      rw [OModulePresheaf.cechFinrank_succ]; exact em.finrank_eq.symm
  have hvan : ∀ n ≥ 2 * g + 1, ((-1 : ℤ) ^ n * (Module.finrank K (DoubleComplex.TotalComplexCohomology D n) : ℤ)) = 0 := by
    intro n hn
    rw [finrank_HTot_eq_zero D n (by rw [hDN]; omega)]
    simp
  have hvan' : ∀ n ≥ Fintype.card 𝔚.ι, ((-1 : ℤ) ^ n * ((OModulePresheaf.ofModules π F).cechFinrank 𝔚 n : ℤ)) = 0 := by
    intro n hn
    rw [cechFinrank_eq_zero_of_card_le _ 𝔚 n hn]
    simp
  have hvan'' : ∀ n ≥ 2 * g + 1, ((-1 : ℤ) ^ n * ((OModulePresheaf.ofModules π F).cechFinrank 𝔚 n : ℤ)) = 0 := by
    intro n hn
    rw [hind, hrk]; exact hvan n hn
  have hLHS : ((OModulePresheaf.ofModules (pullback.fst f f ≫ f)
      (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)).eulerChar 𝔚 : ℤ) =
      ∑ n ∈ Finset.range (2 * D.N), (-1 : ℤ) ^ n * (Module.finrank K (DoubleComplex.TotalComplexCohomology D n) : ℤ) := by
    show (OModulePresheaf.ofModules π F).eulerChar 𝔚 = _
    rw [OModulePresheaf.eulerChar_def, hDN]
    rw [← Finset.eventually_constant_sum hvan' (Nat.le_add_right _ (2 * (g + 1))),
      Finset.eventually_constant_sum hvan'' (show 2 * g + 1 ≤ Fintype.card 𝔚.ι + 2 * (g + 1) by omega),
      Finset.eventually_constant_sum hvan (show 2 * g + 1 ≤ 2 * (g + 1) by omega)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hind, hrk]

  have SCE := fun p => Scheme.OrderedOpenFamily.exists_orderedAffineCover_inter_image_eq_inf π 𝔄 𝔅 isAffineOpen_coverInter hcov𝔅 p
  choose 𝔚c ec h𝔚c using SCE
  have CM := fun p => OModulePresheaf.nonempty_colH_biCech_equiv_pi_cech_restrict π F 𝔄 𝔅 p (𝔚c p) (ec p) (h𝔚c p)
  haveI : IsAffineHom (pullback.diagonal (terminal.from A)) := by
    haveI : IsSeparated (terminal.from A) := by
      rw [show terminal.from A = f ≫ terminal.from _ from (terminal.hom_ext _ _)]
      infer_instance
    infer_instance
  have hVaff : ∀ {p : ℕ} (s : 𝔄.Idx p), IsAffineOpen (𝒦.inter (s : 𝒦.Idx p)) := fun s =>
    IsAffineOpen.iInf fun j => 𝒦.isAffineOpen _
  have hW : ∀ {p : ℕ} (s : 𝔄.Idx p), 𝔄.inter s = (pullback.snd f f) ⁻¹ᵁ 𝒦.inter (s : 𝒦.Idx p) := fun s =>
    (Scheme.OrderedAffineCover.preimage_iInf_fin p2 (fun j => 𝒦.U (s.1 j))).symm
  have hTV : ∀ {p : ℕ} (s : 𝔄.Idx p) (y' : KM),
      y' ∈ T.filter (fun y' => κ.base y' ∈ 𝒦.inter (s : 𝒦.Idx p)) ↔ κ.base y' ∈ 𝒦.inter (s : 𝒦.Idx p) :=
    fun s y' => by simp [Finset.mem_filter, hT]
  have Obj32 := fun (p : ℕ) (s : 𝔄.Idx p) =>
    AlgebraicGeometry.Polarisation.finite_and_finrank_cech_restrict_strip_eq_sum_toNat_length_cech_sliceAt_stalk
      K f L hc hA M hM κ hκ hfin hK N hN 𝒦 (𝒦.inter (s : 𝒦.Idx p)) (hVaff s) (𝔄.inter s) (hW s) (𝔚c p s)
      (T.filter (fun y' => κ.base y' ∈ 𝒦.inter (s : 𝒦.Idx p))) (hTV s)

  have hfin0 : ∀ (p : ℕ) (s : 𝔄.Idx p), Module.Finite K
      ↥((OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (F.restrict (𝔄.inter s).ι)).H0 (𝔚c p s)) :=
    fun p s => (Obj32 p s).1.1
  have hfinS : ∀ (p : ℕ) (s : 𝔄.Idx p) (i : ℕ), Module.Finite K
      ((OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (F.restrict (𝔄.inter s).ι)).HSucc (𝔚c p s) i) :=
    fun p s i => ((Obj32 p s).2 i).1
  have hcol : ∀ p q, Module.Finite K (DoubleComplex.colH D p q) := by
    intro p q
    cases q with
    | zero =>
      obtain ⟨e⟩ := (CM p).1
      haveI := hfin0 p
      exact Module.Finite.equiv e.symm
    | succ i =>
      obtain ⟨e⟩ := (CM p).2 i
      haveI := fun s => hfinS p s i
      exact Module.Finite.equiv e.symm

  have hcolrk : ∀ p q, (Module.finrank K (DoubleComplex.colH D p q) : ℤ) =
      ∑ s : 𝔄.Idx p, ∑ y' ∈ T,
        (if κ.base y' ∈ 𝒦.inter (s : 𝒦.Idx p) then (len K f L M κ N 𝒦 y' q : ℤ) else 0) := by
    intro p q
    cases q with
    | zero =>
      obtain ⟨e⟩ := (CM p).1
      haveI := hfin0 p
      refine (congrArg (Nat.cast (R := ℤ)) (finrank_eq_sum_of_equiv_pi e)).trans ?_
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      refine (congrArg (Nat.cast (R := ℤ)) (Obj32 p s).1.2).trans ?_
      rw [Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun y' _ => ?_
      split_ifs <;> rfl
    | succ i =>
      obtain ⟨e⟩ := (CM p).2 i
      haveI := fun s => hfinS p s i
      refine (congrArg (Nat.cast (R := ℤ)) (finrank_eq_sum_of_equiv_pi e)).trans ?_
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      refine (congrArg (Nat.cast (R := ℤ)) ((Obj32 p s).2 i).2).trans ?_
      rw [Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun y' _ => ?_
      split_ifs <;> rfl

  have hmem : ∀ {p : ℕ} (s : 𝔄.Idx p) (x : A), x ∈ 𝒦.inter (s : 𝒦.Idx p) ↔ ∀ j, x ∈ 𝒦.U (s.1 j) :=
    fun s x => mem_iInf_fin _ _
  have hcovT : ∀ y ∈ T, ∃ i : 𝒦.ι, κ.base y ∈ 𝒦.U i := fun y _ => by
    have hy : κ.base y ∈ (⊤ : A.Opens) := trivial
    rw [← 𝒦.iSup_eq_top] at hy
    exact TopologicalSpace.Opens.mem_iSup.mp hy
  have key : ∀ q, ∑ p ∈ Finset.range (g + 1), (-1 : ℤ) ^ p *
      ∑ s : 𝔄.Idx p, ∑ y' ∈ T,
        (if κ.base y' ∈ 𝒦.inter (s : 𝒦.Idx p) then (len K f L M κ N 𝒦 y' q : ℤ) else 0)
      = ∑ y' ∈ T, (len K f L M κ N 𝒦 y' q : ℤ) := by
    intro q
    have h := Finset.sum_neg_one_pow_mul_sum_strictMono_sum_ite_eq_sum (ι := 𝒦.ι) T
      (fun y' => (len K f L M κ N 𝒦 y' q : ℤ)) (fun i y' => κ.base y' ∈ 𝒦.U i) hcovT (g + 1) h𝒦.le
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun p _ => ?_
    refine congrArg (fun z : ℤ => (-1 : ℤ) ^ p * z) ?_
    refine Fintype.sum_equiv (Equiv.refl _) _ _ fun s => ?_
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [Equiv.refl_apply, hmem]
    try rfl
  have hcols := (DoubleComplex.finite_HTot_and_sum_finrank_HTot_eq_sum_finrank_colH D hcol).2
  refine hLHS.trans (hcols.trans ?_)
  simp only [hDN, hcolrk]
  calc ∑ p ∈ Finset.range (g + 1), ∑ q ∈ Finset.range (g + 1), (-1 : ℤ) ^ (p + q) *
          ∑ s : 𝔄.Idx p, ∑ y' ∈ T,
            (if κ.base y' ∈ 𝒦.inter (s : 𝒦.Idx p) then (len K f L M κ N 𝒦 y' q : ℤ) else 0)
      = ∑ q ∈ Finset.range (g + 1), (-1 : ℤ) ^ q * ∑ p ∈ Finset.range (g + 1), (-1 : ℤ) ^ p *
          ∑ s : 𝔄.Idx p, ∑ y' ∈ T,
            (if κ.base y' ∈ 𝒦.inter (s : 𝒦.Idx p) then (len K f L M κ N 𝒦 y' q : ℤ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = ∑ q ∈ Finset.range (g + 1), (-1 : ℤ) ^ q * ∑ y' ∈ T, (len K f L M κ N 𝒦 y' q : ℤ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [key]
    _ = ∑ y' ∈ T, ∑ q ∈ Finset.range (g + 1), (-1 : ℤ) ^ q * (len K f L M κ N 𝒦 y' q : ℤ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        exact alt_sum_succ (fun q => (len K f L M κ N 𝒦 y' q : ℤ)) g

end MumfordBundleEulerLength

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1)
    (T : Finset KM) (hT : ∀ y' : KM, y' ∈ T)
    (𝔚 : (pullback f f).OrderedAffineCover) :
    ((OModulePresheaf.ofModules (pullback.fst f f ≫ f)
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)).eulerChar 𝔚 : ℤ) =
      ∑ y' ∈ T,
        letI y : A := κ.base y'
        letI R : Type := ↥(A.presheaf.stalk y)
        letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
        letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
        letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
        letI FR : (pullback f tR).Modules :=
          (Scheme.Modules.pullback (sliceAt f xR)).obj
            (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
        letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
        letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
        letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
        (((Module.length R (G.H0 𝒦R)).toNat : ℤ) +
          ∑ i ∈ Finset.range g, (-1) ^ (i + 1) * ((Module.length R (G.HSucc 𝒦R i)).toNat : ℤ)) :=
  MumfordBundleEulerLength.main K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 T hT 𝔚
end S_AlgebraicGeometry_Polarisation_eulerChar_mumfordBundle_tensor_pullback_snd_eq_sum_alternating_length_of_forall_mem
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv
attribute [-instance] AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero
attribute [-instance] AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue
attribute [-instance] AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-simp] AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one
attribute [-simp] AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L
attribute [-simp] AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk
attribute [-simp] ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X
attribute [-simp] ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal
attribute [-simp] AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.eulerChar_mumfordBundle_tensor_pullback_snd_eq_sum_alternating_length_of_forall_mem
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1)
    (T : Finset KM) (hT : ∀ y' : KM, y' ∈ T)
    (𝔚 : (pullback f f).OrderedAffineCover) :
    ((OModulePresheaf.ofModules (pullback.fst f f ≫ f)
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)).eulerChar 𝔚 : ℤ) =
      ∑ y' ∈ T,
        letI y : A := κ.base y'
        letI R : Type := ↥(A.presheaf.stalk y)
        letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
        letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
        letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
        letI FR : (pullback f tR).Modules :=
          (Scheme.Modules.pullback (sliceAt f xR)).obj
            (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
        letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
        letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
        letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
        (((Module.length R (G.H0 𝒦R)).toNat : ℤ) +
          ∑ i ∈ Finset.range g, (-1) ^ (i + 1) * ((Module.length R (G.HSucc 𝒦R i)).toNat : ℤ)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_eulerChar_mumfordBundle_tensor_pullback_snd_eq_sum_alternating_length_of_forall_mem.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_finrank_eq_finsum_length_stalk_of_isFinite_of_isAlgClosed

set_option autoImplicit false

universe u v w

open CategoryTheory AlgebraicGeometry

namespace RankSumAux

theorem finrank_eq_length_aux {k : Type u} [Field k] [IsAlgClosed k] (L : Type v) [CommRing L] [Algebra k L] [IsLocalRing L]
    [Module.Finite k L] (n : ℕ) :
    ∀ (M : Type w) [AddCommGroup M] [Module L M] [Module k M] [IsScalarTower k L M] [Module.Finite k M],
      Module.finrank k M = n → (Module.finrank k M : ℕ∞) = Module.length L M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ _ hn
  by_cases hM : Subsingleton M
  · rw [Module.length_eq_zero, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  · haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    haveI : IsArtinian L M := isArtinian_of_tower k (inferInstance : IsArtinian k M)
    haveI : IsAtomic (Submodule L M) :=
      isAtomic_of_orderBot_wellFounded_lt (wellFounded_lt : WellFounded ((· < ·) : Submodule L M → Submodule L M → Prop))
    obtain ⟨N, hNat⟩ := IsAtomic.exists_atom (Submodule L M)
    haveI hN : IsSimpleModule L N := isSimpleModule_iff_isAtom.mpr hNat

    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hN
    have hIm : I = IsLocalRing.maximalIdeal L := IsLocalRing.eq_maximalIdeal hI
    have hN1 : Module.finrank k N = 1 := by
      letI : Field (L ⧸ I) := Ideal.Quotient.field I
      haveI : Module.Finite k (L ⧸ I) :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ_surjective k I)
      haveI : Algebra.IsIntegral k (L ⧸ I) := Algebra.IsIntegral.of_finite k (L ⧸ I)
      have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := L ⧸ I)
      have h1 : Module.finrank k (L ⧸ I) = 1 := by
        rw [← (AlgEquiv.ofBijective (Algebra.ofId k (L ⧸ I)) hb).toLinearEquiv.finrank_eq, Module.finrank_self]
      rw [← h1]
      exact (e.restrictScalars k).finrank_eq
    have hNlen : Module.length L N = 1 := Module.length_eq_one L N

    have hq : Module.finrank k (M ⧸ N) = Module.finrank k M - Module.finrank k N := Submodule.finrank_quotient N
    have hpos : 0 < Module.finrank k M := Module.finrank_pos
    have hlt : Module.finrank k (M ⧸ N) < n := by rw [hq, hN1, ← hn]; omega
    have ihq := ih _ hlt (M ⧸ N) rfl

    have hadd : Module.length L M = Module.length L N + Module.length L (M ⧸ N) :=
      Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
    rw [hadd, hNlen, ← ihq, hq, hN1]
    have : (Module.finrank k M : ℕ∞) = ((1 + (Module.finrank k M - 1) : ℕ) : ℕ∞) := by congr 1; omega
    rw [this, Nat.cast_add, Nat.cast_one]

theorem finrank_eq_length {k : Type u} [Field k] [IsAlgClosed k] (L : Type v) [CommRing L] [Algebra k L] [IsLocalRing L]
    [Module.Finite k L] : (Module.finrank k L : ℕ∞) = Module.length L L :=
  finrank_eq_length_aux L (Module.finrank k L) L rfl

theorem finrank_eq_sum_length_localization {k : Type u} [Field k] [IsAlgClosed k] (S : Type v) [CommRing S] [Algebra k S]
    [Module.Finite k S] [Fintype (PrimeSpectrum S)] :
    (Module.finrank k S : ℕ∞) =
      ∑ p : PrimeSpectrum S, Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal) := by
  haveI : IsArtinianRing S := isArtinian_of_tower k inferInstance
  rw [IsArtinianRing.finrank_eq_sum_primeSpectrum S k, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  haveI : Module.Finite k (Localization.AtPrime p.asIdeal) :=
    Module.Finite.of_surjective (Algebra.algHom k S (Localization.AtPrime p.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal))
  exact finrank_eq_length (Localization.AtPrime p.asIdeal)

theorem length_self_eq_of_ringEquiv {A : Type v} {B : Type w} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  have h1 : Module.length A B = Module.length B B :=
    Module.length_eq_of_surjective (S := A) (R := B) (M := B) e.surjective
  rw [← h1]

  let l : B ≃ₗ[A] A :=
    { toFun := e.symm, invFun := e, map_add' := fun x y => by simp,
      map_smul' := fun a x => by
        show e.symm (e a * x) = a * e.symm x
        rw [map_mul, RingEquiv.symm_apply_apply],
      left_inv := fun x => by simp, right_inv := fun x => by simp }
  exact (LinearEquiv.length_eq l).symm

end RankSumAux

namespace RankSumBridge

variable {k : Type u} [Field k]

theorem finrank_sections_eq {C : Scheme.{u}} (z : C ⟶ Spec (CommRingCat.of k)) [IsFinite z] [Flat z] [IsAffine C]
    (n : ℕ) (hrank : ∀ s : ↥(Spec (CommRingCat.of k)), z.finrank s = n) :
    letI : Algebra k Γ(C, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ z.appTop).hom.toAlgebra
    Module.Finite k Γ(C, ⊤) ∧ Module.finrank k Γ(C, ⊤) = n := by
  set φ : CommRingCat.of k ⟶ Γ(C, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ z.appTop with hφ
  letI alg : Algebra k Γ(C, ⊤) := φ.hom.toAlgebra
  have hbij : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have hFin : φ.hom.Finite := by
    show (z.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).Finite
    exact z.finite_appTop.comp (RingHom.Finite.of_surjective _ hbij.surjective)
  have hFlatFrameAtMovingPoint : φ.hom.Flat := by
    show (z.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).Flat
    exact (RingHom.Flat.of_bijective hbij).comp z.flat_appTop
  have hfin : Module.Finite k Γ(C, ⊤) := hFin
  refine ⟨hfin, ?_⟩
  have hz : z = C.isoSpec.hom ≫ Spec.map φ := by
    rw [hφ, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  haveI : IsFinite (Spec.map φ) := (IsFinite.SpecMap_iff φ).2 hFin
  haveI : Flat (Spec.map φ) := Flat.SpecMap_iff.2 hFlatFrameAtMovingPoint
  obtain ⟨s⟩ := (inferInstance : Nonempty ↥(Spec (CommRingCat.of k)))
  have h1 := hrank s
  rw [hz, Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_SpecMap_eq_finrank hFin hFlatFrameAtMovingPoint] at h1
  have h2 : φ.hom.finrank s = Module.finrank k Γ(C, ⊤) := by
    have : φ.hom = algebraMap k Γ(C, ⊤) := rfl
    rw [this, RingHom.finrank_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  rw [← h2, h1]

theorem flat_of_field {C : Scheme.{u}} (z : C ⟶ Spec (CommRingCat.of k)) [IsFinite z] : Flat z := by
  haveI : IsAffine C := isAffine_of_isAffineHom z
  set φ : CommRingCat.of k ⟶ Γ(C, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ z.appTop with hφ
  have hFlatFrameAtMovingPoint : φ.hom.Flat := by
    letI : Algebra k Γ(C, ⊤) := φ.hom.toAlgebra
    have : Module.Flat k Γ(C, ⊤) := inferInstance
    exact this
  have hz : z = C.isoSpec.hom ≫ Spec.map φ := by
    rw [hφ, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  haveI : Flat (Spec.map φ) := Flat.SpecMap_iff.2 hFlatFrameAtMovingPoint
  rw [hz]; infer_instance

end RankSumBridge

open RankSumAux RankSumBridge in
theorem solution
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsFinite f]
    (s : ↥(Spec (CommRingCat.of k))) :
    (f.finrank s : ℕ∞) =
      ∑ᶠ x : {x : Spec (CommRingCat.of k) ⟶ X // x ≫ f = 𝟙 (Spec (CommRingCat.of k))},
        Module.length (X.presheaf.stalk (x.1.base (IsLocalRing.closedPoint k)))
          (X.presheaf.stalk (x.1.base (IsLocalRing.closedPoint k))) := by
  classical
  haveI : IsAffine X := isAffine_of_isAffineHom f
  haveI : Flat f := flat_of_field f

  haveI : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨hfinS, hrank⟩ := finrank_sections_eq f (f.finrank s) (fun s' => by rw [Subsingleton.elim s' s])
  letI alg : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom.toAlgebra
  haveI : Module.Finite k Γ(X, ⊤) := hfinS
  haveI : IsArtinianRing Γ(X, ⊤) := isArtinian_of_tower k inferInstance
  haveI : Fintype (PrimeSpectrum Γ(X, ⊤)) := Fintype.ofFinite _

  rw [← hrank, finrank_eq_sum_length_localization (k := k) Γ(X, ⊤)]

  haveI : IsLocallyArtinian X := IsLocallyArtinian.of_locallyQuasiFinite f
  have hcl : closedPoints X = Set.univ := closedPoints_eq_univ

  have hU : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  let E₁ : {x : Spec (CommRingCat.of k) ⟶ X // x ≫ f = 𝟙 (Spec (CommRingCat.of k))} ≃ ↥(⊤ : X.Opens) :=
    (pointEquivClosedPoint f).trans
      ⟨fun x => ⟨x.1, trivial⟩, fun x => ⟨x.1, hcl.symm ▸ Set.mem_univ _⟩, fun x => rfl, fun x => rfl⟩
  let E₂ : ↥(⊤ : X.Opens) ≃ PrimeSpectrum Γ(X, ⊤) := (Scheme.homeoOfIso hU.isoSpec).toEquiv
  let E := E₁.trans E₂
  haveI : Fintype {x : Spec (CommRingCat.of k) ⟶ X // x ≫ f = 𝟙 (Spec (CommRingCat.of k))} := Fintype.ofEquiv _ E.symm
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun y _ => ?_

  have hEy : y.1.base (IsLocalRing.closedPoint k) = (E₁ y).1 := rfl
  have hpy : E y = hU.primeIdealOf (E₁ y) := rfl
  haveI := hU.isLocalization_stalk (E₁ y)
  rw [hEy, hpy]
  exact length_self_eq_of_ringEquiv (IsLocalization.algEquiv (hU.primeIdealOf (E₁ y)).asIdeal.primeCompl
      (Localization.AtPrime (hU.primeIdealOf (E₁ y)).asIdeal) (X.presheaf.stalk (E₁ y).1)).toRingEquiv
end S_AlgebraicGeometry_finrank_eq_finsum_length_stalk_of_isFinite_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.finrank_eq_finsum_length_stalk_of_isFinite_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsFinite f]
    (s : ↥(Spec (CommRingCat.of k))) :
    (f.finrank s : ℕ∞) =
      ∑ᶠ x : {x : Spec (CommRingCat.of k) ⟶ X // x ≫ f = 𝟙 (Spec (CommRingCat.of k))},
        Module.length (X.presheaf.stalk (x.1.base (IsLocalRing.closedPoint k)))
          (X.presheaf.stalk (x.1.base (IsLocalRing.closedPoint k))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_finrank_eq_finsum_length_stalk_of_isFinite_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_IsClosedImmersion_exists_finset_finrank_comp_eq_sum_toNat_length_stalk_quotient_ker_stalkMap

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace F6Bridge

theorem length_self_eq_of_ringEquiv {A : Type v} {B : Type w} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  have h1 : Module.length A B = Module.length B B :=
    Module.length_eq_of_surjective (S := A) (R := B) (M := B) e.surjective
  rw [← h1]
  let l : B ≃ₗ[A] A :=
    { toFun := e.symm, invFun := e, map_add' := fun x y => by simp,
      map_smul' := fun a x => by
        show e.symm (e a * x) = a * e.symm x
        rw [map_mul, RingEquiv.symm_apply_apply],
      left_inv := fun x => by simp, right_inv := fun x => by simp }
  exact (LinearEquiv.length_eq l).symm

theorem length_quotient_ker_eq {S R : Type u} [CommRing S] [CommRing R] (φ : S →+* R)
    (hφ : Function.Surjective φ) :
    Module.length S (S ⧸ RingHom.ker φ) = Module.length R R := by
  rw [Module.length_eq_of_surjective (S := S) (R := S ⧸ RingHom.ker φ) (M := S ⧸ RingHom.ker φ)
    Ideal.Quotient.mk_surjective]
  exact length_self_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)

end F6Bridge

open F6Bridge in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A K : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (κ : K ⟶ A) [IsClosedImmersion κ] [IsFinite (κ ≫ f)] :
    ∃ T : Finset K, (∀ y' : K, y' ∈ T) ∧ (∀ y' : K, IsClosed ({κ.base y'} : Set A)) ∧
      (((κ ≫ f).finrank (IsLocalRing.closedPoint k) : ℕ) : ℤ) =
        ∑ y' ∈ T, ((Module.length (A.presheaf.stalk (κ.base y'))
          ((A.presheaf.stalk (κ.base y')) ⧸ RingHom.ker (κ.stalkMap y').hom)).toNat : ℤ) := by
  classical

  haveI : IsLocallyArtinian K := IsLocallyArtinian.of_locallyQuasiFinite (κ ≫ f)
  haveI : IsAffine K := isAffine_of_isAffineHom (κ ≫ f)
  haveI : DiscreteTopology K := inferInstance
  haveI : Finite K := finite_of_compact_of_discrete
  letI : Fintype K := Fintype.ofFinite K
  refine ⟨Finset.univ, fun y' => Finset.mem_univ y', fun y' => ?_, ?_⟩
  · rw [← Set.image_singleton]
    exact κ.isClosedEmbedding.isClosedMap _ (isClosed_discrete _)

  have h6 := AlgebraicGeometry.finrank_eq_finsum_length_stalk_of_isFinite_of_isAlgClosed (κ ≫ f)
    (IsLocalRing.closedPoint k)
  have hcl : ∀ y : K, y ∈ closedPoints K := fun y => (mem_closedPoints_iff).mpr (isClosed_discrete _)
  let E : {x : Spec (CommRingCat.of k) ⟶ K // x ≫ (κ ≫ f) = 𝟙 (Spec (CommRingCat.of k))} ≃ K :=
    (pointEquivClosedPoint (κ ≫ f)).trans (Equiv.subtypeUnivEquiv hcl)
  letI : Fintype {x : Spec (CommRingCat.of k) ⟶ K // x ≫ (κ ≫ f) = 𝟙 (Spec (CommRingCat.of k))} :=
    Fintype.ofEquiv K E.symm
  rw [finsum_eq_sum_of_fintype] at h6
  replace h6 := h6.trans (Fintype.sum_equiv E _
    (fun y' : K => Module.length (K.presheaf.stalk y') (K.presheaf.stalk y')) (fun x => rfl))

  have hsummand : ∀ y' : K, Module.length (K.presheaf.stalk y') (K.presheaf.stalk y') =
      Module.length (A.presheaf.stalk (κ.base y')) ((A.presheaf.stalk (κ.base y')) ⧸ RingHom.ker (κ.stalkMap y').hom) := by
    intro y'
    symm
    exact length_quotient_ker_eq (κ.stalkMap y').hom (κ.stalkMap_surjective y')
  simp only [hsummand] at h6

  have hne : ∀ y' ∈ (Finset.univ : Finset K), Module.length (A.presheaf.stalk (κ.base y'))
      ((A.presheaf.stalk (κ.base y')) ⧸ RingHom.ker (κ.stalkMap y').hom) ≠ ⊤ := by
    intro y' hy'
    refine ne_top_of_le_ne_top (ENat.coe_ne_top ((κ ≫ f).finrank (IsLocalRing.closedPoint k))) ?_
    rw [h6]
    exact Finset.single_le_sum (f := fun y' : K => Module.length (A.presheaf.stalk (κ.base y'))
      ((A.presheaf.stalk (κ.base y')) ⧸ RingHom.ker (κ.stalkMap y').hom)) (fun _ _ => zero_le) hy'
  have hnat : (κ ≫ f).finrank (IsLocalRing.closedPoint k) =
      ∑ y' ∈ (Finset.univ : Finset K), (Module.length (A.presheaf.stalk (κ.base y'))
        ((A.presheaf.stalk (κ.base y')) ⧸ RingHom.ker (κ.stalkMap y').hom)).toNat := by
    rw [← ENat.toNat_sum hne, ← h6, ENat.toNat_coe]
  rw [hnat, Nat.cast_sum]
end S_AlgebraicGeometry_IsClosedImmersion_exists_finset_finrank_comp_eq_sum_toNat_length_stalk_quotient_ker_stalkMap
end FermatProofs
end
section

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~finrank_eq_finsum_length_stalk_of_isFinite_of_isAlgClosed"

theorem AlgebraicGeometry.IsClosedImmersion.exists_finset_finrank_comp_eq_sum_toNat_length_stalk_quotient_ker_stalkMap
    (k : Type) [Field k] [IsAlgClosed k] {A K : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (κ : K ⟶ A) [IsClosedImmersion κ] [IsFinite (κ ≫ f)] :
    ∃ T : Finset K, (∀ y' : K, y' ∈ T) ∧ (∀ y' : K, IsClosed ({κ.base y'} : Set A)) ∧
      (((κ ≫ f).finrank (IsLocalRing.closedPoint k) : ℕ) : ℤ) =
        ∑ y' ∈ T, ((Module.length (A.presheaf.stalk (κ.base y'))
          ((A.presheaf.stalk (κ.base y')) ⧸ RingHom.ker (κ.stalkMap y').hom)).toNat : ℤ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_IsClosedImmersion_exists_finset_finrank_comp_eq_sum_toNat_length_stalk_quotient_ker_stalkMap.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed

set_option autoImplicit false

universe u v

open CategoryTheory AlgebraicGeometry

namespace DimStalkAux

open MvPolynomial

theorem height_eq_card_of_isMaximal (K : Type u) [Field K] :
    ∀ (ι : Type v) [Finite ι] (𝔪 : Ideal (MvPolynomial ι K)) [𝔪.IsMaximal], 𝔪.height = Nat.card ι := by
  intro ι _
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro 𝔪 _
    let f := (MvPolynomial.renameEquiv K e).toRingEquiv
    haveI : (𝔪.comap f.toRingHom).IsMaximal := Ideal.comap_isMaximal_of_surjective _ f.surjective
    have h1 := ih (𝔪.comap f.toRingHom)
    rw [show 𝔪.comap f.toRingHom = 𝔪.comap f from rfl, RingEquiv.height_comap] at h1
    rw [h1, Nat.card_congr e]
  | h_empty =>
    intro 𝔪 _
    let f := (MvPolynomial.isEmptyAlgEquiv K PEmpty).toRingEquiv
    have hbot : 𝔪.map f = ⊥ := by
      haveI : (𝔪.map (f : MvPolynomial PEmpty K →+* K)).IsMaximal := Ideal.map_isMaximal_of_equiv f
      exact (Ideal.map (f : MvPolynomial PEmpty K →+* K) 𝔪).eq_bot_of_prime
    have := RingEquiv.height_map f 𝔪
    rw [hbot, Ideal.height_bot] at this
    rw [← this]
    simp
  | h_option ih =>
    rename_i α _
    intro 𝔪 _
    let f := (MvPolynomial.optionEquivLeft K α).toRingEquiv
    set P : Ideal (Polynomial (MvPolynomial α K)) := 𝔪.map f with hP
    haveI : P.IsMaximal := Ideal.map_isMaximal_of_equiv f
    haveI : (P.under (MvPolynomial α K)).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have h1 := Polynomial.height_eq_height_add_one (P.under (MvPolynomial α K)) P
    rw [ih (P.under (MvPolynomial α K))] at h1
    rw [← RingEquiv.height_map f 𝔪, ← hP, h1, Nat.card_eq_fintype_card (α := Option α), Fintype.card_option,
      Nat.card_eq_fintype_card]
    push_cast
    rfl

theorem card_le_height_add_card {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S]
    {ι σ : Type} [Finite ι] [Finite σ] (P : Algebra.SubmersivePresentation K S ι σ)
    (𝔭 : Ideal S) [𝔭.IsMaximal] : (Nat.card ι : ℕ∞) ≤ 𝔭.height + Nat.card σ := by
  classical
  let A := P.Ring
  have hsurj : Function.Surjective (algebraMap P.Ring S) := P.algebraMap_surjective
  let 𝔪 : Ideal P.Ring := 𝔭.comap (algebraMap P.Ring S)
  haveI : 𝔪.IsMaximal := Ideal.comap_isMaximal_of_surjective _ hsurj
  have hI : P.ker ≤ 𝔪 := fun a ha => by
    show algebraMap P.Ring S a ∈ 𝔭
    rw [show algebraMap P.Ring S a = 0 from ha]; exact 𝔭.zero_mem
  have hK := Ideal.height_le_height_add_spanFinrank_of_le hI
  have hm : 𝔪.height = Nat.card ι := height_eq_card_of_isMaximal K ι 𝔪

  have hsr : (P.ker.spanFinrank : ℕ∞) ≤ Nat.card σ := by
    have h1 : ((Ideal.span (Set.range P.relation)).spanFinrank : ℕ∞) ≤ (Set.range P.relation).encard :=
      Submodule.spanFinrank_span_le_encard (R := P.Ring) (Set.range P.relation)
    rw [P.span_range_relation_eq_ker] at h1
    refine h1.trans ?_
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_natCard]

  have hq : (𝔪.map (Ideal.Quotient.mk P.ker)).height = 𝔭.height := by
    let e : (P.Ring ⧸ P.ker) ≃+* S := P.quotientEquiv.toRingEquiv
    have hmap : (𝔪.map (Ideal.Quotient.mk P.ker)).map (e : (P.Ring ⧸ P.ker) →+* S) = 𝔭 := by
      rw [Ideal.map_map]
      have hcomp : (e : (P.Ring ⧸ P.ker) →+* S).comp (Ideal.Quotient.mk P.ker) = algebraMap P.Ring S :=
        RingHom.ext fun a => P.quotientEquiv_mk a
      rw [hcomp]
      exact Ideal.map_comap_of_surjective _ hsurj 𝔭
    have key := RingEquiv.height_map e (𝔪.map (Ideal.Quotient.mk P.ker))
    have hcoe : (𝔪.map (Ideal.Quotient.mk P.ker)).map e =
        (𝔪.map (Ideal.Quotient.mk P.ker)).map (e : (P.Ring ⧸ P.ker) →+* S) := rfl
    rw [hcoe, hmap] at key
    exact key.symm
  rw [hq, hm] at hK
  exact hK.trans (add_le_add (le_refl _) hsr)

end DimStalkAux

open DimStalkAux in
theorem solution
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (g : ℕ) [SmoothOfRelativeDimension g f] (x : X) (hx : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = g := by
  classical

  obtain ⟨U, hU, V, hV, hxV, hle, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := g) (f := f) x
  have hUtop : U = ⊤ := by
    ext s
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    rw [Subsingleton.elim s (f.base x)]
    exact hle hxV
  subst hUtop

  set x' : (V : X.Opens) := ⟨x, hxV⟩ with hx'
  haveI h𝔭max : (hV.primeIdealOf x').asIdeal.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed x' hx
  letI algSt : Algebra Γ(X, V) (X.presheaf.stalk x'.1) := TopCat.Presheaf.algebra_section_stalk X.presheaf x'
  haveI := hV.isLocalization_stalk x'
  have hdim : ringKrullDim (X.presheaf.stalk x'.1) = (hV.primeIdealOf x').asIdeal.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height (hV.primeIdealOf x').asIdeal (X.presheaf.stalk x'.1)

  letI alg : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, V) := (f.appLE ⊤ V hle).hom.toAlgebra
  have hSS : Algebra.IsStandardSmoothOfRelativeDimension g Γ(Spec (CommRingCat.of k), ⊤) Γ(X, V) := hstd
  obtain ⟨ι, σ, _, _, P, hP⟩ := hSS.out
  have hF : IsField Γ(Spec (CommRingCat.of k), ⊤) :=
    MulEquiv.isField (Field.toIsField k) (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  letI : Field Γ(Spec (CommRingCat.of k), ⊤) := hF.toField

  have hlow : (Nat.card ι : ℕ∞) ≤ (hV.primeIdealOf x').asIdeal.height + Nat.card σ :=
    card_le_height_add_card P (hV.primeIdealOf x').asIdeal
  have hcard : Nat.card σ ≤ Nat.card ι := P.card_relations_le_card_vars_of_isFinite
  have hdimP : Nat.card ι - Nat.card σ = g := hP

  have hup : ((hV.primeIdealOf x').asIdeal.height : WithBot ℕ∞) ≤ g := by
    refine (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top').trans ?_
    have hspec : topologicalKrullDim ↥(Spec Γ(X, V)) = ringKrullDim Γ(X, V) :=
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, V)
    have htop : topologicalKrullDim ↥(V : X.Opens) = topologicalKrullDim ↥(Spec Γ(X, V)) :=
      IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso hV.isoSpec).isHomeomorph
    rw [← hspec, ← htop]
    exact (topologicalKrullDim_subspace_le X (V : Set X)).trans
      (AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le f g)

  have hge : (g : ℕ∞) ≤ (hV.primeIdealOf x').asIdeal.height := by
    have : (Nat.card ι : ℕ∞) = g + Nat.card σ := by norm_cast; omega
    rw [this] at hlow
    exact (WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := Nat.card σ))).mp hlow
  have hle' : (hV.primeIdealOf x').asIdeal.height ≤ (g : ℕ∞) := by exact_mod_cast hup
  show ringKrullDim (X.presheaf.stalk x'.1) = g
  rw [hdim, le_antisymm hle' hge]
  rfl
end S_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (g : ℕ) [SmoothOfRelativeDimension g f] (x : X) (hx : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_eulerChar_mumfordBundle_tensor_pullback_snd_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf
attribute [-instance] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-instance] AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V
attribute [-simp] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe
attribute [-simp] ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X
attribute [-simp] ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply
attribute [-simp] AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq
attribute [-simp] AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq
attribute [-simp] TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase
attribute [-simp] AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply
attribute [-simp] NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace MumfordBundleEulerChar

open IsLocalRing in

theorem exists_isRegular_ofList_eq_maximalIdeal_stalk_of_isClosed
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (g : ℕ) [SmoothOfRelativeDimension g f] (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ rs : List (X.presheaf.stalk x),
      Ideal.ofList rs = maximalIdeal (X.presheaf.stalk x) ∧ rs.length = g ∧
        RingTheory.Sequence.IsRegular (X.presheaf.stalk x) rs := by
  haveI : Smooth f := SmoothOfRelativeDimension.smooth (n := g) (f := f)
  haveI : IsRegularLocalRing (X.presheaf.stalk x) := Smooth.isRegularLocalRing_stalk (f := f) x
  obtain ⟨rs, hof, hlen, hreg⟩ := RegularFlatLocalAscent.exists_isRegular_ofList_eq_maximalIdeal (X.presheaf.stalk x)
  refine ⟨rs, hof, ?_, hreg⟩
  have h1 : (((maximalIdeal (X.presheaf.stalk x)).spanFinrank : ℕ∞) : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  rw [SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed k f g x hx, ← hlen] at h1
  exact_mod_cast h1

open TensorProduct in

theorem smul_eq_zero_of_equiv' {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {M' : Type} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') (J : Ideal R) (hJ : J • (⊤ : Submodule R M') = ⊥) (a : R) (ha : a ∈ J) (m : M) : a • m = 0 := by
  apply e.injective
  rw [map_smul, map_zero, ← Submodule.mem_bot R, ← hJ]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

open TensorProduct in

theorem perPointAlg
    (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (g : ℕ)
    (Kc : ℕ → Type) [∀ i, AddCommGroup (Kc i)] [∀ i, Module R (Kc i)]
    [∀ i, Module.Finite R (Kc i)] [∀ i, Module.Free R (Kc i)]
    (hbdd : ∀ i, g < i → Subsingleton (Kc i))
    (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (H0M : Type) [AddCommGroup H0M] [Module R H0M]
    (HSM : ℕ → Type) [∀ i, AddCommGroup (HSM i)] [∀ i, Module R (HSM i)]
    (e0 : LinearMap.ker (δ 0) ≃ₗ[R] H0M)
    (heS : ∀ i : ℕ, Nonempty
      ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R] HSM i))
    (n : ℕ)
    (htors0 : ∀ a ∈ IsLocalRing.maximalIdeal R ^ n, ∀ z : LinearMap.ker (δ 0), a • z = 0)
    (htors : ∀ (i : ℕ), ∀ a ∈ IsLocalRing.maximalIdeal R ^ n,
      ∀ q : LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype, a • q = 0)
    (hF0 : ∃ rs : List R, Ideal.ofList rs = IsLocalRing.maximalIdeal R ∧ rs.length = g ∧
      RingTheory.Sequence.IsRegular R rs)
    (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R) (hIN : ∃ N : ℕ, IsLocalRing.maximalIdeal R ^ N ≤ I)
    (hU : Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
      (LinearMap.ker ((δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R))) = 1)
    (hW : ∀ (J' : Ideal R) (hJ' : J' ≤ IsLocalRing.maximalIdeal R), (∃ N : ℕ, IsLocalRing.maximalIdeal R ^ N ≤ J') →
      ((∀ z : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] Kc 0, (δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R) z = 0 →
          ∃ w : (R ⧸ J') ⊗[R] Kc 0, (δ 0).baseChange (R ⧸ J') w = 0 ∧
            LinearMap.rTensor (Kc 0) (Submodule.factor hJ') w = z) ↔ I ≤ J')) :
    ((Module.length R H0M).toNat : ℤ) +
        ∑ i ∈ Finset.range g, (-1) ^ (i + 1) * ((Module.length R (HSM i)).toNat : ℤ) =
      (-1) ^ g * ((Module.length R (R ⧸ I)).toNat : ℤ) := by
  classical
  obtain ⟨rs, hmax, hlen, hreg⟩ := hF0
  obtain ⟨N₁, hIN⟩ := hIN
  have eS := fun i => Classical.choice (heS i)
  have hle1 : IsLocalRing.maximalIdeal R ^ (n + N₁) ≤ IsLocalRing.maximalIdeal R ^ n :=
    Ideal.pow_le_pow_right (Nat.le_add_right n N₁)
  have hle2 : IsLocalRing.maximalIdeal R ^ (n + N₁) ≤ IsLocalRing.maximalIdeal R ^ N₁ :=
    Ideal.pow_le_pow_right (Nat.le_add_left N₁ n)
  have key := Module.toNat_length_ker_add_sum_neg_one_pow_toNat_length_eq_neg_one_pow_mul_toNat_length_quotient
    R g rs hreg hlen hmax Kc hbdd δ hdd (n + N₁)
    (fun a ha z => htors0 a (hle1 ha) z)
    (fun i a ha q => htors i a (hle1 ha) q)
    I hI (hle2.trans hIN) hU hW
  rw [e0.length_eq] at key
  rw [← key]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(eS i).length_eq]

theorem perPointGeo
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1)
    (y' : KM) (hy : IsClosed ({κ.base y'} : Set A)) :
    letI y : A := κ.base y'
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
    (((Module.length R (G.H0 𝒦R)).toNat : ℤ) +
        ∑ i ∈ Finset.range g, (-1) ^ (i + 1) * ((Module.length R (G.HSucc 𝒦R i)).toNat : ℤ)) =
      (-1) ^ g * ((Module.length R (R ⧸ RingHom.ker (κ.stalkMap y').hom)).toNat : ℤ) := by
  classical
  have hD := exists_free_complex_cech_sliceAt_stalk_and_seesaw K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 y'
  obtain ⟨Kc, _, _, _, _, hbdd, δ, hdd, hrest⟩ := hD
  obtain ⟨he0, heS, hI𝔪, hIN', hU, hW⟩ := hrest
  have e0 := Classical.choice he0
  have hT3 := exists_pow_maximalIdeal_smul_cech_sliceAt_stalk_eq_bot K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 (κ.base y')
  obtain ⟨n, hn0, hnS⟩ := hT3
  haveI : Smooth f := SmoothOfRelativeDimension.smooth (n := g) (f := f)
  haveI hRL : IsRegularLocalRing (↥(A.presheaf.stalk (κ.base y'))) := Smooth.isRegularLocalRing_stalk (f := f) (κ.base y')
  haveI : IsNoetherianRing (↥(A.presheaf.stalk (κ.base y'))) := IsRegularLocalRing.toIsNoetherian
  exact perPointAlg _ g Kc hbdd δ hdd _ _ e0 heS n
    (fun a ha z => smul_eq_zero_of_equiv' e0 _ hn0 a ha z)
    (fun i a ha q => smul_eq_zero_of_equiv' (Classical.choice (heS i)) _ (hnS i) a ha q)
    (exists_isRegular_ofList_eq_maximalIdeal_stalk_of_isClosed f g _ hy) _ hI𝔪 hIN' hU hW

end MumfordBundleEulerChar

open MumfordBundleEulerChar in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N) (𝔚 : (pullback f f).OrderedAffineCover) :
    (OModulePresheaf.ofModules (pullback.fst f f ≫ f)
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)).eulerChar 𝔚 =
      (-1) ^ g * ((κ ≫ f).finrank (IsLocalRing.closedPoint K) : ℤ) := by
  classical
  haveI := hκ
  haveI := hfin

  have hcov := AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq K f hA g
  obtain ⟨𝒦, h𝒦⟩ := hcov

  have hbr := AlgebraicGeometry.IsClosedImmersion.exists_finset_finrank_comp_eq_sum_toNat_length_stalk_quotient_ker_stalkMap K f κ
  obtain ⟨T, hT, hclosed, hrank⟩ := hbr

  rw [hrank, Finset.mul_sum]
  exact (eulerChar_mumfordBundle_tensor_pullback_snd_eq_sum_alternating_length_of_forall_mem
      K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 T hT 𝔚).trans
    (Finset.sum_congr rfl fun y' _ => perPointGeo K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 y' (hclosed y'))
end S_AlgebraicGeometry_Polarisation_eulerChar_mumfordBundle_tensor_pullback_snd_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf
attribute [-instance] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-instance] AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq
attribute [-simp] AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp
attribute [-simp] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk
attribute [-simp] ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec
attribute [-simp] ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti
attribute [-simp] PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal
attribute [-simp] AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst
attribute [-simp] NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.eulerChar_mumfordBundle_tensor_pullback_snd_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N) (𝔚 : (pullback f f).OrderedAffineCover) :
    (OModulePresheaf.ofModules (pullback.fst f f ≫ f)
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)).eulerChar 𝔚 =
      (-1) ^ g * ((κ ≫ f).finrank (IsLocalRing.closedPoint K) : ℤ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_eulerChar_mumfordBundle_tensor_pullback_snd_eq_neg_one_pow_mul_finrank_of_forall_iff_isInStabilizer.solution
end
