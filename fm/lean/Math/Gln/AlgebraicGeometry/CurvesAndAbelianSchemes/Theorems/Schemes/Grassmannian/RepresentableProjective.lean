import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Grassmannian.AffineChart
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.OverTotalPresheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Grassmannian.ChartsCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Grassmannian.PluckerEmbedding
section
namespace FermatProofs.S_Module_Grassmannian_exists_chart_equiv_algHom_symmetricAlgebra_quotient

open scoped TensorProduct
open TensorProduct

set_option autoImplicit false

namespace GrassmannianChartSymmetricAlgebra

variable (R : Type) [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {k : ℕ} (x : Fin k → M)
variable (A : Type) [CommRing A] [Algebra R A]

def rels : Set (SymmetricAlgebra R (Fin k → M)) :=
  {a | ∃ i j : Fin k, a = SymmetricAlgebra.ι R (Fin k → M) (Pi.single i (x j)) - if i = j then 1 else 0}

abbrev S : Type := SymmetricAlgebra R (Fin k → M) ⧸ Ideal.span (rels R x)

abbrev HomX : Type :=
  {ψ : M →ₗ[R] (Fin k → A) // ∀ j, ψ (x j) = Pi.single j 1}

variable {R A}

noncomputable def theta (ψ : M →ₗ[R] (Fin k → A)) : (Fin k → M) →ₗ[R] A :=
  LinearMap.lsum R (fun _ : Fin k => M) R fun i => (LinearMap.proj i).comp ψ

lemma theta_single (ψ : M →ₗ[R] (Fin k → A)) (i : Fin k) (m : M) :
    theta ψ (Pi.single i m) = ψ m i := by
  classical
  simp only [theta, LinearMap.lsum_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
    LinearMap.coe_proj, Function.comp_apply, Function.eval]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, Pi.zero_apply])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

lemma lift_theta_mem (ψ : HomX R x A) (a : SymmetricAlgebra R (Fin k → M))
    (ha : a ∈ Ideal.span (rels R x)) : SymmetricAlgebra.lift (theta ψ.1) a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i, j, rfl⟩ := h
    rw [map_sub, SymmetricAlgebra.lift_ι_apply, theta_single, ψ.2 j, Pi.single_apply]
    split_ifs <;> simp
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]

noncomputable def toPt (ψ : HomX R x A) : S R x →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (SymmetricAlgebra.lift (theta ψ.1)) (lift_theta_mem x ψ)

lemma toPt_mk_ι (ψ : HomX R x A) (w : Fin k → M) :
    toPt x ψ (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ w)) = theta ψ.1 w := by
  simp [toPt]

lemma toPt_mk_ι_single (ψ : HomX R x A) (i : Fin k) (m : M) :
    toPt x ψ (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (Pi.single i m))) = ψ.1 m i := by
  rw [toPt_mk_ι, theta_single]

noncomputable def ofPt (g : S R x →ₐ[R] A) : HomX R x A := by
  classical
  refine ⟨LinearMap.pi fun i =>
      (g.comp (Ideal.Quotient.mkₐ R _)).toLinearMap ∘ₗ SymmetricAlgebra.ι R (Fin k → M) ∘ₗ
        LinearMap.single R (fun _ : Fin k => M) i, fun j => ?_⟩
  funext i
  simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.coe_comp, Ideal.Quotient.mkₐ_eq_mk, LinearMap.coe_single]
  have hmem : SymmetricAlgebra.ι R (Fin k → M) (Pi.single i (x j)) - (if i = j then 1 else 0) ∈
      Ideal.span (rels R x) := Ideal.subset_span ⟨i, j, rfl⟩
  have h0 : g (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R (Fin k → M) (Pi.single i (x j)) -
      (if i = j then 1 else 0))) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  rw [map_sub, map_sub, sub_eq_zero] at h0
  rw [h0, Pi.single_apply]
  split_ifs <;> simp

lemma ofPt_apply (g : S R x →ₐ[R] A) (m : M) (i : Fin k) :
    (ofPt x g).1 m i = g (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (Pi.single i m))) := by
  classical
  simp [ofPt]

lemma ofPt_toPt (ψ : HomX R x A) : ofPt x (toPt x ψ) = ψ := by
  apply Subtype.ext
  apply LinearMap.ext
  intro m
  funext i
  rw [ofPt_apply, toPt_mk_ι_single]

lemma toPt_ofPt (g : S R x →ₐ[R] A) : toPt x (ofPt x g) = g := by
  classical
  refine Ideal.Quotient.algHom_ext R (SymmetricAlgebra.algHom_ext ?_)
  refine LinearMap.pi_ext fun i m => ?_
  change toPt x (ofPt x g) (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (Pi.single i m))) =
    g (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (Pi.single i m)))
  rw [toPt_mk_ι, theta_single, ofPt_apply]

noncomputable def homEquivPt : HomX R x A ≃ (S R x →ₐ[R] A) where
  toFun := toPt x
  invFun := ofPt x
  left_inv := ofPt_toPt x
  right_inv := toPt_ofPt x

variable {B : Type} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)

lemma homEquivPt_natural (ψ : HomX R x A) (ψ' : HomX R x B) (h : ∀ m i, ψ'.1 m i = φ (ψ.1 m i)) :
    homEquivPt x ψ' = φ.comp (homEquivPt x ψ) := by
  classical
  refine Ideal.Quotient.algHom_ext R (SymmetricAlgebra.algHom_ext ?_)
  refine LinearMap.pi_ext fun i m => ?_
  change toPt x ψ' (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (Pi.single i m))) =
    φ (toPt x ψ (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (Pi.single i m))))
  rw [toPt_mk_ι_single, toPt_mk_ι_single, h]

end GrassmannianChartSymmetricAlgebra

open GrassmannianChartSymmetricAlgebra in
theorem solution
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (k : ℕ) (x : Fin k → M) :
    ∃ (J : Ideal (SymmetricAlgebra R (Fin k → M)))
      (_ : J = Ideal.span {a | ∃ i j : Fin k,
        a = SymmetricAlgebra.ι R (Fin k → M) (Pi.single i (x j)) - if i = j then 1 else 0})
      (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
        {N : Module.Grassmannian A (A ⊗[R] M) k //
            Function.Bijective fun v : Fin k → A =>
              ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)} ≃
          (SymmetricAlgebra R (Fin k → M) ⧸ J →ₐ[R] A)),
      (∀ (A : Type) [CommRing A] [Algebra R A]
          (N : {N : Module.Grassmannian A (A ⊗[R] M) k //
            Function.Bijective fun v : Fin k → A =>
              ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)})
          (m : M),
          ∑ i, pt A N (Ideal.Quotient.mk J (SymmetricAlgebra.ι R (Fin k → M) (Pi.single i m))) •
              N.1.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i) =
            N.1.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] m)) ∧
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
          (N : {N : Module.Grassmannian A (A ⊗[R] M) k //
            Function.Bijective fun v : Fin k → A =>
              ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)}),
          ∃ h : Function.Bijective fun v : Fin k → B =>
              ∑ i, v i • (Module.Grassmannian.map φ N.1).toSubmodule.mkQ ((1 : B) ⊗ₜ[R] x i),
            pt B ⟨Module.Grassmannian.map φ N.1, h⟩ = φ.comp (pt A N)) := by
  obtain ⟨pt₁, hcoord, -, hnat⟩ := Module.Grassmannian.exists_chart_equiv_linearMap R M k x
  refine ⟨Ideal.span (rels R x), rfl, fun A _ _ => (pt₁ A).trans (homEquivPt (R := R) (A := A) x), ?_, ?_⟩
  · intro A _ _ N m
    have h := hcoord A N m
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    congr 1
    exact toPt_mk_ι_single x (pt₁ A N) i m
  · intro A B _ _ _ _ φ N
    obtain ⟨h, hφ⟩ := hnat A B φ N
    exact ⟨h, homEquivPt_natural x φ (pt₁ A N) (pt₁ B ⟨_, h⟩) hφ⟩
end S_Module_Grassmannian_exists_chart_equiv_algHom_symmetricAlgebra_quotient
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

theorem Module.Grassmannian.exists_chart_equiv_algHom_symmetricAlgebra_quotient
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (k : ℕ) (x : Fin k → M) :
    ∃ (J : Ideal (SymmetricAlgebra R (Fin k → M)))
      (_ : J = Ideal.span {a | ∃ i j : Fin k,
        a = SymmetricAlgebra.ι R (Fin k → M) (Pi.single i (x j)) - if i = j then 1 else 0})
      (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
        {N : Module.Grassmannian A (A ⊗[R] M) k //
            Function.Bijective fun v : Fin k → A =>
              ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)} ≃
          (SymmetricAlgebra R (Fin k → M) ⧸ J →ₐ[R] A)),
      (∀ (A : Type) [CommRing A] [Algebra R A]
          (N : {N : Module.Grassmannian A (A ⊗[R] M) k //
            Function.Bijective fun v : Fin k → A =>
              ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)})
          (m : M),
          ∑ i, pt A N (Ideal.Quotient.mk J (SymmetricAlgebra.ι R (Fin k → M) (Pi.single i m))) •
              N.1.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i) =
            N.1.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] m)) ∧
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
          (N : {N : Module.Grassmannian A (A ⊗[R] M) k //
            Function.Bijective fun v : Fin k → A =>
              ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)}),
          ∃ h : Function.Bijective fun v : Fin k → B =>
              ∑ i, v i • (Module.Grassmannian.map φ N.1).toSubmodule.mkQ ((1 : B) ⊗ₜ[R] x i),
            pt B ⟨Module.Grassmannian.map φ N.1, h⟩ = φ.comp (pt A N)) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Grassmannian_exists_chart_equiv_algHom_symmetricAlgebra_quotient.solution
end
section
namespace FermatProofs.S_Module_Grassmannian_existsUnique_forall_map_toAlgHom_eq_of_isLocalization_away

open scoped TensorProduct
open TensorProduct

set_option autoImplicit false

namespace GrassmannianZariskiSheaf

variable (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]

section structureMap

variable (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B]

noncomputable def l : A ⊗[R] M →ₗ[A] B ⊗[R] M :=
  AlgebraTensorModule.rTensor R M (Algebra.linearMap A B)

@[scoped simp] lemma l_tmul (a : A) (m : M) : l R M A B (a ⊗ₜ[R] m) = algebraMap A B a ⊗ₜ[R] m := by
  simp [l]

scoped instance (S : Submonoid A) [IsLocalization S B] : IsLocalizedModule S (l R M A B) := by
  unfold l; infer_instance

lemma baseChangeMkQ_l (N : Submodule A (A ⊗[R] M)) (m : A ⊗[R] M) :
    Module.Grassmannian.baseChangeMkQ B N (l R M A B m) = (1 : B) ⊗ₜ[A] N.mkQ m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [l_tmul, Module.Grassmannian.baseChangeMkQ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul,
      Algebra.algebraMap_eq_smul_one, smul_tmul, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, tmul_add]

variable {A B} in

lemma map_toSubmodule' {k : ℕ} (f : A →ₐ[R] B) (hf : ∀ a, algebraMap A B a = f a)
    (N : Module.Grassmannian A (A ⊗[R] M) k) :
    (Module.Grassmannian.map f N).toSubmodule =
      LinearMap.ker (Module.Grassmannian.baseChangeMkQ B N.toSubmodule) := by
  have h : ‹Algebra A B› = f.toAlgebra :=
    Algebra.algebra_ext _ _ fun a => by rw [hf]; rfl
  subst h
  exact Module.Grassmannian.map_toSubmodule f N

lemma ker_baseChangeMkQ_eq_localized' (S : Submonoid A) [IsLocalization S B]
    (N : Submodule A (A ⊗[R] M)) :
    LinearMap.ker (Module.Grassmannian.baseChangeMkQ B N) = N.localized' B S (l R M A B) := by
  have key : (Module.Grassmannian.baseChangeMkQ B N).restrictScalars A =
      IsLocalizedModule.map S (l R M A B) (TensorProduct.mk A B ((A ⊗[R] M) ⧸ N) 1) N.mkQ := by
    apply IsLocalizedModule.linearMap_ext S (l R M A B) (TensorProduct.mk A B ((A ⊗[R] M) ⧸ N) 1)
    rw [IsLocalizedModule.map_comp]
    refine LinearMap.ext fun m => ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, baseChangeMkQ_l]
    rfl
  apply Submodule.restrictScalars_injective A
  rw [← LinearMap.ker_restrictScalars, key,
    LinearMap.ker_localizedMap_eq_localized'_ker B S (l R M A B)
      (TensorProduct.mk A B ((A ⊗[R] M) ⧸ N) 1) N.mkQ, Submodule.ker_mkQ]

end structureMap

section tower

variable (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
  [Algebra R C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  [IsScalarTower R A B] [IsScalarTower R B C] [IsScalarTower R A C]

lemma l_l (m : A ⊗[R] M) : l R M B C (l R M A B m) = l R M A C m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

end tower

section glue

variable {k : ℕ}
variable (A : Type) [CommRing A] [Algebra R A] {n : ℕ} (f : Fin n → A)
  (B : Fin n → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
  [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)]
  (N : ∀ i, Module.Grassmannian (B i) (B i ⊗[R] M) k)

def Cocycle : Prop :=
  ∀ (i j : Fin n) (C : Type) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
    [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
    Module.Grassmannian.map (ρ₁.restrictScalars R) (N i) =
      Module.Grassmannian.map (ρ₂.restrictScalars R) (N j)

variable {A f B N}

lemma exists_pow_smul_mem (hN : Cocycle R M A f B N) (i j : Fin n) (m : A ⊗[R] M)
    (hm : l R M A (B i) m ∈ (N i).toSubmodule) :
    ∃ a : ℕ, l R M A (B j) (f i ^ a • m) ∈ (N j).toSubmodule := by
  let C := Localization.Away (algebraMap A (B j) (f i))
  have hu : ∀ y : Submonoid.powers (f i), IsUnit (Algebra.ofId A C y) := by
    rintro ⟨_, a, rfl⟩
    rw [map_pow]
    refine IsUnit.pow _ ?_
    rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply A (B j) C]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap A (B j) (f i))
  let ρ₁ : B i →ₐ[A] C := IsLocalization.liftAlgHom (M := Submonoid.powers (f i)) hu
  let ρ₂ : B j →ₐ[A] C := IsScalarTower.toAlgHom A (B j) C
  have hcoc := hN i j C ρ₁ ρ₂
  have h1 : l R M A C m ∈
      (Module.Grassmannian.map (ρ₁.restrictScalars R) (N i)).toSubmodule := by
    letI : Algebra (B i) C := (ρ₁.restrictScalars R).toAlgebra
    haveI : IsScalarTower R (B i) C :=
      IsScalarTower.of_algebraMap_eq' (ρ₁.restrictScalars R).comp_algebraMap.symm
    haveI : IsScalarTower A (B i) C :=
      IsScalarTower.of_algebraMap_eq fun a => (ρ₁.commutes a).symm
    rw [map_toSubmodule' R M (ρ₁.restrictScalars R) (fun _ => rfl), LinearMap.mem_ker,
      ← l_l R M A (B i) C, baseChangeMkQ_l]
    have : (N i).toSubmodule.mkQ (l R M A (B i) m) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hm
    rw [this, tmul_zero]
  rw [hcoc, map_toSubmodule' R M (ρ₂.restrictScalars R) (fun _ => rfl), LinearMap.mem_ker,
    ← l_l R M A (B j) C, baseChangeMkQ_l] at h1
  obtain ⟨⟨_, a, rfl⟩, ha⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (algebraMap A (B j) (f i)))
      (TensorProduct.mk (B j) C ((B j ⊗[R] M) ⧸ (N j).toSubmodule) 1)).mp h1
  refine ⟨a, ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, map_smul, Submodule.Quotient.mk_smul]
  simpa [Submonoid.mk_smul, ← map_pow, algebraMap_smul] using ha

variable (A B N) in

noncomputable def glued : Submodule A (A ⊗[R] M) :=
  ⨅ i, ((N i).toSubmodule.restrictScalars A).comap (l R M A (B i))

lemma mem_glued {m : A ⊗[R] M} :
    m ∈ glued R M A B N ↔ ∀ i, l R M A (B i) m ∈ (N i).toSubmodule := by
  simp [glued, Submodule.mem_iInf]

lemma localized'_glued (hN : Cocycle R M A f B N) (i : Fin n) :
    (glued R M A B N).localized' (B i) (Submonoid.powers (f i)) (l R M A (B i)) =
      (N i).toSubmodule := by
  apply le_antisymm
  · rw [Submodule.localized'_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact (mem_glued R M).mp hm i
  · intro y hy
    obtain ⟨⟨m, s⟩, rfl⟩ :=
      IsLocalizedModule.mk'_surjective (Submonoid.powers (f i)) (l R M A (B i)) y
    simp only [Function.uncurry_apply_pair] at hy ⊢
    have hlm : l R M A (B i) m ∈ (N i).toSubmodule := by
      rw [← IsLocalizedModule.mk'_cancel' (l R M A (B i)) m s]
      exact Submodule.smul_of_tower_mem _ s hy
    choose a ha using fun j => exists_pow_smul_mem R M hN i j m hlm
    let e : ℕ := Finset.univ.sup a
    have hmem : f i ^ e • m ∈ glued R M A B N := by
      rw [mem_glued]
      intro j
      have : f i ^ e • m = f i ^ (e - a j) • (f i ^ a j • m) := by
        rw [smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ j))]
      rw [this, map_smul]
      exact Submodule.smul_of_tower_mem _ _ (ha j)
    let t : Submonoid.powers (f i) := ⟨f i ^ e, e, rfl⟩
    refine ⟨f i ^ e • m, hmem, t * s, ?_⟩
    rw [← IsLocalizedModule.mk'_cancel_left (l R M A (B i)) m t s]
    rfl

variable (A B N) in

abbrev Q0 : Type := (A ⊗[R] M) ⧸ glued R M A B N

noncomputable def gq (hN : Cocycle R M A f B N) (i : Fin n) :
    Q0 R M A B N →ₗ[A] (B i ⊗[R] M) ⧸ (N i).toSubmodule :=
  ((Submodule.quotEquivOfEq _ _ (localized'_glued R M hN i)).restrictScalars A).toLinearMap ∘ₗ
    (glued R M A B N).toLocalizedQuotient' (B i) (Submonoid.powers (f i)) (l R M A (B i))

scoped instance (hN : Cocycle R M A f B N) (i : Fin n) :
    IsLocalizedModule (Submonoid.powers (f i)) (gq R M hN i) := by
  unfold gq; infer_instance

variable (f) in

noncomputable def idx (r : Set.range f) : Fin n := r.2.choose

omit [CommRing A] in
omit [CommRing A] in
lemma f_idx (r : Set.range f) : f (idx f r) = r.1 := r.2.choose_spec

lemma away_idx (r : Set.range f) : IsLocalization.Away r.1 (B (idx f r)) := by
  rw [← f_idx r]; infer_instance

lemma isLocalizedModule_idx (hN : Cocycle R M A f B N) (r : Set.range f) :
    IsLocalizedModule (Submonoid.powers r.1) (gq R M hN (idx f r)) := by
  rw [← f_idx r]; infer_instance

lemma isLocalizedModule_l_idx (r : Set.range f) :
    IsLocalizedModule (Submonoid.powers r.1) (l R M A (B (idx f r))) := by
  rw [← f_idx r]; infer_instance

lemma finite_gluedQuotient (hf : Ideal.span (Set.range f) = ⊤) (hN : Cocycle R M A f B N) :
    Module.Finite A (Q0 R M A B N) := by
  haveI := fun r => away_idx (f := f) (B := B) r
  haveI := isLocalizedModule_idx R M hN
  exact Module.Finite.of_localizationSpan' (Set.range f) hf
    (Rₚ := fun r => B (idx f r)) (Mₚ := fun r => (B (idx f r) ⊗[R] M) ⧸ (N (idx f r)).toSubmodule)
    (fun r => gq R M hN (idx f r)) fun r => inferInstance

lemma finitePresentation_gluedQuotient (hf : Ideal.span (Set.range f) = ⊤) (hN : Cocycle R M A f B N) :
    Module.FinitePresentation A (Q0 R M A B N) := by
  haveI := fun r => away_idx (f := f) (B := B) r
  haveI := isLocalizedModule_idx R M hN
  exact Module.FinitePresentation.of_localizationSpan' (Set.range f) hf
    (Rₚ := fun r => B (idx f r)) (Mₚ := fun r => (B (idx f r) ⊗[R] M) ⧸ (N (idx f r)).toSubmodule)
    (fun r => gq R M hN (idx f r)) fun r => Module.finitePresentation_of_projective _ _

lemma exists_not_mem (hf : Ideal.span (Set.range f) = ⊤) (p : PrimeSpectrum A) :
    ∃ i, f i ∉ p.asIdeal := by
  by_contra! h
  apply p.2.ne_top
  rw [eq_top_iff, ← hf, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact h i

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
lemma projective_localizedModule (hN : Cocycle R M A f B N) (i : Fin n) :
    Module.Projective (Localization.Away (f i)) (LocalizedModule.Away (f i) (Q0 R M A B N)) := by
  set e := (IsLocalization.algEquiv (Submonoid.powers (f i)) (B i)
    (Localization.Away (f i))).toRingEquiv
  refine Module.Projective.of_equiv (M := (B i ⊗[R] M) ⧸ (N i).toSubmodule) (R := B i) (σ := e)
    { __ := IsLocalizedModule.linearEquiv (Submonoid.powers (f i)) (gq R M hN i)
        (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) (Q0 R M A B N))
      map_smul' := ?_ }
  intro r m
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (f i)) r
  apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) (Q0 R M A B N)) s)).1
  dsimp [e]
  simp only [← map_smul, ← smul_assoc, IsLocalization.smul_mk'_self, algebraMap_smul,
    IsLocalization.map_id_mk', AlgEquiv.commutes]

lemma projective_gluedQuotient (hf : Ideal.span (Set.range f) = ⊤) (hN : Cocycle R M A f B N) :
    Module.Projective A (Q0 R M A B N) := by
  haveI := finitePresentation_gluedQuotient R M hf hN
  rw [← Module.freeLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro p
  obtain ⟨i, hi⟩ := exists_not_mem hf p
  exact Module.basicOpen_subset_freeLocus_iff.mpr (projective_localizedModule R M hN i) hi

noncomputable def baseChangeEquiv (hN : Cocycle R M A f B N) (i : Fin n) :
    B i ⊗[A] Q0 R M A B N ≃ₗ[B i] (B i ⊗[R] M) ⧸ (N i).toSubmodule :=
  (IsLocalizedModule.linearEquiv (Submonoid.powers (f i))
      (TensorProduct.mk A (B i) (Q0 R M A B N) 1) (gq R M hN i)).extendScalarsOfIsLocalization
    (Submonoid.powers (f i)) (B i)

lemma rankAtStalk_gluedQuotient (hf : Ideal.span (Set.range f) = ⊤) (hN : Cocycle R M A f B N)
    (p : PrimeSpectrum A) : Module.rankAtStalk (Q0 R M A B N) p = k := by
  haveI := projective_gluedQuotient R M hf hN
  haveI := finite_gluedQuotient R M hf hN
  obtain ⟨i, hi⟩ := exists_not_mem hf p
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (B i))) := by
    rw [PrimeSpectrum.localization_away_comap_range (B i) (f i)]
    exact hi
  rw [← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_of_equiv (baseChangeEquiv R M hN i),
    (N i).rankAtStalk_eq q]

noncomputable def gluedGr (hf : Ideal.span (Set.range f) = ⊤) (hN : Cocycle R M A f B N) :
    Module.Grassmannian A (A ⊗[R] M) k where
  toSubmodule := glued R M A B N
  finite_quotient := finite_gluedQuotient R M hf hN
  projective_quotient := projective_gluedQuotient R M hf hN
  rankAtStalk_eq := rankAtStalk_gluedQuotient R M hf hN

end glue

end GrassmannianZariskiSheaf
p2m_reactivate "FermatProofs.S_Module_Grassmannian_existsUnique_forall_map_toAlgHom_eq_of_isLocalization_away.GrassmannianZariskiSheaf"

open GrassmannianZariskiSheaf in
theorem solution
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (k : ℕ)
    (A : Type) [CommRing A] [Algebra R A] (n : ℕ) (f : Fin n → A) (hf : Ideal.span (Set.range f) = ⊤)
    (B : Fin n → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
    [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)]
    (N : ∀ i, Module.Grassmannian (B i) (B i ⊗[R] M) k)
    (hN : ∀ (i j : Fin n) (C : Type) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
        [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
        Module.Grassmannian.map (ρ₁.restrictScalars R) (N i) =
          Module.Grassmannian.map (ρ₂.restrictScalars R) (N j)) :
    ∃! N₀ : Module.Grassmannian A (A ⊗[R] M) k,
      ∀ i, Module.Grassmannian.map (IsScalarTower.toAlgHom R A (B i)) N₀ = N i := by
  have hN' : Cocycle R M A f B N := hN

  have key : ∀ (N₀ : Module.Grassmannian A (A ⊗[R] M) k) (i : Fin n) (S : Submonoid A)
      [IsLocalization S (B i)],
      (Module.Grassmannian.map (IsScalarTower.toAlgHom R A (B i)) N₀).toSubmodule =
        N₀.toSubmodule.localized' (B i) S (l R M A (B i)) := fun N₀ i S _ => by
    rw [map_toSubmodule' R M (IsScalarTower.toAlgHom R A (B i)) (fun _ => rfl),
      ker_baseChangeMkQ_eq_localized' R M A (B i) S]
  have hglued : ∀ i, Module.Grassmannian.map (IsScalarTower.toAlgHom R A (B i))
      (gluedGr R M hf hN') = N i := fun i => by
    ext1
    rw [key _ i (Submonoid.powers (f i))]
    exact localized'_glued R M hN' i
  refine ⟨gluedGr R M hf hN', hglued, fun N₀ h => ?_⟩
  ext1
  haveI := fun r => away_idx (f := f) (B := B) r
  haveI := fun r => isLocalizedModule_l_idx R M (f := f) (B := B) r
  refine Submodule.eq_of_isLocalized'_span (Set.range f) hf (fun r => B (idx f r))
    (fun r => B (idx f r) ⊗[R] M) (fun r => l R M A (B (idx f r))) fun r => ?_
  rw [← key N₀ (idx f r) (Submonoid.powers r.1), ← key (gluedGr R M hf hN') (idx f r)
    (Submonoid.powers r.1), h, hglued]
end S_Module_Grassmannian_existsUnique_forall_map_toAlgHom_eq_of_isLocalization_away
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

theorem Module.Grassmannian.existsUnique_forall_map_toAlgHom_eq_of_isLocalization_away
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (k : ℕ)
    (A : Type) [CommRing A] [Algebra R A] (n : ℕ) (f : Fin n → A) (hf : Ideal.span (Set.range f) = ⊤)
    (B : Fin n → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
    [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)]
    (N : ∀ i, Module.Grassmannian (B i) (B i ⊗[R] M) k)
    (hN : ∀ (i j : Fin n) (C : Type) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
        [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
        Module.Grassmannian.map (ρ₁.restrictScalars R) (N i) =
          Module.Grassmannian.map (ρ₂.restrictScalars R) (N j)) :
    ∃! N₀ : Module.Grassmannian A (A ⊗[R] M) k,
      ∀ i, Module.Grassmannian.map (IsScalarTower.toAlgHom R A (B i)) N₀ = N i := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Grassmannian_existsUnique_forall_map_toAlgHom_eq_of_isLocalization_away.solution
end
section
namespace FermatProofs.S_Module_Grassmannian_exists_isOpen_forall_bijective_map_iff_range_comap_subset

open scoped TensorProduct
open TensorProduct

set_option autoImplicit false

namespace GrassmannianOpenCondition

lemma bijective_of_surjective_of_rankAtStalk (B P : Type) [CommRing B] [AddCommGroup P] [Module B P]
    [Module.Finite B P] [Module.Projective B P] (k : ℕ) (hk : ∀ p, Module.rankAtStalk (R := B) P p = k)
    (g : (Fin k → B) →ₗ[B] P) (hg : Function.Surjective g) : Function.Bijective g := by
  refine ⟨?_, hg⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  obtain ⟨e, he₁, -⟩ := (LinearMap.exact_subtype_ker_map g).splitSurjectiveEquiv
    (Submodule.injective_subtype _) ⟨s, hs⟩

  let π : (Fin k → B) →ₗ[B] LinearMap.ker g := LinearMap.fst B _ P ∘ₗ e.toLinearMap
  have hπ : π ∘ₗ (LinearMap.ker g).subtype = LinearMap.id := by
    rw [he₁]
    ext x
    simp [π]
  haveI : Module.Projective B (LinearMap.ker g) := Module.Projective.of_split _ _ hπ
  haveI : Module.Finite B (LinearMap.ker g) :=
    Module.Finite.of_surjective π (fun x => ⟨x, LinearMap.congr_fun hπ x⟩)
  have hr : Module.rankAtStalk (R := B) (LinearMap.ker g) = 0 := by
    funext p
    haveI : Nontrivial B := by
      by_contra h
      haveI := not_nontrivial_iff_subsingleton.mp h
      exact IsEmpty.false p
    have h1 := congrFun (Module.rankAtStalk_eq_of_equiv e) p
    rw [Module.rankAtStalk_prod, Pi.add_apply, hk, Module.rankAtStalk_eq_finrank_of_free,
      Module.finrank_fin_fun] at h1
    change k = _ + k at h1
    simp only [Pi.zero_apply]
    omega
  have hbot : LinearMap.ker g = ⊥ := by
    have hsub := Module.rankAtStalk_eq_zero_iff_subsingleton.mp hr
    rw [eq_bot_iff]
    intro x hx
    have := Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker g) 0
    simpa using congrArg Subtype.val this
  exact LinearMap.ker_eq_bot.mp hbot

lemma subsingleton_tensor (R S T : Type) [CommRing R] [AddCommGroup S] [Module R S] [AddCommGroup T]
    [Module R T] [Subsingleton T] : Subsingleton (S ⊗[R] T) := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ z : S ⊗[R] T, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m n => rw [Subsingleton.elim n 0, tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h a, h b]

variable (R : Type) [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {k : ℕ} (x : Fin k → M)
variable {A : Type} [CommRing A] [Algebra R A] (N : Module.Grassmannian A (A ⊗[R] M) k)

abbrev Q : Type := (A ⊗[R] M) ⧸ N.toSubmodule

def q0 (i : Fin k) : Q R N := N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)

def W : Submodule A (Q R N) := Submodule.span A (Set.range (q0 R x N))

abbrev K : Type := Q R N ⧸ W R x N

def U : Set (PrimeSpectrum A) :=
  (PrimeSpectrum.zeroLocus (Module.annihilator A (K R x N) : Set A))ᶜ

lemma isOpen_U : IsOpen (U R x N) := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

lemma mem_U {p : PrimeSpectrum A} : p ∈ U R x N ↔ ¬ Module.annihilator A (K R x N) ≤ p.asIdeal := by
  simp [U, PrimeSpectrum.mem_zeroLocus]

section baseChange

variable (B : Type) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

omit [Algebra R B] [IsScalarTower R A B] in

lemma span_tmul_eq_top_iff :
    Submodule.span B (Set.range fun i => (1 : B) ⊗ₜ[A] q0 R x N i) = ⊤ ↔
      Subsingleton (B ⊗[A] K R x N) := by
  have hexact := lTensor_exact B (LinearMap.exact_subtype_mkQ (W R x N)) (Submodule.mkQ_surjective _)
  have hsurj := LinearMap.lTensor_surjective B (Submodule.mkQ_surjective (W R x N))
  have hrange : LinearMap.range (LinearMap.lTensor B (W R x N).subtype) =
      (Submodule.span B (Set.range fun i => (1 : B) ⊗ₜ[A] q0 R x N i)).restrictScalars A := by
    have h1 : LinearMap.range (LinearMap.lTensor B (W R x N).subtype) =
        ((W R x N).baseChange B).restrictScalars A := by
      ext z
      simp only [Submodule.baseChange, LinearMap.mem_range, Submodule.restrictScalars_mem]
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y, by rw [LinearMap.baseChange_eq_ltensor]⟩
      · rintro ⟨y, rfl⟩; exact ⟨y, by rw [LinearMap.baseChange_eq_ltensor]⟩
    rw [h1, W, Submodule.baseChange_span, ← Set.range_comp]
    rfl
  constructor
  · intro htop
    have hzero : ∀ z, LinearMap.lTensor B (W R x N).mkQ z = 0 := fun z => by
      have hz : z ∈ LinearMap.range (LinearMap.lTensor B (W R x N).subtype) := by
        rw [hrange, htop]; trivial
      exact (hexact z).mpr (LinearMap.mem_range.mp hz)
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    rw [hzero, hzero]
  · intro hsub
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ LinearMap.range (LinearMap.lTensor B (W R x N).subtype) :=
      LinearMap.mem_range.mpr ((hexact z).mp (Subsingleton.elim _ _))
    rw [hrange] at hz
    exact hz

omit [Algebra R B] [IsScalarTower R A B] in

lemma subsingleton_iff_forall_mem_U :
    Subsingleton (B ⊗[A] K R x N) ↔
      ∀ q : PrimeSpectrum B, PrimeSpectrum.comap (algebraMap A B) q ∈ U R x N := by
  constructor
  · intro hs q
    rw [mem_U]
    intro hle
    set p := PrimeSpectrum.comap (algebraMap A B) q with hp_def
    have hp : p ∈ Module.support A (K R x N) := Module.mem_support_iff_of_finite.mpr hle
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
    let L := q.asIdeal.ResidueField
    have h1 : p.asIdeal ≤ RingHom.ker (Algebra.ofId A L) := fun a ha => by
      rw [RingHom.mem_ker]
      change algebraMap B L (algebraMap A B a) = 0
      rw [Ideal.algebraMap_residueField_eq_zero]
      exact ha
    have h2 : p.asIdeal.primeCompl ≤ (IsUnit.submonoid L).comap (Algebra.ofId A L) := fun a ha => by
      change IsUnit (algebraMap B L (algebraMap A B a))
      rw [isUnit_iff_ne_zero, Ne, Ideal.algebraMap_residueField_eq_zero]
      exact ha
    let τ : p.asIdeal.ResidueField →ₐ[A] L := Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId A L) h1 h2
    letI : Algebra p.asIdeal.ResidueField L := τ.toRingHom.toAlgebra
    haveI : IsScalarTower A p.asIdeal.ResidueField L :=
      IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
    haveI : Nontrivial (L ⊗[p.asIdeal.ResidueField] (p.asIdeal.ResidueField ⊗[A] K R x N)) :=
      inferInstance
    have e1 := AlgebraTensorModule.cancelBaseChange A p.asIdeal.ResidueField L L (K R x N)
    have e2 := AlgebraTensorModule.cancelBaseChange A B L L (K R x N)
    haveI : Subsingleton (L ⊗[B] (B ⊗[A] K R x N)) := subsingleton_tensor _ _ _
    haveI : Subsingleton (L ⊗[A] K R x N) := e2.symm.toEquiv.subsingleton
    haveI : Subsingleton (L ⊗[p.asIdeal.ResidueField] (p.asIdeal.ResidueField ⊗[A] K R x N)) :=
      e1.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton
      (L ⊗[p.asIdeal.ResidueField] (p.asIdeal.ResidueField ⊗[A] K R x N))
  · intro h
    by_contra hnt
    rw [not_subsingleton_iff_nontrivial] at hnt
    have hJ : Module.annihilator B (B ⊗[A] K R x N) ≠ ⊤ := by
      rw [Ne, Module.annihilator_eq_top_iff, ← not_nontrivial_iff_subsingleton]
      exact fun h' => h' hnt
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hJ
    have := h ⟨m, hm.isPrime⟩
    rw [mem_U] at this
    apply this
    intro a ha
    change algebraMap A B a ∈ m
    apply hJm
    rw [Module.mem_annihilator]
    intro z
    rw [algebraMap_smul]
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero]
    | tmul b y => rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, Module.mem_annihilator.mp ha y,
        tmul_zero]
    | add u v hu hv => rw [smul_add, hu, hv, add_zero]

lemma exists_equiv (f : A →ₐ[R] B) (hf : ∀ a, algebraMap A B a = f a) :
    ∃ e : ((B ⊗[R] M) ⧸ (Module.Grassmannian.map f N).toSubmodule) ≃ₗ[B] B ⊗[A] Q R N,
      ∀ i, e ((Module.Grassmannian.map f N).toSubmodule.mkQ ((1 : B) ⊗ₜ[R] x i)) =
        (1 : B) ⊗ₜ[A] q0 R x N i := by
  have h : (Module.Grassmannian.map f N).toSubmodule =
      LinearMap.ker (Module.Grassmannian.baseChangeMkQ B N.toSubmodule) := by
    have h' : ‹Algebra A B› = f.toAlgebra := Algebra.algebra_ext _ _ fun a => by rw [hf]; rfl
    subst h'
    exact Module.Grassmannian.map_toSubmodule f N
  refine ⟨Submodule.quotEquivOfEq _ _ h ≪≫ₗ Module.Grassmannian.baseChangeMkQEquiv N.toSubmodule,
    fun i => ?_⟩
  rw [LinearEquiv.trans_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
    Module.Grassmannian.baseChangeMkQEquiv,
    LinearMap.quotKerEquivOfSurjective_apply_mk, Module.Grassmannian.baseChangeMkQ,
    LinearMap.comp_apply, LinearEquiv.coe_coe, AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearMap.baseChange_tmul]
  rfl

lemma bijective_iff (f : A →ₐ[R] B) (hf : ∀ a, algebraMap A B a = f a) :
    (Function.Bijective fun v : Fin k → B =>
        ∑ i, v i • (Module.Grassmannian.map f N).toSubmodule.mkQ ((1 : B) ⊗ₜ[R] x i)) ↔
      Submodule.span B (Set.range fun i => (1 : B) ⊗ₜ[A] q0 R x N i) = ⊤ := by
  obtain ⟨e, he⟩ := exists_equiv R x N B f hf
  let N' := Module.Grassmannian.map f N
  let c : (Fin k → B) →ₗ[B] (B ⊗[R] M) ⧸ N'.toSubmodule :=
    Fintype.linearCombination B fun i => N'.toSubmodule.mkQ ((1 : B) ⊗ₜ[R] x i)
  have hc : ⇑c = fun v : Fin k → B => ∑ i, v i • N'.toSubmodule.mkQ ((1 : B) ⊗ₜ[R] x i) := rfl
  rw [← hc]
  have hr : (e : _ → _) '' Set.range (fun i => N'.toSubmodule.mkQ ((1 : B) ⊗ₜ[R] x i)) =
      Set.range (fun i => (1 : B) ⊗ₜ[A] q0 R x N i) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact he i
  have hspan : Function.Surjective c ↔
      Submodule.span B (Set.range fun i => (1 : B) ⊗ₜ[A] q0 R x N i) = ⊤ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination,
      ← map_eq_top_iff (Submodule.orderIsoMapComap e), Submodule.orderIsoMapComap_apply,
      Submodule.map_span, ← hr]
    rfl
  constructor
  · exact fun hb => hspan.mp hb.2
  · intro htop
    exact bijective_of_surjective_of_rankAtStalk B _ k N'.rankAtStalk_eq c (hspan.mpr htop)

end baseChange

end GrassmannianOpenCondition

open GrassmannianOpenCondition in
theorem solution
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (k : ℕ) (x : Fin k → M)
    (A : Type) [CommRing A] [Algebra R A] (N : Module.Grassmannian A (A ⊗[R] M) k) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
      ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
        (Function.Bijective fun v : Fin k → B =>
            ∑ i, v i • (Module.Grassmannian.map φ N).toSubmodule.mkQ ((1 : B) ⊗ₜ[R] x i)) ↔
          Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U := by
  refine ⟨U R x N, isOpen_U R x N, fun B _ _ φ => ?_⟩
  letI : Algebra A B := φ.toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  rw [Set.range_subset_iff, show φ.toRingHom = algebraMap A B from rfl,
    ← subsingleton_iff_forall_mem_U R x N B, ← span_tmul_eq_top_iff R x N B,
    bijective_iff R x N B φ (fun _ => rfl)]
end S_Module_Grassmannian_exists_isOpen_forall_bijective_map_iff_range_comap_subset
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

theorem Module.Grassmannian.exists_isOpen_forall_bijective_map_iff_range_comap_subset
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (k : ℕ) (x : Fin k → M)
    (A : Type) [CommRing A] [Algebra R A] (N : Module.Grassmannian A (A ⊗[R] M) k) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
      ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
        (Function.Bijective fun v : Fin k → B =>
            ∑ i, v i • (Module.Grassmannian.map φ N).toSubmodule.mkQ ((1 : B) ⊗ₜ[R] x i)) ↔
          Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Grassmannian_exists_isOpen_forall_bijective_map_iff_range_comap_subset.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away

set_option autoImplicit false

p2m_open "CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits"

namespace ZariskiSheafExtension

structure Datum (R : Type) [CommRing R] where
  F : ∀ (A : Type) [CommRing A] [Algebra R A], Type
  Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
    (A →ₐ[R] B) → F A → F B
  Fmap_id : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s
  Fmap_comp : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
    Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s)

namespace Datum

variable {R : Type} [CommRing R] (D : Datum R)

def IsSheaf : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A] (n : ℕ) (f : Fin n → A),
    Ideal.span (Set.range f) = ⊤ →
    ∀ (B : Fin n → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
      [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)] (s : ∀ i, D.F (B i)),
    (∀ (i j : Fin n) (C : Type) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
        [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
        D.Fmap _ _ (ρ₁.restrictScalars R) (s i) = D.Fmap _ _ (ρ₂.restrictScalars R) (s j)) →
    ∃! s₀ : D.F A, ∀ i, D.Fmap _ _ (IsScalarTower.toAlgHom R A (B i)) s₀ = s i

abbrev F' (A : Type) [CommRing A] (i : Algebra R A) : Type := @Datum.F R _ D A _ i

abbrev am {A : Type} [CommRing A] (i : Algebra R A) (r : R) : A := @algebraMap R A _ _ i r

def mkₐ {A B : Type} [CommRing A] [CommRing B] (iA : Algebra R A) (iB : Algebra R B) (g : A →+* B)
    (hg : ∀ r, g (am iA r) = am iB r) : @AlgHom R A B _ _ _ iA iB :=
  @AlgHom.mk R A B _ _ _ iA iB g hg

@[scoped simp] lemma mkₐ_apply {A B : Type} [CommRing A] [CommRing B] (iA : Algebra R A) (iB : Algebra R B)
    (g : A →+* B) (hg : ∀ r, g (am iA r) = am iB r) (a : A) : mkₐ iA iB g hg a = g a := rfl

def T {A B : Type} [CommRing A] [CommRing B] (iA : Algebra R A) (iB : Algebra R B) (g : A →+* B)
    (hg : ∀ r, g (am iA r) = am iB r) : D.F' A iA → D.F' B iB :=
  @Datum.Fmap R _ D A B _ _ iA iB (mkₐ iA iB g hg)

lemma Fmap_eq_T {A B : Type} [CommRing A] [CommRing B] {iA : Algebra R A} {iB : Algebra R B}
    (f : @AlgHom R A B _ _ _ iA iB) (x : D.F' A iA) :
    @Datum.Fmap R _ D A B _ _ iA iB f x = D.T iA iB f.toRingHom (@AlgHom.commutes R A B _ _ _ iA iB f) x :=
  rfl

lemma T_id {A : Type} [CommRing A] (iA : Algebra R A) (hg : ∀ r, RingHom.id A (am iA r) = am iA r)
    (x : D.F' A iA) : D.T iA iA (RingHom.id A) hg x = x :=
  @Datum.Fmap_id R _ D A _ iA x

lemma T_T {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (iA : Algebra R A) (iB : Algebra R B)
    (iC : Algebra R C) (g : A →+* B) (hg : ∀ r, g (am iA r) = am iB r) (g' : B →+* C)
    (hg' : ∀ r, g' (am iB r) = am iC r) (x : D.F' A iA) :
    D.T iB iC g' hg' (D.T iA iB g hg x) =
      D.T iA iC (g'.comp g) (fun r => by rw [RingHom.comp_apply, hg, hg']) x :=
  (@Datum.Fmap_comp R _ D A B C _ _ _ iA iB iC (mkₐ iA iB g hg) (mkₐ iB iC g' hg') x).symm

lemma T_congr {A B : Type} [CommRing A] [CommRing B] (iA : Algebra R A) (iB : Algebra R B)
    {g g' : A →+* B} (h : g = g') (hg : ∀ r, g (am iA r) = am iB r)
    (hg' : ∀ r, g' (am iA r) = am iB r) (x : D.F' A iA) : D.T iA iB g hg x = D.T iA iB g' hg' x := by
  subst h; rfl

lemma T_comp_eq {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {iA : Algebra R A}
    {iB : Algebra R B} {iC : Algebra R C} {g : A →+* B} {hg : ∀ r, g (am iA r) = am iB r} {g' : B →+* C}
    {hg' : ∀ r, g' (am iB r) = am iC r} {g'' : A →+* C} (h : g'.comp g = g'') (x : D.F' A iA) :
    D.T iB iC g' hg' (D.T iA iB g hg x) =
      D.T iA iC g'' (fun r => by subst h; rw [RingHom.comp_apply, hg, hg']) x := by
  rw [T_T]; exact D.T_congr _ _ h _ _ x

lemma T_eq_self {A : Type} [CommRing A] {iA : Algebra R A} {g : A →+* A} (h : g = RingHom.id A)
    (hg : ∀ r, g (am iA r) = am iA r) (x : D.F' A iA) : D.T iA iA g hg x = x := by
  subst h; exact D.T_id iA hg x

@[scoped ext (flat := false)]
structure Tot (A : CommRingCat.{0}) : Type where
  φ : CommRingCat.of R ⟶ A
  val : D.F' A φ.hom.toAlgebra

namespace Tot

variable {D}

def out {A : CommRingCat.{0}} (t : D.Tot A) (i : Algebra R A) (h : ∀ r, t.φ.hom r = am i r) : D.F' A i :=
  D.T t.φ.hom.toAlgebra i (RingHom.id A) (fun r => h r) t.val

lemma out_self {A : CommRingCat.{0}} (t : D.Tot A) (h : ∀ r, t.φ.hom r = am t.φ.hom.toAlgebra r) :
    t.out _ h = t.val :=
  D.T_id _ _ _

lemma out_congr {A : CommRingCat.{0}} {t t' : D.Tot A} (e : t = t') (i : Algebra R A)
    (h : ∀ r, t.φ.hom r = am i r) (h' : ∀ r, t'.φ.hom r = am i r) : t.out i h = t'.out i h' := by
  subst e; rfl

lemma ext_of_out {A : CommRingCat.{0}} {t t' : D.Tot A} (h : t.φ = t'.φ)
    (hv : t.out t'.φ.hom.toAlgebra (fun r => by rw [h]; rfl) = t'.val) : t = t' := by
  obtain ⟨φ, v⟩ := t
  obtain ⟨φ', v'⟩ := t'
  cases h
  rw [out_self] at hv
  cases hv
  rfl

end Tot

def P₀ : (CommRingCat.{0}ᵒᵖ)ᵒᵖ ⥤ Type where
  obj X := D.Tot X.unop.unop
  map {X Y} g := ↾fun t => ⟨t.φ ≫ g.unop.unop, D.T _ _ g.unop.unop.hom (fun _ => rfl) t.val⟩
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    simp only [TypeCat.ofHom_apply, types_id_apply]
    refine Tot.ext_of_out (Category.comp_id _) ?_
    simp only [Tot.out]
    exact (D.T_comp_eq rfl _).trans (D.T_eq_self (by ext; simp) _ _)
  map_comp {X Y Z} g g' := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    simp only [TypeCat.ofHom_apply, types_comp_apply]
    symm
    refine Tot.ext_of_out (Category.assoc _ _ _) ?_
    simp only [Tot.out]
    rw [D.T_comp_eq rfl, D.T_comp_eq rfl]
    rfl

@[scoped simp] lemma P₀_map_φ {X Y : (CommRingCat.{0}ᵒᵖ)ᵒᵖ} (g : X ⟶ Y) (t : D.P₀.obj X) :
    (D.P₀.map g t).φ = t.φ ≫ g.unop.unop := rfl

lemma P₀_map_val {X Y : (CommRingCat.{0}ᵒᵖ)ᵒᵖ} (g : X ⟶ Y) (t : D.P₀.obj X) :
    (D.P₀.map g t).val = D.T _ _ g.unop.unop.hom (fun _ => rfl) t.val := rfl

lemma out_P₀_map {X Y : (CommRingCat.{0}ᵒᵖ)ᵒᵖ} (g : X ⟶ Y) (t : D.P₀.obj X)
    (i : Algebra R Y.unop.unop) (h : ∀ r, (t.φ ≫ g.unop.unop).hom r = am i r) :
    (D.P₀.map g t).out i h = D.T _ i g.unop.unop.hom h t.val := by
  simp only [Tot.out, P₀_map_val]
  exact D.T_comp_eq (RingHom.id_comp _) _

end Datum
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away.ZariskiSheafExtension.Datum"

scoped instance isCoverDense_Spec : Scheme.Spec.IsCoverDense Scheme.zariskiTopology.{0} where
  is_cover X := by
    rw [Scheme.mem_grothendieckTopology_iff]
    refine ⟨X.affineCover, ?_⟩
    rintro Y f ⟨i⟩
    exact ⟨{obj := op _, lift := 𝟙 _, map := X.affineCover.f i, fac := Category.id_comp _}⟩

noncomputable abbrev J₀ : GrothendieckTopology CommRingCat.{0}ᵒᵖ :=
  Scheme.Spec.inducedTopology Scheme.zariskiTopology.{0}

scoped instance isOneHypercoverDense_Spec :
    Functor.IsOneHypercoverDense.{0} Scheme.Spec J₀ Scheme.zariskiTopology.{0} :=
  Functor.IsOneHypercoverDense.of_hasPullbacks fun X =>
    ⟨X.affineCover.I₀, fun i => op (X.local_affine i).choose_spec.choose, X.affineCover.f,
      X.affineCover.mem_grothendieckTopology⟩

lemma isSheaf_J₀_yoneda (S : Scheme.{0}) :
    Presheaf.IsSheaf J₀ (Scheme.Spec.op ⋙ yoneda.obj S) :=
  Scheme.Spec.op_comp_isSheaf J₀ Scheme.zariskiTopology (Scheme.zariskiTopology.yoneda.obj S)

noncomputable def stdObj (A : CommRingCat.{0}) {n : ℕ} (f : Fin n → A) (i : Fin n) : CommRingCat.{0}ᵒᵖ :=
  op (CommRingCat.of (Localization.Away (f i)))

noncomputable def stdHom (A : CommRingCat.{0}) {n : ℕ} (f : Fin n → A) (i : Fin n) : stdObj A f i ⟶ op A :=
  (CommRingCat.ofHom (algebraMap A (Localization.Away (f i)))).op

lemma range_Spec_map_algebraMap_away (A : CommRingCat.{0}) (r : A) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))) =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away r) r

lemma generate_std_mem (A : CommRingCat.{0}) {n : ℕ} (f : Fin n → A)
    (hf : Ideal.span (Set.range f) = ⊤) :
    Sieve.ofArrows (stdObj A f) (stdHom A f) ∈ J₀ (op A) := by
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, Scheme.mem_grothendieckTopology_iff]
  refine ⟨(Scheme.affineOpenCoverOfSpanRangeEqTop f hf).openCover, ?_⟩
  rintro _ _ ⟨i⟩
  exact ⟨stdObj A f i, stdHom A f i, 𝟙 _, Sieve.ofArrows_mk _ _ i, (Category.id_comp _).symm⟩

lemma mem_of_functorPushforward_Spec_map {A : CommRingCat.{0}} (S : Sieve (op A)) {B : CommRingCat.{0}}
    (g : A ⟶ B) (h : S.functorPushforward Scheme.Spec (Spec.map g)) : S g.op := by
  have e := (Sieve.fullyFaithfulFunctorGaloisCoinsertion Scheme.Spec (op A)).u_l_eq S
  rw [← e]
  exact h

lemma exists_std_of_mem {A : CommRingCat.{0}} {S : Sieve (op A)} (hS : S ∈ J₀ (op A)) :
    ∃ (n : ℕ) (f : Fin n → A), Ideal.span (Set.range f) = ⊤ ∧ ∀ i, S (stdHom A f i) := by
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, Scheme.mem_grothendieckTopology_iff] at hS
  obtain ⟨𝒰, h𝒰⟩ := hS
  have key : ∀ p : PrimeSpectrum A, ∃ r : A, p ∈ PrimeSpectrum.basicOpen r ∧
      S ((CommRingCat.ofHom (algebraMap A (Localization.Away r))).op) := by
    intro p
    obtain ⟨y, hy⟩ := 𝒰.covers p
    obtain ⟨_, ⟨r, rfl⟩, hpr, hrU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (Set.mem_range.mpr ⟨y, hy⟩) (𝒰.f (𝒰.idx p)).opensRange.2
    refine ⟨r, hpr, ?_⟩
    have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))) ⊆
        Set.range (𝒰.f (𝒰.idx p)) := by
      rw [range_Spec_map_algebraMap_away]; exact hrU
    apply mem_of_functorPushforward_Spec_map
    rw [← IsOpenImmersion.lift_fac _ _ hrange]
    exact Sieve.downward_closed _ (h𝒰 _ _ (Presieve.ofArrows.mk (𝒰.idx p))) _
  choose r hr hrS using key
  have hspan : Ideal.span (Set.range r) = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
    exact top_le_iff.mp fun p _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨p, hr p⟩
  obtain ⟨T, hT, h1⟩ :=
    Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp hspan)
  have hall : ∀ a ∈ Set.range r, S ((CommRingCat.ofHom (algebraMap A (Localization.Away a))).op) := by
    rintro _ ⟨p, rfl⟩; exact hrS p
  refine ⟨T.card, fun i => (T.equivFin.symm i : A), ?_, fun i => hall _ (hT (T.equivFin.symm i).2)⟩
  rw [Ideal.eq_top_iff_one]
  refine Ideal.span_mono ?_ h1
  intro a ha
  exact ⟨T.equivFin ⟨a, ha⟩, by simp⟩

lemma isSeparatedFor_of_le {C : Type*} [Category C] {P : Cᵒᵖ ⥤ Type*} {X : C} {R₁ R₂ : Presieve X}
    (h : R₁ ≤ R₂) (h₁ : Presieve.IsSeparatedFor P R₁) : Presieve.IsSeparatedFor P R₂ :=
  fun x t₁ t₂ ht₁ ht₂ => h₁ (x.restrict h) t₁ t₂ (Presieve.isAmalgamation_restrict h x t₁ ht₁)
    (Presieve.isAmalgamation_restrict h x t₂ ht₂)

namespace Datum

variable {R : Type} [CommRing R] (D : Datum R)

theorem isSheafFor_std (hD : D.IsSheaf) (A : CommRingCat.{0}) {n : ℕ} (f : Fin n → A)
    (hf : Ideal.span (Set.range f) = ⊤) :
    Presieve.IsSheafFor D.P₀ (Presieve.ofArrows (stdObj A f) (stdHom A f)) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  change ∀ i, D.Tot (CommRingCat.of (Localization.Away (f i))) at x

  have hY : Presieve.IsSheafFor (Scheme.Spec.op ⋙ yoneda.obj (Spec (.of R)))
      (Presieve.ofArrows (stdObj A f) (stdHom A f)) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact (isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_J₀_yoneda (Spec (.of R))) _
      (generate_std_mem A f hf)
  rw [Presieve.isSheafFor_arrows_iff] at hY
  have hφx : ∀ (i j : Fin n) (Z : CommRingCat.{0}ᵒᵖ) (gi : Z ⟶ stdObj A f i) (gj : Z ⟶ stdObj A f j),
      gi ≫ stdHom A f i = gj ≫ stdHom A f j → (x i).φ ≫ gi.unop = (x j).φ ≫ gj.unop := by
    intro i j Z gi gj hg
    exact congrArg Tot.φ (hx i j Z gi gj hg)
  obtain ⟨t, ht, ht'⟩ := hY (fun i => Spec.map (x i).φ) (by
    intro i j Z gi gj hg
    change Spec.map gi.unop ≫ Spec.map (x i).φ = Spec.map gj.unop ≫ Spec.map (x j).φ
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (hφx i j Z gi gj hg))
  replace ht : ∀ i, Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f i)))) ≫ t =
      Spec.map (x i).φ := ht
  replace ht' : ∀ t₁ : Spec A ⟶ Spec (.of R), (∀ i, Spec.map (CommRingCat.ofHom
      (algebraMap A (Localization.Away (f i)))) ≫ t₁ = Spec.map (x i).φ) → t₁ = t := ht'
  set φ : CommRingCat.of R ⟶ A := Spec.preimage t with hφdef
  have hφ : ∀ i, φ ≫ CommRingCat.ofHom (algebraMap A (Localization.Away (f i))) = (x i).φ := by
    intro i
    apply Spec.map_injective
    rw [Spec.map_comp, hφdef, Spec.map_preimage]
    exact ht i
  have hφr : ∀ i (r : R), algebraMap A (Localization.Away (f i)) (φ.hom r) = (x i).φ.hom r :=
    fun i r => congrArg (fun k : CommRingCat.of R ⟶ _ => k.hom r) (hφ i)

  letI iA : Algebra R A := φ.hom.toAlgebra
  have hRi : ∀ i (r : R), (x i).φ.hom r = algebraMap R (Localization.Away (f i)) r := fun i r => by
    rw [IsScalarTower.algebraMap_apply R A (Localization.Away (f i)) r]
    exact (hφr i r).symm

  obtain ⟨s₀, hs₀, hs₀'⟩ := hD A n f hf (fun i => Localization.Away (f i))
      (fun i => (x i).out _ (hRi i)) (by
    intro i j C _ _ instRC _ _ ρ₁ ρ₂
    have hcomm : (CommRingCat.ofHom ρ₁.toRingHom).op ≫ stdHom A f i =
        (CommRingCat.ofHom ρ₂.toRingHom).op ≫ stdHom A f j := by
      apply Quiver.Hom.unop_inj
      ext a
      change ρ₁ (algebraMap A _ a) = ρ₂ (algebraMap A _ a)
      simp
    have h := hx i j (op (CommRingCat.of C)) _ _ hcomm
    have hρ₁ : ∀ r, ((x i).φ ≫ CommRingCat.ofHom ρ₁.toRingHom).hom r = am instRC r := fun r => by
      change ρ₁ ((x i).φ.hom r) = _
      rw [hRi]; exact (ρ₁.restrictScalars R).commutes r
    have hρ₂ : ∀ r, ((x j).φ ≫ CommRingCat.ofHom ρ₂.toRingHom).hom r = am instRC r := fun r => by
      change ρ₂ ((x j).φ.hom r) = _
      rw [hRi]; exact (ρ₂.restrictScalars R).commutes r
    have h' := Tot.out_congr h instRC hρ₁ hρ₂
    erw [out_P₀_map, out_P₀_map] at h'
    exact (D.T_comp_eq (RingHom.comp_id ρ₁.toRingHom) (x i).val).trans
      (h'.trans (D.T_comp_eq (RingHom.comp_id ρ₂.toRingHom) (x j).val).symm))

  have hs₀T : ∀ i, D.T iA (x i).φ.hom.toAlgebra (algebraMap A (Localization.Away (f i))) (hφr i) s₀ =
      (x i).val := by
    intro i
    have h := congrArg (D.T _ (x i).φ.hom.toAlgebra (RingHom.id _) (fun r => (hRi i r).symm)) (hs₀ i)
    exact ((D.T_comp_eq (RingHom.id_comp (algebraMap A (Localization.Away (f i)))) s₀).symm.trans
      h).trans ((D.T_comp_eq (RingHom.id_comp (RingHom.id (Localization.Away (f i))))
        (x i).val).trans (D.T_eq_self rfl _ _))

  refine ⟨⟨φ, s₀⟩, fun i => ?_, fun t₁ ht₁ => ?_⟩
  · refine Tot.ext_of_out (hφ i) ?_
    erw [out_P₀_map]
    exact hs₀T i
  · have h₁ : t₁.φ = φ := by
      apply Spec.map_injective
      rw [hφdef, Spec.map_preimage]
      refine ht' _ fun i => ?_
      rw [← Spec.map_comp]
      exact congrArg (fun k => Spec.map (Tot.φ k)) (ht₁ i)
    refine Tot.ext_of_out h₁ ?_
    refine hs₀' _ fun i => ?_
    have hg₁ : ∀ r, (t₁.φ ≫ CommRingCat.ofHom (algebraMap A (Localization.Away (f i)))).hom r =
        algebraMap R (Localization.Away (f i)) r := fun r => by
      change algebraMap A _ (t₁.φ.hom r) = _
      rw [h₁]; exact (hφr i r).trans (hRi i r)
    have h₂ := Tot.out_congr (ht₁ i) _ hg₁ (hRi i)
    erw [out_P₀_map] at h₂
    exact (D.T_comp_eq (RingHom.comp_id (algebraMap A (Localization.Away (f i)))) _).trans h₂

theorem isSheaf_P₀ (hD : D.IsSheaf) : Presheaf.IsSheaf J₀ D.P₀ := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  obtain ⟨A⟩ := X
  obtain ⟨n, f, hf, hfS⟩ := exists_std_of_mem hS
  refine Presieve.isSheafFor_subsieve_aux D.P₀ (S := Sieve.ofArrows (stdObj A f) (stdHom A f))
    ?_ ?_ ?_
  · rintro _ _ ⟨Y', h, g, ⟨i⟩, rfl⟩
    exact S.downward_closed (hfS i) h
  · rw [← Presieve.isSheafFor_iff_generate]
    exact D.isSheafFor_std hD A f hf
  · intro Y g _
    obtain ⟨B⟩ := Y
    set f' : Fin n → B := fun i => g.unop.hom (f i)
    have hf' : Ideal.span (Set.range f') = ⊤ := by
      have e : f' = g.unop.hom ∘ f := rfl
      rw [e, Set.range_comp, ← Ideal.map_span, hf, Ideal.map_top]
    have hle : Presieve.ofArrows (stdObj B f') (stdHom B f') ≤
        (Sieve.pullback g (Sieve.ofArrows (stdObj A f) (stdHom A f))).arrows := by
      rintro _ _ ⟨i⟩
      refine ⟨stdObj A f i, (CommRingCat.ofHom (Localization.awayMap g.unop.hom (f i))).op,
        stdHom A f i, Presieve.ofArrows.mk i, ?_⟩
      apply Quiver.Hom.unop_inj
      ext a
      change Localization.awayMap g.unop.hom (f i) (algebraMap A _ a) = algebraMap B _ (g.unop.hom a)
      exact IsLocalization.map_eq _ _
    exact isSeparatedFor_of_le hle (D.isSheafFor_std hD B f' hf').isSeparatedFor

end Datum
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away.ZariskiSheafExtension.Datum"

noncomputable abbrev affRing (T : Scheme.{0}) (i : T.affineCover.I₀) : CommRingCat.{0} :=
  (T.local_affine i).choose_spec.choose

noncomputable abbrev auxiliaryOpenCover (T : Scheme.{0}) : T.OpenCover where
  I₀ := T.affineCover.I₀
  X i := Spec (affRing T i)
  f i := T.affineCover.f i
  mem₀ := T.affineCover.mem₀

namespace Datum

variable {R : Type} [CommRing R] (D : Datum R) (hD : D.IsSheaf)

noncomputable def G₀ : Sheaf J₀ (Type 0) := ⟨D.P₀, D.isSheaf_P₀ hD⟩

noncomputable def H : Scheme.{0}ᵒᵖ ⥤ Type :=
  Functor.OneHypercoverDenseData.essSurj.presheaf
    (Functor.oneHypercoverDenseData Scheme.Spec J₀ Scheme.zariskiTopology) (D.G₀ hD)

lemma H_isSheaf : Presheaf.IsSheaf Scheme.zariskiTopology (D.H hD) :=
  Functor.OneHypercoverDenseData.essSurj.isSheaf _ _

noncomputable def SpecRestrictionIso : Scheme.Spec.op ⋙ D.H hD ≅ D.P₀ :=
  Functor.OneHypercoverDenseData.essSurj.compPresheafIso _ _

noncomputable def toH {A : CommRingCat.{0}} (t : D.Tot A) : (D.H hD).obj (op (Spec A)) :=
  (D.SpecRestrictionIso hD).inv.app (op (op A)) t

noncomputable def ofH {A : CommRingCat.{0}} (y : (D.H hD).obj (op (Spec A))) : D.Tot A :=
  (D.SpecRestrictionIso hD).hom.app (op (op A)) y

lemma ofPresheaf_toPresheaf {A : CommRingCat.{0}} (t : D.Tot A) : D.ofH hD (D.toH hD t) = t := by
  have h := ConcreteCategory.congr_hom ((D.SpecRestrictionIso hD).inv_hom_id_app (op (op A))) t
  exact h

lemma toPresheaf_ofPresheaf {A : CommRingCat.{0}} (y : (D.H hD).obj (op (Spec A))) : D.toH hD (D.ofH hD y) = y := by
  have h := ConcreteCategory.congr_hom ((D.SpecRestrictionIso hD).hom_inv_id_app (op (op A))) y
  exact h

lemma ofH_map {A B : CommRingCat.{0}} (g : A ⟶ B) (y : (D.H hD).obj (op (Spec A))) :
    D.ofH hD ((D.H hD).map (Spec.map g).op y) = D.P₀.map g.op.op (D.ofH hD y) :=
  NatTrans.naturality_apply (D.SpecRestrictionIso hD).hom (g.op.op : op (op A) ⟶ op (op B)) y

lemma map_toPresheaf {A B : CommRingCat.{0}} (g : A ⟶ B) (t : D.Tot A) :
    (D.H hD).map (Spec.map g).op (D.toH hD t) = D.toH hD (D.P₀.map g.op.op t) :=
  (NatTrans.naturality_apply (D.SpecRestrictionIso hD).inv (g.op.op : op (op A) ⟶ op (op B)) t).symm

noncomputable def aff {T : Scheme.{0}} (y : (D.H hD).obj (op T)) {A : CommRingCat.{0}} (u : Spec A ⟶ T) :
    D.Tot A :=
  D.ofH hD ((D.H hD).map u.op y)

lemma aff_map {T T' : Scheme.{0}} (y : (D.H hD).obj (op T)) (k : T' ⟶ T) {A : CommRingCat.{0}}
    (u : Spec A ⟶ T') : D.aff hD ((D.H hD).map k.op y) u = D.aff hD y (u ≫ k) := by
  simp only [aff, ← Functor.map_comp_apply, ← op_comp]

lemma aff_id {A : CommRingCat.{0}} (y : (D.H hD).obj (op (Spec A))) :
    D.aff hD y (𝟙 _) = D.ofH hD y := by
  simp only [aff, op_id, Functor.map_id_apply]

lemma aff_Spec_map {T : Scheme.{0}} (y : (D.H hD).obj (op T)) {A B : CommRingCat.{0}} (g : A ⟶ B)
    (u : Spec A ⟶ T) : D.aff hD y (Spec.map g ≫ u) = D.P₀.map g.op.op (D.aff hD y u) := by
  simp only [aff, op_comp, Functor.map_comp_apply]
  exact D.ofH_map hD g _

lemma Spec_map_aff_φ_comp {T : Scheme.{0}} (y : (D.H hD).obj (op T)) {A B : CommRingCat.{0}}
    (v : Spec B ⟶ Spec A) (u : Spec A ⟶ T) :
    Spec.map (D.aff hD y (v ≫ u)).φ = v ≫ Spec.map (D.aff hD y u).φ := by
  obtain ⟨g, rfl⟩ := Spec.map_surjective v
  rw [aff_Spec_map, P₀_map_φ, Spec.map_comp]
  rfl

noncomputable def base {T : Scheme.{0}} (y : (D.H hD).obj (op T)) : T ⟶ Spec (.of R) :=
  (auxiliaryOpenCover T).glueMorphisms (fun i => Spec.map (D.aff hD y ((auxiliaryOpenCover T).f i)).φ) (by
    intro i j
    apply (auxiliaryOpenCover (pullback ((auxiliaryOpenCover T).f i) ((auxiliaryOpenCover T).f j))).hom_ext
    intro k
    dsimp only
    rw [← Category.assoc, ← Category.assoc, ← Spec_map_aff_φ_comp, ← Spec_map_aff_φ_comp,
      Category.assoc, Category.assoc, pullback.condition])

lemma ι_base {T : Scheme.{0}} (y : (D.H hD).obj (op T)) (i : (auxiliaryOpenCover T).I₀) :
    (auxiliaryOpenCover T).f i ≫ D.base hD y = Spec.map (D.aff hD y ((auxiliaryOpenCover T).f i)).φ :=
  (auxiliaryOpenCover T).ι_glueMorphisms _ _ i

lemma base_spec {T : Scheme.{0}} (y : (D.H hD).obj (op T)) {A : CommRingCat.{0}} (u : Spec A ⟶ T) :
    Spec.map (D.aff hD y u).φ = u ≫ D.base hD y := by
  apply ((auxiliaryOpenCover T).pullback₁ u).hom_ext
  intro i
  apply (auxiliaryOpenCover (pullback u ((auxiliaryOpenCover T).f i))).hom_ext
  intro k
  change (auxiliaryOpenCover _).f k ≫ pullback.fst u ((auxiliaryOpenCover T).f i) ≫ Spec.map _ =
    (auxiliaryOpenCover _).f k ≫ pullback.fst u ((auxiliaryOpenCover T).f i) ≫ u ≫ D.base hD y
  rw [← Category.assoc, ← Spec_map_aff_φ_comp, Category.assoc, pullback.condition, ← Category.assoc,
    Spec_map_aff_φ_comp, pullback.condition_assoc, ι_base, Category.assoc]

lemma base_unique {T : Scheme.{0}} (y : (D.H hD).obj (op T)) (t : T ⟶ Spec (.of R))
    (ht : ∀ (A : CommRingCat.{0}) (u : Spec A ⟶ T), Spec.map (D.aff hD y u).φ = u ≫ t) :
    t = D.base hD y := by
  apply (auxiliaryOpenCover T).hom_ext
  intro i
  rw [← ht, base_spec]

noncomputable def G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type where
  obj X := { y : (D.H hD).obj (op X.unop.left) //
    ∀ (A : CommRingCat.{0}) (u : Spec A ⟶ X.unop.left), Spec.map (D.aff hD y u).φ = u ≫ X.unop.hom }
  map {X Y} k := ↾fun y => ⟨(D.H hD).map k.unop.left.op y.1, fun A u => by
    rw [aff_map, y.2, Category.assoc, Over.w k.unop]⟩
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
    simp
  map_comp {X Y Z} k k' := by
    refine ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
    simp

noncomputable def totEquiv (T : Scheme.{0}) : (D.G hD).OverTotal T ≃ (D.H hD).obj (op T) where
  toFun a := a.2.1
  invFun y := ⟨D.base hD y, ⟨y, fun A u => D.base_spec hD y u⟩⟩
  left_inv a := by
    obtain ⟨t, y, hy⟩ := a
    refine Functor.OverTotal.ext' (D.base_unique hD y t hy).symm (Subtype.ext ?_)
    change (D.H hD).map (𝟙 T).op y = y
    simp
  right_inv y := rfl

noncomputable def totIso : (D.G hD).overTotal ≅ D.H hD :=
  NatIso.ofComponents (fun T => (D.totEquiv hD T.unop).toIso) (by
    intro X Y f
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    rfl)

theorem isSheaf_overTotal : Presheaf.IsSheaf Scheme.zariskiTopology (D.G hD).overTotal :=
  (Presheaf.isSheaf_of_iso_iff (D.totIso hD)).2 (D.H_isSheaf hD)

lemma Spec_map_aff_φ {A B : CommRingCat.{0}} (y : (D.H hD).obj (op (Spec A))) (u : Spec B ⟶ Spec A) :
    Spec.map (D.aff hD y u).φ = u ≫ Spec.map (D.aff hD y (𝟙 _)).φ := by
  rw [← Spec_map_aff_φ_comp, Category.comp_id]

lemma affine_toPresheaf_id {A : CommRingCat.{0}} (t : D.Tot A) : D.aff hD (D.toH hD t) (𝟙 (Spec A)) = t := by
  rw [aff_id, ofPresheaf_toPresheaf]

section ev

variable (A : Type) [CommRing A] [instA : Algebra R A]

noncomputable abbrev ovr : Over (Spec (CommRingCat.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

def tot (s : D.F A) : D.Tot (CommRingCat.of A) :=
  ⟨CommRingCat.ofHom (algebraMap R A), D.T instA _ (RingHom.id A) (fun _ => rfl) s⟩

noncomputable def evFun (s : D.F A) : (D.G hD).obj (op (ovr A)) :=
  ⟨(D.toH hD (D.tot A s) : (D.H hD).obj (op (Spec (.of A)))),
    fun B (u : Spec B ⟶ Spec (.of A)) => by
      change Spec.map (D.aff hD (D.toH hD (D.tot A s)) u).φ =
        u ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))
      rw [Spec_map_aff_φ, affine_toPresheaf_id]
      rfl⟩

noncomputable def germ (z : (D.G hD).obj (op (ovr A))) : D.Tot (CommRingCat.of A) :=
  D.aff hD (z.1 : (D.H hD).obj (op (Spec (.of A)))) (𝟙 (Spec (.of A)))

lemma germ_φ (z : (D.G hD).obj (op (ovr A))) : (D.germ hD A z).φ = CommRingCat.ofHom (algebraMap R A) := by
  apply Spec.map_injective
  exact (z.2 (CommRingCat.of A) (𝟙 (Spec (.of A)))).trans (Category.id_comp _)

lemma germ_φ_apply (z : (D.G hD).obj (op (ovr A))) (r : R) :
    (D.germ hD A z).φ.hom r = algebraMap R A r := by
  rw [germ_φ]; rfl

noncomputable def evInv (z : (D.G hD).obj (op (ovr A))) : D.F A :=
  (D.germ hD A z).out instA (D.germ_φ_apply hD A z)

lemma germ_evFun (s : D.F A) : D.germ hD A (D.evFun hD A s) = D.tot A s :=
  D.affine_toPresheaf_id hD (D.tot A s)

lemma tot_evInv (z : (D.G hD).obj (op (ovr A))) : D.tot A (D.evInv hD A z) = D.germ hD A z := by
  symm
  refine Tot.ext_of_out (D.germ_φ hD A z) ?_
  change D.T _ _ _ _ _ = D.T _ _ _ _ (D.T _ _ _ _ _)
  exact (D.T_comp_eq (RingHom.comp_id (RingHom.id A)) _).symm

noncomputable def ev : D.F A ≃ (D.G hD).obj (op (ovr A)) where
  toFun := D.evFun hD A
  invFun := D.evInv hD A
  left_inv s := by
    unfold evInv
    rw [Tot.out_congr (D.germ_evFun hD A s) instA _ (fun _ => rfl)]
    exact (D.T_comp_eq (RingHom.comp_id (RingHom.id A)) s).trans (D.T_eq_self rfl _ _)
  right_inv z := by
    apply Subtype.ext
    change D.toH hD (D.tot A (D.evInv hD A z)) = (z.1 : (D.H hD).obj (op (Spec (.of A))))
    rw [tot_evInv]
    exact (congrArg (D.toH hD) (D.aff_id hD _)).trans (D.toPresheaf_ofPresheaf hD _)

lemma ev_apply_val (s : D.F A) :
    ((D.ev hD A s).1 : (D.H hD).obj (op (Spec (.of A)))) = D.toH hD (D.tot A s) := rfl

end ev
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away.ZariskiSheafExtension.Datum"

theorem ev_natural (A B : Type) [CommRing A] [CommRing B] [instA : Algebra R A] [instB : Algebra R B]
    (φ : A →ₐ[R] B) (s : D.F A)
    (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    D.ev hD B (D.Fmap A B φ s) =
      (D.G hD).map (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
        ovr B ⟶ ovr A).op (D.ev hD A s) := by
  apply Subtype.ext
  change D.toH hD (D.tot B (D.Fmap A B φ s)) =
    (D.H hD).map (Spec.map (CommRingCat.ofHom φ.toRingHom)).op (D.toH hD (D.tot A s))
  rw [map_toPresheaf]
  congr 1
  symm
  refine Tot.ext_of_out ?_ ?_
  · apply CommRingCat.hom_ext
    ext r
    exact φ.commutes r
  · erw [out_P₀_map]
    change D.T _ _ _ _ (D.T _ _ _ _ s) = D.T _ _ _ _ (D.T _ _ _ _ s)
    exact (D.T_comp_eq (RingHom.comp_id φ.toRingHom) s).trans
      (D.T_comp_eq (RingHom.id_comp φ.toRingHom) s).symm

end Datum
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away.ZariskiSheafExtension.Datum"

end ZariskiSheafExtension
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away.ZariskiSheafExtension.Datum FermatProofs.S_AlgebraicGeometry_Scheme_exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away.ZariskiSheafExtension"

open ZariskiSheafExtension in
theorem solution
    (R : Type) [CommRing R]
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    (Fmap_comp : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s))
    (sheaf : ∀ (A : Type) [CommRing A] [Algebra R A] (n : ℕ) (f : Fin n → A),
      Ideal.span (Set.range f) = ⊤ →
      ∀ (B : Fin n → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
        [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)] (s : ∀ i, F (B i)),
      (∀ (i j : Fin n) (C : Type) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
          [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
          Fmap _ _ (ρ₁.restrictScalars R) (s i) = Fmap _ _ (ρ₂.restrictScalars R) (s j)) →
      ∃! s₀ : F A, ∀ i, Fmap _ _ (IsScalarTower.toAlgHom R A (B i)) s₀ = s i) :
    ∃ (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type)
      (ev : ∀ (A : Type) [CommRing A] [Algebra R A],
        F A ≃ G.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))))),
      Presheaf.IsSheaf Scheme.zariskiTopology G.overTotal ∧
      ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A)
        (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
          Spec.map (CommRingCat.ofHom (algebraMap R B))),
        ev B (Fmap A B φ s) =
          G.map (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
              Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))).op (ev A s) := by
  let D : Datum R := ⟨F, Fmap, Fmap_id, Fmap_comp⟩
  have hD : D.IsSheaf := sheaf
  exact ⟨D.G hD, fun A _ _ => D.ev hD A, D.isSheaf_overTotal hD,
    fun A B _ _ _ _ φ s h => D.ev_natural hD A B φ s h⟩
end S_AlgebraicGeometry_Scheme_exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

theorem AlgebraicGeometry.Scheme.exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away
    (R : Type) [CommRing R]
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    (Fmap_comp : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s))
    (sheaf : ∀ (A : Type) [CommRing A] [Algebra R A] (n : ℕ) (f : Fin n → A),
      Ideal.span (Set.range f) = ⊤ →
      ∀ (B : Fin n → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
        [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)] (s : ∀ i, F (B i)),
      (∀ (i j : Fin n) (C : Type) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
          [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
          Fmap _ _ (ρ₁.restrictScalars R) (s i) = Fmap _ _ (ρ₂.restrictScalars R) (s j)) →
      ∃! s₀ : F A, ∀ i, Fmap _ _ (IsScalarTower.toAlgHom R A (B i)) s₀ = s i) :
    ∃ (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type)
      (ev : ∀ (A : Type) [CommRing A] [Algebra R A],
        F A ≃ G.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))))),
      Presheaf.IsSheaf Scheme.zariskiTopology G.overTotal ∧
      ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A)
        (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
          Spec.map (CommRingCat.ofHom (algebraMap R B))),
        ev B (Fmap A B φ s) =
          G.map (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
              Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))).op (ev A s) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart

set_option autoImplicit false

p2m_open "CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits"

namespace OpenSubfunctorChart

universe u

variable (R : Type) [CommRing R]

noncomputable abbrev strMap (A : Type) [CommRing A] [Algebra R A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

variable {R}

lemma spec_comp_strMap {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ strMap R A = strMap R B := by
  rw [strMap, strMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact φ.comp_algebraMap

@[reducible] noncomputable def algOf {A : Type} [CommRing A] (t : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R)) :
    Algebra R A :=
  (Spec.preimage t).hom.toAlgebra

lemma strMap_algOf {A : Type} [CommRing A] (t : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R)) :
    @strMap R _ A _ (algOf t) = t := by
  letI := algOf t
  show Spec.map (CommRingCat.ofHom (Spec.preimage t).hom) = t
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]

lemma algebra_ext_of_strMap_eq {A : Type} [CommRing A] (i₁ i₂ : Algebra R A)
    (h : @strMap R _ A _ i₁ = @strMap R _ A _ i₂) : i₁ = i₂ := by
  apply Algebra.algebra_ext
  intro r
  have h' := congrArg (fun f => (CommRingCat.Hom.hom f) r) (Spec.map_injective h)
  simpa using h'

noncomputable def algHomOfSpec {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) (ha : a ≫ strMap R A = strMap R B) :
    A →ₐ[R] B :=
  { (Spec.preimage a).hom with
    commutes' := fun r => by
      have h1 : Spec.map (CommRingCat.ofHom (algebraMap R A) ≫ Spec.preimage a) =
          Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
        rw [Spec.map_comp, Spec.map_preimage]; exact ha
      have h2 := congrArg (fun f => (CommRingCat.Hom.hom f) r) (Spec.map_injective h1)
      simpa using h2 }

lemma algHomOfSpec_toRingHom {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) (ha : a ≫ strMap R A = strMap R B) :
    (algHomOfSpec a ha).toRingHom = (Spec.preimage a).hom := rfl

lemma spec_algHomOfSpec {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) (ha : a ≫ strMap R A = strMap R B) :
    Spec.map (CommRingCat.ofHom (algHomOfSpec a ha).toRingHom) = a := by
  rw [algHomOfSpec_toRingHom, CommRingCat.ofHom_hom, Spec.map_preimage]

lemma range_comap_eq {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    Set.range (PrimeSpectrum.comap φ) = Set.range (Spec.map (CommRingCat.ofHom φ)) := by
  rfl

structure Ctx (R : Type) [CommRing R] (ι : Type) (S : ι → Type) [∀ i, CommRing (S i)]
    [∀ i, Algebra R (S i)] : Type 1 where
  F : ∀ (A : Type) [CommRing A] [Algebra R A], Type
  Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B
  Fmap_id : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s
  Fmap_comp : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s)
  G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type
  ev : ∀ (A : Type) [CommRing A] [Algebra R A],
      F A ≃ G.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))))
  hG : Presheaf.IsSheaf Scheme.zariskiTopology G.overTotal
  hev : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A)
      (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom (algebraMap R B))),
      ev B (Fmap A B φ s) =
        G.map (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))).op (ev A s)
  P : ι → ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop
  isOpen : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A] (s : F A),
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
          P i B (Fmap A B φ s) ↔ Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U
  chart : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A], {s : F A // P i A s} ≃ (S i →ₐ[R] A)
  chart_natural : ∀ (i : ι) (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : {s : F A // P i A s}) (h : P i B (Fmap A B φ s.1)),
      chart i B ⟨Fmap A B φ s.1, h⟩ = φ.comp (chart i A s)
  cover : ∀ (K : Type) [Field K] [Algebra R K] (s : F K), ∃ i, P i K s

variable {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] (X : Ctx R ι S)

namespace Ctx

abbrev Sec (A : Type) [CommRing A] : Type := X.G.overTotal.obj (op (Spec (CommRingCat.of A)))

lemma map_comp_apply' {T T' T'' : Scheme.{0}} (a : T ⟶ T') (b : T' ⟶ T'') (ξ : X.G.overTotal.obj (op T'')) :
    X.G.overTotal.map (a ≫ b).op ξ = X.G.overTotal.map a.op (X.G.overTotal.map b.op ξ) := by
  rw [op_comp, Functor.map_comp_apply]

@[scoped simp] lemma map_fst {T T' : Scheme.{0}} (a : T ⟶ T') (ξ : X.G.overTotal.obj (op T')) :
    (X.G.overTotal.map a.op ξ).1 = a ≫ ξ.1 := rfl

noncomputable def secOf {A : Type} [CommRing A] [Algebra R A] (s : X.F A) : X.Sec A :=
  ⟨strMap R A, X.ev A s⟩

@[scoped simp] lemma secOf_fst {A : Type} [CommRing A] [Algebra R A] (s : X.F A) : (X.secOf s).1 = strMap R A := rfl

noncomputable def rd {A : Type} [CommRing A] [Algebra R A] (b : X.Sec A) (hb : b.1 = strMap R A) : X.F A :=
  (X.ev A).symm (Functor.OverTotal.toFibre (Over.mk (strMap R A)) b hb)

lemma rd_secOf_eq_self {A : Type} [CommRing A] [Algebra R A] (s : X.F A) : X.rd (X.secOf s) rfl = s := by
  change (X.ev A).symm _ = s
  rw [Equiv.symm_apply_eq]
  exact Functor.map_op_apply_eq_self _ (by simp) _

lemma secOf_leftInverse_apply {A : Type} [CommRing A] [Algebra R A] (b : X.Sec A) (hb : b.1 = strMap R A) :
    X.secOf (X.rd b hb) = b := by
  change (⟨strMap R A, X.ev A ((X.ev A).symm _)⟩ : X.Sec A) = b
  rw [Equiv.apply_symm_apply]
  refine Eq.trans ?_ (Functor.OverTotal.ofFibre_toFibre (Over.mk (strMap R A)) b hb)
  exact Functor.OverTotal.ext' rfl rfl

lemma secOf_injective {A : Type} [CommRing A] [Algebra R A] : Function.Injective (X.secOf (A := A)) := by
  intro s s' h
  exact (X.ev A).injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

lemma exists_eq_secOf {A : Type} [CommRing A] (b : X.Sec A) :
    ∃ inst : Algebra R A, letI := inst; ∃ s : X.F A, X.secOf s = b := by
  letI := algOf b.1
  exact ⟨algOf b.1, X.rd b (strMap_algOf b.1).symm, X.secOf_leftInverse_apply b _⟩

lemma map_secOf {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (s : X.F A) :
    X.G.overTotal.map (Spec.map (CommRingCat.ofHom φ.toRingHom)).op (X.secOf s) =
      X.secOf (X.Fmap A B φ s) := by
  have h := spec_comp_strMap (R := R) φ
  refine Functor.OverTotal.ext' ?_ ?_
  · exact h
  · simp only [secOf]
    rw [X.hev A B φ s h]
    change X.G.map _ (X.G.map _ (X.ev A s)) = X.G.map _ (X.ev A s)
    exact (Functor.map_op_map_op_apply _ _ _).trans (Functor.map_op_apply_eq_of_left_eq _ _ (by simp) _)

lemma map_secOf' {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) (ha : a ≫ strMap R A = strMap R B) (s : X.F A) :
    X.G.overTotal.map a.op (X.secOf s) = X.secOf (X.Fmap A B (algHomOfSpec a ha) s) := by
  rw [← X.map_secOf (algHomOfSpec a ha) s, spec_algHomOfSpec]

def Q (i : ι) {A : Type} [CommRing A] (b : X.Sec A) : Prop :=
  ∃ inst : Algebra R A, letI := inst; ∃ s : X.F A, X.P i A s ∧ X.secOf s = b

lemma Q_secOf (i : ι) {A : Type} [CommRing A] [inst : Algebra R A] (s : X.F A) :
    X.Q i (X.secOf s) ↔ X.P i A s := by
  constructor
  · rintro ⟨inst', s', hP, hs⟩
    obtain rfl : inst' = inst := algebra_ext_of_strMap_eq _ _ (congrArg Sigma.fst hs)
    obtain rfl := X.secOf_injective hs
    exact hP
  · intro h
    exact ⟨inst, s, h, rfl⟩

lemma Q_iff (i : ι) {A : Type} [CommRing A] [Algebra R A] (b : X.Sec A) (hb : b.1 = strMap R A) :
    X.Q i b ↔ X.P i A (X.rd b hb) := by
  rw [← X.Q_secOf, X.secOf_leftInverse_apply]

lemma P_map (i : ι) {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    {s : X.F A} (hs : X.P i A s) : X.P i B (X.Fmap A B φ s) := by
  obtain ⟨U, -, hU⟩ := X.isOpen i A s
  have huniv : Set.univ ⊆ U := by
    have h := (hU A (AlgHom.id R A)).mp (by rw [X.Fmap_id]; exact hs)
    intro x _
    apply h
    exact ⟨x, PrimeSpectrum.ext (Ideal.comap_id x.asIdeal)⟩
  exact (hU B φ).mpr fun _ _ => huniv trivial

lemma P_of_field (i : ι) {K L : Type} [Field K] [CommRing L] [Nontrivial L] [Algebra R K] [Algebra R L]
    (φ : K →ₐ[R] L) {s : X.F K} (hs : X.P i L (X.Fmap K L φ s)) : X.P i K s := by
  obtain ⟨U, -, hU⟩ := X.isOpen i K s
  have h1 : Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U := (hU L φ).mp hs
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum L) := inferInstance
  have hpt : (default : PrimeSpectrum K) ∈ U := by
    have := h1 ⟨q, rfl⟩
    rwa [Subsingleton.elim (PrimeSpectrum.comap φ.toRingHom q) default] at this
  have huniv : Set.univ ⊆ U := fun x _ => by rwa [Subsingleton.elim x default]
  have := (hU K (AlgHom.id R K)).mpr (fun _ _ => huniv trivial)
  rwa [X.Fmap_id] at this

lemma Q_map (i : ι) {A B : Type} [CommRing A] [CommRing B]
    (a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) {b : X.Sec A} (hb : X.Q i b) :
    X.Q i (X.G.overTotal.map a.op b) := by
  obtain ⟨inst, s, hP, rfl⟩ := hb
  letI : Algebra R B := algOf (a ≫ strMap R A)
  have ha : a ≫ strMap R A = strMap R B := (strMap_algOf _).symm
  rw [X.map_secOf' a ha]
  exact (X.Q_secOf i _).mpr (X.P_map i _ hP)

lemma Q_iff_of_field (i : ι) {K L : Type} [Field K] [Field L]
    (c : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (b : X.Sec K) :
    X.Q i (X.G.overTotal.map c.op b) ↔ X.Q i b := by
  refine ⟨fun h => ?_, X.Q_map i c⟩
  obtain ⟨instK, s, rfl⟩ := X.exists_eq_secOf b
  letI : Algebra R L := algOf (c ≫ strMap R K)
  have hc : c ≫ strMap R K = strMap R L := (strMap_algOf _).symm
  rw [X.map_secOf' c hc, X.Q_secOf] at h
  exact (X.Q_secOf i s).mpr (X.P_of_field i _ h)

noncomputable def ptSec {T : Scheme.{0}} (ξ : X.G.overTotal.obj (op T)) (x : T) : X.Sec (T.residueField x) :=
  X.G.overTotal.map (T.fromSpecResidueField x).op ξ

def mem (i : ι) {T : Scheme.{0}} (ξ : X.G.overTotal.obj (op T)) (x : T) : Prop :=
  X.Q i (X.ptSec ξ x)

lemma mem_map (i : ι) {Y T : Scheme.{0}} (a : Y ⟶ T) (ξ : X.G.overTotal.obj (op T)) (y : Y) :
    X.mem i (X.G.overTotal.map a.op ξ) y ↔ X.mem i ξ (a y) := by
  unfold mem ptSec
  rw [← X.map_comp_apply', ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    X.map_comp_apply']
  exact X.Q_iff_of_field i _ _

noncomputable def U (i : ι) {A : Type} [CommRing A] [Algebra R A] (s : X.F A) : Set (PrimeSpectrum A) :=
  (X.isOpen i A s).choose

lemma isOpen_U (i : ι) {A : Type} [CommRing A] [Algebra R A] (s : X.F A) : IsOpen (X.U i s) :=
  (X.isOpen i A s).choose_spec.1

lemma U_spec (i : ι) {A : Type} [CommRing A] [Algebra R A] (s : X.F A) (B : Type) [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) :
    X.P i B (X.Fmap A B φ s) ↔ Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ X.U i s :=
  (X.isOpen i A s).choose_spec.2 B φ

lemma Q_map_secOf_iff (i : ι) {A K : Type} [CommRing A] [Algebra R A] [Field K]
    (c : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) (s : X.F A) :
    X.Q i (X.G.overTotal.map c.op (X.secOf s)) ↔ Set.range c ⊆ X.U i s := by
  letI : Algebra R K := algOf (c ≫ strMap R A)
  have hc : c ≫ strMap R A = strMap R K := (strMap_algOf _).symm
  rw [X.map_secOf' c hc, X.Q_secOf, X.U_spec, range_comap_eq, spec_algHomOfSpec]
  exact Iff.rfl

lemma mem_secOf_iff (i : ι) {A : Type} [CommRing A] [Algebra R A] (s : X.F A)
    (p : Spec (CommRingCat.of A)) : X.mem i (X.secOf s) p ↔ p ∈ X.U i s := by
  unfold mem ptSec
  rw [X.Q_map_secOf_iff (K := (Spec (CommRingCat.of A)).residueField p),
    Scheme.range_fromSpecResidueField, Set.singleton_subset_iff]
  exact Iff.rfl

lemma forall_mem_secOf_iff (i : ι) {A : Type} [CommRing A] [Algebra R A] (s : X.F A) :
    (∀ p : Spec (CommRingCat.of A), X.mem i (X.secOf s) p) ↔ X.P i A s := by
  simp_rw [X.mem_secOf_iff]
  constructor
  · intro h
    have := (X.U_spec i s A (AlgHom.id R A)).mpr (fun p _ => h p)
    rwa [X.Fmap_id] at this
  · intro h p
    have h' := (X.U_spec i s A (AlgHom.id R A)).mp (by rwa [X.Fmap_id])
    exact h' ⟨p, PrimeSpectrum.ext (Ideal.comap_id p.asIdeal)⟩

lemma isOpen_setOf_mem_sec (i : ι) {A : CommRingCat.{0}} (b : X.G.overTotal.obj (op (Spec A))) :
    IsOpen {p : Spec A | X.mem i b p} := by
  obtain ⟨inst, s, rfl⟩ := X.exists_eq_secOf (A := A) b
  simp_rw [X.mem_secOf_iff]
  exact X.isOpen_U i s

lemma isOpen_setOf_mem (i : ι) {T : Scheme.{0}} (ξ : X.G.overTotal.obj (op T)) :
    IsOpen {x : T | X.mem i ξ x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let 𝒰 := T.affineOpenCover
  obtain ⟨y, hy⟩ := 𝒰.covers x
  refine ⟨(𝒰.f (𝒰.idx x)) '' {p | X.mem i (X.G.overTotal.map (𝒰.f (𝒰.idx x)).op ξ) p}, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (X.mem_map i _ ξ p).mp hp
  · exact (𝒰.f (𝒰.idx x)).isOpenEmbedding.isOpenMap _ (X.isOpen_setOf_mem_sec i _)
  · exact ⟨y, (X.mem_map i _ ξ y).mpr (by rw [hy]; exact hx), hy⟩

def W (i : ι) {T : Scheme.{0}} (ξ : X.G.overTotal.obj (op T)) : T.Opens :=
  ⟨{x | X.mem i ξ x}, X.isOpen_setOf_mem i ξ⟩

lemma mem_W_iff (i : ι) {T : Scheme.{0}} (ξ : X.G.overTotal.obj (op T)) (x : T) :
    x ∈ X.W i ξ ↔ X.mem i ξ x := Iff.rfl

noncomputable def u (i : ι) : {s : X.F (S i) // X.P i (S i) s} := (X.chart i (S i)).symm (AlgHom.id R (S i))

noncomputable def univSec (i : ι) : X.Sec (S i) := X.secOf (X.u i).1

lemma chart_Fmap_u (i : ι) {A : Type} [CommRing A] [Algebra R A] (φ : S i →ₐ[R] A)
    (h : X.P i A (X.Fmap (S i) A φ (X.u i).1)) : X.chart i A ⟨X.Fmap (S i) A φ (X.u i).1, h⟩ = φ := by
  rw [X.chart_natural i (S i) A φ (X.u i) h]
  unfold u
  rw [Equiv.apply_symm_apply, AlgHom.comp_id]

lemma Fmap_chart (i : ι) {A : Type} [CommRing A] [Algebra R A] (s : {s : X.F A // X.P i A s}) :
    X.Fmap (S i) A (X.chart i A s) (X.u i).1 = s.1 := by
  have h : X.P i A (X.Fmap (S i) A (X.chart i A s) (X.u i).1) := X.P_map i _ (X.u i).2
  have h1 := X.chart_Fmap_u i (X.chart i A s) h
  exact congrArg Subtype.val ((X.chart i A).injective h1)

lemma mem_univSec (i : ι) (p : Spec (CommRingCat.of (S i))) : X.mem i (X.univSec i) p :=
  (X.forall_mem_secOf_iff i (X.u i).1).mpr (X.u i).2 p

lemma eq_of_map_univSec_eq_affine (i : ι) {A : CommRingCat.{0}}
    (b b' : Spec A ⟶ Spec (CommRingCat.of (S i)))
    (h : X.G.overTotal.map b.op (X.univSec i) = X.G.overTotal.map b'.op (X.univSec i)) : b = b' := by
  letI : Algebra R A := algOf (A := A) (b ≫ strMap R (S i))
  have hb : b ≫ strMap R (S i) = strMap R A := (strMap_algOf (A := A) _).symm
  have hb' : b' ≫ strMap R (S i) = strMap R A := by
    have h1 := congrArg Sigma.fst h
    change b ≫ strMap R (S i) = b' ≫ strMap R (S i) at h1
    rw [← h1]; exact hb
  have h2 := X.secOf_injective
    ((X.map_secOf' (B := A) b hb (X.u i).1).symm.trans (h.trans (X.map_secOf' (B := A) b' hb' (X.u i).1)))
  have e1 := X.chart_Fmap_u i (algHomOfSpec b hb) (X.P_map i (algHomOfSpec b hb) (X.u i).2)
  have e2 := X.chart_Fmap_u i (algHomOfSpec b' hb') (X.P_map i (algHomOfSpec b' hb') (X.u i).2)
  have e : algHomOfSpec b hb = algHomOfSpec b' hb' := by
    rw [← e1, ← e2]
    congr 1
    exact Subtype.ext h2
  exact (spec_algHomOfSpec (B := A) b hb).symm.trans (e ▸ spec_algHomOfSpec (B := A) b' hb')

lemma eq_of_map_univSec_eq (i : ι) {Y : Scheme.{0}} (b b' : Y ⟶ Spec (CommRingCat.of (S i)))
    (h : X.G.overTotal.map b.op (X.univSec i) = X.G.overTotal.map b'.op (X.univSec i)) : b = b' := by
  refine Y.affineOpenCover.openCover.hom_ext _ _ fun j => ?_
  show Y.affineOpenCover.f j ≫ b = Y.affineOpenCover.f j ≫ b'
  apply X.eq_of_map_univSec_eq_affine i
  rw [X.map_comp_apply', X.map_comp_apply', h]

lemma exists_map_univSec_eq_affine (i : ι) {A : CommRingCat.{0}} (b : X.G.overTotal.obj (op (Spec A)))
    (h : ∀ p, X.mem i b p) :
    ∃ c : Spec A ⟶ Spec (CommRingCat.of (S i)), X.G.overTotal.map c.op (X.univSec i) = b := by
  obtain ⟨inst, s, rfl⟩ := X.exists_eq_secOf (A := A) b
  have hP : X.P i A s := (X.forall_mem_secOf_iff i s).mp h
  refine ⟨Spec.map (CommRingCat.ofHom (X.chart i A ⟨s, hP⟩).toRingHom), ?_⟩
  exact (X.map_secOf (X.chart i A ⟨s, hP⟩) (X.u i).1).trans (congrArg X.secOf (X.Fmap_chart i ⟨s, hP⟩))

lemma exists_map_univSec_eq (i : ι) {Y : Scheme.{0}} (ζ : X.G.overTotal.obj (op Y))
    (h : ∀ y, X.mem i ζ y) :
    ∃ φ : Y ⟶ Spec (CommRingCat.of (S i)), X.G.overTotal.map φ.op (X.univSec i) = ζ := by
  let 𝒰 := Y.affineOpenCover
  have hj : ∀ j, ∃ c : Spec (𝒰.X j) ⟶ Spec (CommRingCat.of (S i)),
      X.G.overTotal.map c.op (X.univSec i) = X.G.overTotal.map (𝒰.f j).op ζ := fun j =>
    X.exists_map_univSec_eq_affine i _ (fun p => (X.mem_map i (𝒰.f j) ζ p).mpr (h _))
  choose c hc using hj
  have hcompat : ∀ j k, pullback.fst (𝒰.f j) (𝒰.f k) ≫ c j = pullback.snd (𝒰.f j) (𝒰.f k) ≫ c k := by
    intro j k
    apply X.eq_of_map_univSec_eq i
    rw [X.map_comp_apply', X.map_comp_apply', hc, hc, ← X.map_comp_apply', ← X.map_comp_apply',
      pullback.condition]
  refine ⟨𝒰.openCover.glueMorphisms c hcompat, ?_⟩
  have hsep := (((isSheaf_iff_isSheaf_of_type _ _).mp X.hG).isSheafFor _
    𝒰.openCover.mem_grothendieckTopology).isSeparatedFor
  apply hsep.ext
  rintro Z g ⟨j⟩
  rw [← X.map_comp_apply', Scheme.Cover.ι_glueMorphisms]
  exact hc j

noncomputable def f (i : ι) : yoneda.obj (Spec (CommRingCat.of (S i))) ⟶ X.G.overTotal :=
  yonedaEquiv.symm (X.univSec i)

lemma f_app (i : ι) {T : Scheme.{0}} (b : T ⟶ Spec (CommRingCat.of (S i))) :
    (X.f i).app (op T) b = X.G.overTotal.map b.op (X.univSec i) := rfl

theorem isOpenImmersion_presheaf (i : ι) : IsOpenImmersion.presheaf (X.f i) := by
  apply MorphismProperty.relative.of_exists
  intro T g
  have hg : ∀ {T' : Scheme.{0}} (a : T' ⟶ T), g.app (op T') a = X.G.overTotal.map a.op (yonedaEquiv g) :=
    fun a => (map_yonedaEquiv g a).symm
  obtain ⟨φ, hφ⟩ := X.exists_map_univSec_eq i (X.G.overTotal.map (X.W i (yonedaEquiv g)).ι.op (yonedaEquiv g))
    (fun w => (X.mem_map i _ _ w).mpr w.2)
  refine ⟨X.W i (yonedaEquiv g), yoneda.map φ, (X.W i (yonedaEquiv g)).ι, ?_, inferInstance⟩
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨T'⟩
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext c
    change (X.f i).app (op T') (c ≫ φ) = g.app (op T') (c ≫ (X.W i (yonedaEquiv g)).ι)
    rw [f_app, hg, X.map_comp_apply', X.map_comp_apply', hφ]
  · rintro c c' ⟨-, h2⟩
    exact (cancel_mono (X.W i (yonedaEquiv g)).ι).mp h2
  · intro x₂ x₃ hx
    change T' ⟶ Spec (CommRingCat.of (S i)) at x₂
    change T' ⟶ T at x₃
    change (X.f i).app (op T') x₂ = g.app (op T') x₃ at hx
    rw [f_app, hg] at hx
    have hrange : Set.range x₃ ⊆ Set.range (X.W i (yonedaEquiv g)).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      change X.mem i (yonedaEquiv g) (x₃ y)
      rw [← X.mem_map i x₃ _ y, ← hx, X.mem_map i x₂]
      exact X.mem_univSec i _
    refine ⟨IsOpenImmersion.lift _ x₃ hrange, ?_, IsOpenImmersion.lift_fac _ _ _⟩
    change IsOpenImmersion.lift _ x₃ hrange ≫ φ = x₂
    apply X.eq_of_map_univSec_eq i
    rw [X.map_comp_apply', hφ, ← X.map_comp_apply', IsOpenImmersion.lift_fac, ← hx]

theorem isLocallySurjective :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc X.f) := by
  constructor
  intro T ξ
  have hcov : ∀ x : T, ∃ i, x ∈ X.W i ξ := fun x => by
    obtain ⟨inst, s, hs⟩ := X.exists_eq_secOf (X.ptSec ξ x)
    obtain ⟨i, hi⟩ := X.cover _ s
    exact ⟨i, inst, s, hi, hs⟩
  let 𝒲 : T.OpenCover := Scheme.Cover.mkOfCovers ι (fun i => ((X.W i ξ : T.Opens) : Scheme.{0}))
    (fun i => (X.W i ξ).ι) (fun x => by
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, ⟨x, hi⟩, rfl⟩)
  refine GrothendieckTopology.superset_covering _ ?_ 𝒲.mem_grothendieckTopology
  intro Y g hg
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ g).mp hg
  let a' : Y ⟶ (X.W i ξ : Scheme.{0}) := a
  obtain ⟨φ, hφ⟩ := X.exists_map_univSec_eq i (X.G.overTotal.map (X.W i ξ).ι.op ξ)
    (fun w => (X.mem_map i _ _ w).mpr w.2)
  refine ⟨(Sigma.ι (fun i => yoneda.obj (Spec (CommRingCat.of (S i)))) i).app (op Y) (a' ≫ φ), ?_⟩
  show (Sigma.ι (fun i => yoneda.obj (Spec (CommRingCat.of (S i)))) i ≫ Sigma.desc X.f).app (op Y)
    (a' ≫ φ) = X.G.overTotal.map (a' ≫ (X.W i ξ).ι).op ξ
  rw [Sigma.ι_desc, f_app, X.map_comp_apply', hφ, ← X.map_comp_apply']

lemma f_app_id (i : ι) :
    (X.f i).app (op (Spec (CommRingCat.of (S i)))) (𝟙 (Spec (CommRingCat.of (S i)))) =
      ⟨strMap R (S i), X.ev (S i) ((X.chart i (S i)).symm (AlgHom.id R (S i))).1⟩ := by
  rw [f_app, op_id, Functor.map_id_apply]
  rfl

theorem main : ∃ f : ∀ i, yoneda.obj (Spec (CommRingCat.of (S i))) ⟶ X.G.overTotal,
    (∀ i, IsOpenImmersion.presheaf (f i)) ∧
    Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) ∧
    ∀ i, (f i).app (op (Spec (CommRingCat.of (S i)))) (𝟙 (Spec (CommRingCat.of (S i)))) =
      ⟨strMap R (S i), X.ev (S i) ((X.chart i (S i)).symm (AlgHom.id R (S i))).1⟩ :=
  ⟨X.f, X.isOpenImmersion_presheaf, X.isLocallySurjective, X.f_app_id⟩

end Ctx
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart.OpenSubfunctorChart.Ctx"

end OpenSubfunctorChart
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart.OpenSubfunctorChart.Ctx FermatProofs.S_AlgebraicGeometry_Scheme_exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart.OpenSubfunctorChart"

theorem solution
    (R : Type) [CommRing R]
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    (Fmap_comp : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s))
    (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type)
    (ev : ∀ (A : Type) [CommRing A] [Algebra R A],
      F A ≃ G.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))))
    (hG : Presheaf.IsSheaf Scheme.zariskiTopology G.overTotal)
    (hev : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A)
      (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom (algebraMap R B))),
      ev B (Fmap A B φ s) =
        G.map (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))).op (ev A s))
    (ι : Type) (P : ι → ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop)
    (isOpen : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A] (s : F A),
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
          P i B (Fmap A B φ s) ↔ Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U)
    (S : ι → Type) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (chart : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A], {s : F A // P i A s} ≃ (S i →ₐ[R] A))
    (chart_natural : ∀ (i : ι) (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : {s : F A // P i A s}) (h : P i B (Fmap A B φ s.1)),
      chart i B ⟨Fmap A B φ s.1, h⟩ = φ.comp (chart i A s))
    (cover : ∀ (K : Type) [Field K] [Algebra R K] (s : F K), ∃ i, P i K s) :
    ∃ f : ∀ i, yoneda.obj (Spec (CommRingCat.of (S i))) ⟶ G.overTotal,
      (∀ i, IsOpenImmersion.presheaf (f i)) ∧
      Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) ∧
      ∀ i, (f i).app (op (Spec (CommRingCat.of (S i)))) (𝟙 (Spec (CommRingCat.of (S i)))) =
        ⟨Spec.map (CommRingCat.ofHom (algebraMap R (S i))),
          ev (S i) ((chart i (S i)).symm (AlgHom.id R (S i))).1⟩ :=
  OpenSubfunctorChart.Ctx.main (R := R) (ι := ι) (S := S)
    ⟨F, Fmap, Fmap_id, Fmap_comp, G, ev, hG, hev, P, isOpen, chart, chart_natural, cover⟩
end S_AlgebraicGeometry_Scheme_exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

theorem AlgebraicGeometry.Scheme.exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart
    (R : Type) [CommRing R]
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    (Fmap_comp : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s))
    (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type)
    (ev : ∀ (A : Type) [CommRing A] [Algebra R A],
      F A ≃ G.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))))
    (hG : Presheaf.IsSheaf Scheme.zariskiTopology G.overTotal)
    (hev : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A)
      (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom (algebraMap R B))),
      ev B (Fmap A B φ s) =
        G.map (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))).op (ev A s))
    (ι : Type) (P : ι → ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop)
    (isOpen : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A] (s : F A),
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
          P i B (Fmap A B φ s) ↔ Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U)
    (S : ι → Type) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (chart : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A], {s : F A // P i A s} ≃ (S i →ₐ[R] A))
    (chart_natural : ∀ (i : ι) (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : {s : F A // P i A s}) (h : P i B (Fmap A B φ s.1)),
      chart i B ⟨Fmap A B φ s.1, h⟩ = φ.comp (chart i A s))
    (cover : ∀ (K : Type) [Field K] [Algebra R K] (s : F K), ∃ i, P i K s) :
    ∃ f : ∀ i, yoneda.obj (Spec (CommRingCat.of (S i))) ⟶ G.overTotal,
      (∀ i, IsOpenImmersion.presheaf (f i)) ∧
      Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) ∧
      ∀ i, (f i).app (op (Spec (CommRingCat.of (S i)))) (𝟙 (Spec (CommRingCat.of (S i)))) =
        ⟨Spec.map (CommRingCat.ofHom (algebraMap R (S i))),
          ev (S i) ((chart i (S i)).symm (AlgHom.id R (S i))).1⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_represents_of_zariskiSheaf_of_openAffineCover

set_option autoImplicit false

p2m_open "CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits"

namespace ZariskiSheafRepresentability

variable {R : Type} [CommRing R]

noncomputable abbrev strMap (A : Type) [CommRing A] [Algebra R A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

lemma spec_comp_strMap {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ strMap (R := R) A = strMap B := by
  rw [strMap, strMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact φ.comp_algebraMap

section pts

variable (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type) {X : Scheme.{0}}
  (e : G.overTotal.RepresentableBy X)
  (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
  (ev : ∀ (A : Type) [CommRing A] [Algebra R A],
    F A ≃ G.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))))

abbrev Pts (A : Type) [CommRing A] [Algebra R A] : Type :=
  {g : Spec (CommRingCat.of A) ⟶ X // g ≫ e.overTotalBase = strMap A}

variable (A : Type) [CommRing A] [Algebra R A]

noncomputable def toPts (s : F A) : Pts G e A :=
  ⟨e.homEquiv.symm (Functor.OverTotal.ofFibre (Over.mk (strMap A)) (ev A s)), by
    have h := e.overTotal_homEquiv_fst
      (e.homEquiv.symm (Functor.OverTotal.ofFibre (Over.mk (strMap A)) (ev A s)))
    rw [Equiv.apply_symm_apply, Functor.OverTotal.ofFibre_fst] at h
    exact h.symm⟩

noncomputable def ofPts (g : Pts G e A) : F A :=
  (ev A).symm (Functor.OverTotal.toFibre (Over.mk (strMap A)) (e.homEquiv g.1)
    (by rw [e.overTotal_homEquiv_fst]; exact g.2))

lemma ofPts_toPts (s : F A) : ofPts G e F ev A (toPts G e F ev A s) = s := by
  simp only [ofPts, toPts, Equiv.symm_apply_eq]
  exact (Functor.OverTotal.toFibre_congr _ (e.homEquiv.apply_symm_apply _) _ rfl).trans
    (Functor.OverTotal.toFibre_ofFibre _ _)

lemma toPts_ofPts (g : Pts G e A) : toPts G e F ev A (ofPts G e F ev A g) = g := by
  apply Subtype.ext
  simp only [toPts, ofPts, Equiv.apply_symm_apply]
  apply e.homEquiv.injective
  rw [Equiv.apply_symm_apply, Functor.OverTotal.ofFibre_toFibre]

noncomputable def ptEquiv : F A ≃ Pts G e A :=
  ⟨toPts G e F ev A, ofPts G e F ev A, ofPts_toPts G e F ev A, toPts_ofPts G e F ev A⟩

variable {A}

lemma ptEquiv_natural
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (hev : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A)
      (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom (algebraMap R B))),
      ev B (Fmap A B φ s) =
        G.map (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))).op (ev A s))
    (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (s : F A) :
    (ptEquiv G e F ev B (Fmap A B φ s)).1 =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (ptEquiv G e F ev A s).1 := by
  have h := spec_comp_strMap (R := R) φ
  change e.homEquiv.symm (Functor.OverTotal.ofFibre (Over.mk (strMap B)) (ev B (Fmap A B φ s))) =
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      e.homEquiv.symm (Functor.OverTotal.ofFibre (Over.mk (strMap A)) (ev A s))
  rw [hev A B φ s h, e.comp_homEquiv_symm]
  congr 1
  refine Functor.OverTotal.ext' ?_ ?_
  · change strMap B = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ strMap A
    exact h.symm
  · change G.map _ (G.map _ (G.map _ (ev A s))) = G.map _ (G.map _ (ev A s))
    exact ((Functor.map_op_map_op_apply _ _ _).trans (Functor.map_op_map_op_apply _ _ _)).trans
      ((Functor.map_op_apply_eq_of_left_eq _ _ (by simp) _).trans
        (Functor.map_op_map_op_apply _ _ _).symm)

end pts

lemma P_map
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    {ι : Type} (P : ι → ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop)
    (isOpen : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A] (s : F A),
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
          P i B (Fmap A B φ s) ↔ Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U)
    (i : ι) {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (u : {s : F A // P i A s}) : P i B (Fmap A B φ u.1) := by
  obtain ⟨U, -, hU⟩ := isOpen i A u.1
  have huniv : Set.univ ⊆ U := by
    have h := (hU A (AlgHom.id R A)).mp (by rw [Fmap_id]; exact u.2)
    intro x _
    apply h
    exact ⟨x, PrimeSpectrum.ext (Ideal.comap_id x.asIdeal)⟩
  exact (hU B φ).mpr fun _ _ => huniv trivial

end ZariskiSheafRepresentability

open ZariskiSheafRepresentability in
theorem solution
    (R : Type) [CommRing R]
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    (Fmap_comp : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s))
    (sheaf : ∀ (A : Type) [CommRing A] [Algebra R A] (n : ℕ) (f : Fin n → A),
      Ideal.span (Set.range f) = ⊤ →
      ∀ (B : Fin n → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
        [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)] (s : ∀ i, F (B i)),
      (∀ (i j : Fin n) (C : Type) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
          [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
          Fmap _ _ (ρ₁.restrictScalars R) (s i) = Fmap _ _ (ρ₂.restrictScalars R) (s j)) →
      ∃! s₀ : F A, ∀ i, Fmap _ _ (IsScalarTower.toAlgHom R A (B i)) s₀ = s i)
    (ι : Type) (P : ι → ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop)
    (isOpen : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A] (s : F A),
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
          P i B (Fmap A B φ s) ↔ Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U)
    (S : ι → Type) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (chart : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A], {s : F A // P i A s} ≃ (S i →ₐ[R] A))
    (chart_natural : ∀ (i : ι) (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : {s : F A // P i A s}) (h : P i B (Fmap A B φ s.1)),
      chart i B ⟨Fmap A B φ s.1, h⟩ = φ.comp (chart i A s))
    (cover : ∀ (K : Type) [Field K] [Algebra R K] (s : F K), ∃ i, P i K s) :
    ∃ (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of R))
      (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
        F A ≃ {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))})
      (j : ∀ i, Spec (CommRingCat.of (S i)) ⟶ X),
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A),
          (pt B (Fmap A B φ s)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A s).1) ∧
      (∀ i, IsOpenImmersion (j i)) ∧
      (∀ i, j i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R (S i)))) ∧
      (∀ y : X, ∃ i, y ∈ Set.range (j i).base) ∧
      (∀ (i : ι) (A : Type) [CommRing A] [Algebra R A] (s : {s : F A // P i A s}),
          (pt A s.1).1 = Spec.map (CommRingCat.ofHom (chart i A s).toRingHom) ≫ j i) := by
  obtain ⟨G, ev, hG, hev⟩ :=
    AlgebraicGeometry.Scheme.exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away R F Fmap
      Fmap_id Fmap_comp sheaf
  obtain ⟨f, hf, hs, hf1⟩ :=
    AlgebraicGeometry.Scheme.exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart R F Fmap Fmap_id
      Fmap_comp G ev hG hev ι P isOpen S chart chart_natural cover
  let Gs : Sheaf Scheme.zariskiTopology (Type) := ⟨G.overTotal, hG⟩
  have hf' : ∀ i, IsOpenImmersion.presheaf
      (show yoneda.obj (Spec (CommRingCat.of (S i))) ⟶ Gs.1 from f i) := hf
  haveI : Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc (fun i => (show yoneda.obj (Spec (CommRingCat.of (S i))) ⟶ Gs.1 from f i))) := hs
  let e : G.overTotal.RepresentableBy _ := Scheme.LocalRepresentability.representableBy (F := Gs) hf'
  let X := (Scheme.LocalRepresentability.glueData (F := Gs) hf').glued
  let j : ∀ i, Spec (CommRingCat.of (S i)) ⟶ X := fun i =>
    Scheme.LocalRepresentability.toGlued (F := Gs) hf' i

  let u : ∀ i, {s : F (S i) // P i (S i) s} := fun i => (chart i (S i)).symm (AlgHom.id R (S i))
  have hej : ∀ i, e.homEquiv (j i) = ⟨strMap (S i), ev (S i) (u i).1⟩ := fun i => by
    have h1 : e.homEquiv (j i) = yonedaEquiv (f i) :=
      Scheme.LocalRepresentability.yonedaGluedToSheaf_app_toGlued (F := Gs) hf'
    rw [h1, yonedaEquiv_apply]
    exact hf1 i
  have hjp : ∀ i, j i ≫ e.overTotalBase = strMap (S i) := fun i => by
    rw [← e.overTotal_homEquiv_fst, hej]
  have hju : ∀ i, (ptEquiv G e F ev (S i) (u i).1).1 = j i := fun i => by
    change e.homEquiv.symm (Functor.OverTotal.ofFibre (Over.mk (strMap (S i))) (ev (S i) (u i).1)) = j i
    refine (Equiv.symm_apply_eq _).mpr (Eq.trans ?_ (hej i).symm)
    refine Functor.OverTotal.ext' rfl ?_
    change G.map _ (G.map _ (ev (S i) (u i).1)) = ev (S i) (u i).1
    exact Functor.map_op_map_op_apply_eq_self _ _ (by simp) _
  refine ⟨X, e.overTotalBase, fun A _ _ => ptEquiv G e F ev A, j,
    fun A B _ _ _ _ φ s => ptEquiv_natural G e F ev Fmap hev B φ s,
    fun i => inferInstance, hjp, fun y => ?_, fun i A _ _ s => ?_⟩
  · obtain ⟨i, z, hz⟩ := (Scheme.LocalRepresentability.glueData (F := Gs) hf').ι_jointly_surjective y
    exact ⟨i, z, hz⟩
  · have hPu : P i A (Fmap (S i) A (chart i A s) (u i).1) := P_map F Fmap Fmap_id P isOpen i _ (u i)
    have hs' : s = ⟨Fmap (S i) A (chart i A s) (u i).1, hPu⟩ := by
      apply (chart i A).injective
      rw [chart_natural i (S i) A (chart i A s) (u i) hPu]
      change chart i A s = (chart i A s).comp (chart i (S i) ((chart i (S i)).symm (AlgHom.id R (S i))))
      rw [Equiv.apply_symm_apply, AlgHom.comp_id]
    conv_lhs => rw [hs']
    rw [ptEquiv_natural G e F ev Fmap hev A (chart i A s) (u i).1, hju]
end S_AlgebraicGeometry_Scheme_exists_represents_of_zariskiSheaf_of_openAffineCover
end FermatProofs
end
section
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_represents_of_zariskiSheaf_of_openAffineCover
    (R : Type) [CommRing R]
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    (Fmap_comp : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s))
    (sheaf : ∀ (A : Type) [CommRing A] [Algebra R A] (n : ℕ) (f : Fin n → A),
      Ideal.span (Set.range f) = ⊤ →
      ∀ (B : Fin n → Type) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
        [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)] (s : ∀ i, F (B i)),
      (∀ (i j : Fin n) (C : Type) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
          [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
          Fmap _ _ (ρ₁.restrictScalars R) (s i) = Fmap _ _ (ρ₂.restrictScalars R) (s j)) →
      ∃! s₀ : F A, ∀ i, Fmap _ _ (IsScalarTower.toAlgHom R A (B i)) s₀ = s i)
    (ι : Type) (P : ι → ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop)
    (isOpen : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A] (s : F A),
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
          P i B (Fmap A B φ s) ↔ Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U)
    (S : ι → Type) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (chart : ∀ (i : ι) (A : Type) [CommRing A] [Algebra R A], {s : F A // P i A s} ≃ (S i →ₐ[R] A))
    (chart_natural : ∀ (i : ι) (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : {s : F A // P i A s}) (h : P i B (Fmap A B φ s.1)),
      chart i B ⟨Fmap A B φ s.1, h⟩ = φ.comp (chart i A s))
    (cover : ∀ (K : Type) [Field K] [Algebra R K] (s : F K), ∃ i, P i K s) :
    ∃ (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of R))
      (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
        F A ≃ {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))})
      (j : ∀ i, Spec (CommRingCat.of (S i)) ⟶ X),
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A),
          (pt B (Fmap A B φ s)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A s).1) ∧
      (∀ i, IsOpenImmersion (j i)) ∧
      (∀ i, j i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R (S i)))) ∧
      (∀ y : X, ∃ i, y ∈ Set.range (j i).base) ∧
      (∀ (i : ι) (A : Type) [CommRing A] [Algebra R A] (s : {s : F A // P i A s}),
          (pt A s.1).1 = Spec.map (CommRingCat.ofHom (chart i A s).toRingHom) ≫ j i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_represents_of_zariskiSheaf_of_openAffineCover.solution
end
section
namespace FermatProofs.S_Module_Grassmannian_exists_scheme_represents_and_isAffineOpen_chart_cover
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry

namespace GrassmannianRepresentability

variable {R : Type} [CommRing R] {S A : Type} [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]

lemma preimage_comp_algebraMap
    (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of S))
    (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    (Spec.preimage g).hom.comp (algebraMap R S) = algebraMap R A := by
  rw [← Spec.map_preimage g, ← Spec.map_comp] at hg
  have h2 := Spec.map_injective hg
  rw [← CommRingCat.ofHom_hom (Spec.preimage g), ← CommRingCat.ofHom_comp] at h2
  exact congrArg CommRingCat.Hom.hom h2

noncomputable def ptAlgHom
    (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of S))
    (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    S →ₐ[R] A :=
  { (Spec.preimage g).hom with
    commutes' := fun r => by
      have := congrArg (fun f : R →+* A => f r) (preimage_comp_algebraMap g hg)
      simpa using this }

lemma spec_map_ptAlgHom
    (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of S))
    (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    Spec.map (CommRingCat.ofHom (ptAlgHom g hg).toRingHom) = g := by
  conv_rhs => rw [← Spec.map_preimage g]
  rfl

end GrassmannianRepresentability

open GrassmannianRepresentability in
theorem solution
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (k : ℕ) :
    ∃ (Gr : Scheme.{0}) (p : Gr ⟶ Spec (CommRingCat.of R))
      (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
        Module.Grassmannian A (A ⊗[R] M) k ≃
          {g : Spec (CommRingCat.of A) ⟶ Gr // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))})
      (V : (Fin k → M) → Gr.Opens),
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
          (N : Module.Grassmannian A (A ⊗[R] M) k),
        (pt B (Module.Grassmannian.map φ N)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A N).1) ∧
      (⨆ x, V x = ⊤) ∧ (∀ x, IsAffineOpen (V x)) ∧
      (∀ (x : Fin k → M) (A : Type) [CommRing A] [Algebra R A] (N : Module.Grassmannian A (A ⊗[R] M) k),
          Set.range (pt A N).1.base ⊆ (V x : Set Gr) ↔
            Function.Bijective fun v : Fin k → A =>
              ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)) := by
  classical

  choose J hJ chart hcoord hnat using
    fun x : Fin k → M => Module.Grassmannian.exists_chart_equiv_algHom_symmetricAlgebra_quotient R M k x

  obtain ⟨X, p, pt, j, hptnat, hjopen, hjover, hjcover, hjchart⟩ :=
    AlgebraicGeometry.Scheme.exists_represents_of_zariskiSheaf_of_openAffineCover R
      (fun A _ _ => Module.Grassmannian A (A ⊗[R] M) k)
      (fun A B _ _ _ _ φ N => Module.Grassmannian.map φ N)
      (fun A _ _ N => Module.Grassmannian.map_id k (CommAlgCat.of R A) N)
      (fun A B C _ _ _ _ _ _ φ ψ N => Module.Grassmannian.map_comp k φ ψ N)
      (fun A _ _ n f hf B _ _ _ _ _ N hN =>
        Module.Grassmannian.existsUnique_forall_map_toAlgHom_eq_of_isLocalization_away R M k A n f hf B N hN)
      (Fin k → M)
      (fun x A _ _ N => Function.Bijective fun v : Fin k → A =>
        ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i))
      (fun x A _ _ N =>
        Module.Grassmannian.exists_isOpen_forall_bijective_map_iff_range_comap_subset R M k x A N)
      (fun x => SymmetricAlgebra R (Fin k → M) ⧸ J x)
      (fun x A _ _ => chart x A)
      (fun x A B _ _ _ _ φ N h => by
        obtain ⟨h', e⟩ := (hnat x) A B φ N
        exact e)
      (fun K _ _ N => by
        obtain ⟨I, -, hI⟩ := Module.Grassmannian.exists_injective_and_bijective_of_span_eq_top R M k M id
          (by simp) K N
        exact ⟨I, hI⟩)
  refine ⟨X, p, pt, fun x => (j x).opensRange, hptnat, ?_, fun x => isAffineOpen_opensRange (j x), ?_⟩
  ·
    refine top_le_iff.mp fun y _ => ?_
    obtain ⟨x, hx⟩ := hjcover y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx⟩
  · intro x A _ _ N
    constructor
    ·
      intro hsub
      have hsub' : Set.range (pt A N).1 ⊆ Set.range (j x) := hsub
      let g' := IsOpenImmersion.lift (j x) (pt A N).1 hsub'
      have hg'fac : g' ≫ j x = (pt A N).1 := IsOpenImmersion.lift_fac _ _ _
      have hg'over : g' ≫ Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R (Fin k → M) ⧸ J x))) =
          Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
        rw [← hjover x, ← Category.assoc, hg'fac]
        exact (pt A N).2
      let f : (SymmetricAlgebra R (Fin k → M) ⧸ J x) →ₐ[R] A := ptAlgHom g' hg'over
      let N' : {N : Module.Grassmannian A (A ⊗[R] M) k //
          Function.Bijective fun v : Fin k → A => ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)} :=
        (chart x A).symm f
      have hN' : (pt A N'.1).1 = (pt A N).1 := by
        rw [hjchart x A N', Equiv.apply_symm_apply, spec_map_ptAlgHom, hg'fac]
      have hNN' : N'.1 = N := (pt A).injective (Subtype.ext hN')
      rw [← hNN']
      exact N'.2
    · intro hN
      rw [hjchart x A ⟨N, hN⟩]
      rintro _ ⟨y, rfl⟩
      exact ⟨(Spec.map (CommRingCat.ofHom (chart x A ⟨N, hN⟩).toRingHom)) y, rfl⟩
end S_Module_Grassmannian_exists_scheme_represents_and_isAffineOpen_chart_cover
end FermatProofs
end
section
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry

theorem Module.Grassmannian.exists_scheme_represents_and_isAffineOpen_chart_cover
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (k : ℕ) :
    ∃ (Gr : Scheme.{0}) (p : Gr ⟶ Spec (CommRingCat.of R))
      (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
        Module.Grassmannian A (A ⊗[R] M) k ≃
          {g : Spec (CommRingCat.of A) ⟶ Gr // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))})
      (V : (Fin k → M) → Gr.Opens),
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
          (N : Module.Grassmannian A (A ⊗[R] M) k),
        (pt B (Module.Grassmannian.map φ N)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A N).1) ∧
      (⨆ x, V x = ⊤) ∧ (∀ x, IsAffineOpen (V x)) ∧
      (∀ (x : Fin k → M) (A : Type) [CommRing A] [Algebra R A] (N : Module.Grassmannian A (A ⊗[R] M) k),
          Set.range (pt A N).1.base ⊆ (V x : Set Gr) ↔
            Function.Bijective fun v : Fin k → A =>
              ∑ i, v i • N.toSubmodule.mkQ ((1 : A) ⊗ₜ[R] x i)) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Grassmannian_exists_scheme_represents_and_isAffineOpen_chart_cover.solution
end
section
namespace FermatProofs.S_Module_Grassmannian_exists_scheme_represents_and_isClosedImmersion_toProjSpace
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (k : ℕ) :
    ∃ (Gr : Scheme.{0}) (p : Gr ⟶ Spec (CommRingCat.of R))
      (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
        Module.Grassmannian A (A ⊗[R] M) k ≃
          {g : Spec (CommRingCat.of A) ⟶ Gr // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))}),
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
          (N : Module.Grassmannian A (A ⊗[R] M) k),
        (pt B (Module.Grassmannian.map φ N)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A N).1) ∧
      ∃ (m : ℕ) (ι : Gr ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)),
        IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R m = p := by
  obtain ⟨Gr, p, pt, V, hnat, hV, hVaff, open_chart_condition⟩ :=
    Module.Grassmannian.exists_scheme_represents_and_isAffineOpen_chart_cover R M k
  exact ⟨Gr, p, pt, hnat,
    Module.Grassmannian.exists_isClosedImmersion_toProjSpace_of_represents R M k Gr p pt hnat V hV hVaff open_chart_condition⟩
end S_Module_Grassmannian_exists_scheme_represents_and_isClosedImmersion_toProjSpace
end FermatProofs
end
section
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem Module.Grassmannian.exists_scheme_represents_and_isClosedImmersion_toProjSpace
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (k : ℕ) :
    ∃ (Gr : Scheme.{0}) (p : Gr ⟶ Spec (CommRingCat.of R))
      (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
        Module.Grassmannian A (A ⊗[R] M) k ≃
          {g : Spec (CommRingCat.of A) ⟶ Gr // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))}),
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
          (N : Module.Grassmannian A (A ⊗[R] M) k),
        (pt B (Module.Grassmannian.map φ N)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A N).1) ∧
      ∃ (m : ℕ) (ι : Gr ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)),
        IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R m = p := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Grassmannian_exists_scheme_represents_and_isClosedImmersion_toProjSpace.solution
end
