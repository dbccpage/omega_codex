import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.MacaulayPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.GradedRings.MacaulayHyperplaneRestriction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GenericLinearFormRegular
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.MacaulayBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.MonomialIdealMaximalGrowth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GradedPieceBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.HilbertFunctionOfMaximalGrowth
section
namespace FermatProofs.S_Module_free_quotient_range_of_ker_baseChange_residueField_le

set_option autoImplicit false

open scoped TensorProduct

universe u v w

namespace TorFreenessCriterion

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem rangeRestrict_comp_ker_subtype (f : M →ₗ[R] N) :
    f.rangeRestrict.comp (LinearMap.ker f).subtype = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  change f x = 0
  exact x.2

theorem subtype_comp_rangeRestrict (f : M →ₗ[R] N) :
    (LinearMap.range f).subtype.comp f.rangeRestrict = f :=
  LinearMap.ext fun _ => rfl

theorem lTensor_subtype_range_injective (A : Type*) [CommRing A] [Algebra R A] (f : M →ₗ[R] N)
    (h : LinearMap.ker (f.baseChange A) ≤
      LinearMap.range ((LinearMap.ker f).subtype.baseChange A)) :
    Function.Injective ((LinearMap.range f).subtype.lTensor A) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have hsurj : Function.Surjective (f.rangeRestrict.lTensor A) :=
    LinearMap.lTensor_surjective A (LinearMap.surjective_rangeRestrict f)
  obtain ⟨y, rfl⟩ := hsurj x
  have hy : y ∈ LinearMap.ker (f.baseChange A) := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, subtype_comp_rangeRestrict] at hx
    exact hx
  obtain ⟨z, hz⟩ := h hy
  rw [Submodule.mem_bot, ← hz]
  change f.rangeRestrict.lTensor A ((LinearMap.ker f).subtype.lTensor A z) = 0
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, rangeRestrict_comp_ker_subtype,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

theorem free_quotient_range [IsLocalRing R] [Module.Finite R M] [Module.Finite R N]
    [Module.Free R N] (f : M →ₗ[R] N)
    (h : LinearMap.ker (f.baseChange (IsLocalRing.ResidueField R)) ≤
      LinearMap.range ((LinearMap.ker f).subtype.baseChange (IsLocalRing.ResidueField R))) :
    Module.Free R (N ⧸ LinearMap.range f) :=
  Module.free_of_lTensor_residueField_injective (LinearMap.range f).subtype
    (LinearMap.range f).mkQ (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    (lTensor_subtype_range_injective (IsLocalRing.ResidueField R) f h)

end TorFreenessCriterion

theorem solution
    {R : Type u} [CommRing R] [IsLocalRing R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Finite R N] [Module.Free R N] (f : M →ₗ[R] N)
    (h : LinearMap.ker (f.baseChange (IsLocalRing.ResidueField R)) ≤
      LinearMap.range ((LinearMap.ker f).subtype.baseChange (IsLocalRing.ResidueField R))) :
    Module.Free R (N ⧸ LinearMap.range f) :=
  TorFreenessCriterion.free_quotient_range f h
end S_Module_free_quotient_range_of_ker_baseChange_residueField_le
end FermatProofs
end
section

set_option autoImplicit false

universe u v w

open scoped TensorProduct

theorem Module.free_quotient_range_of_ker_baseChange_residueField_le
    {R : Type u} [CommRing R] [IsLocalRing R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Finite R N] [Module.Free R N] (f : M →ₗ[R] N)
    (h : LinearMap.ker (f.baseChange (IsLocalRing.ResidueField R)) ≤
      LinearMap.range ((LinearMap.ker f).subtype.baseChange (IsLocalRing.ResidueField R))) :
    Module.Free R (N ⧸ LinearMap.range f) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_free_quotient_range_of_ker_baseChange_residueField_le.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_free_piece_of_isLocalRing_of_forall_relation_mem_span

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GotzmannLocalLifting

variable {n : ℕ}

section Pieces

variable {A : Type} [CommRing A]

theorem finite_homogeneousSubmodule (A : Type) [CommRing A] (d : ℕ) :
    Module.Finite A ↥(homogeneousSubmodule (Fin (n + 1)) A d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {x : Fin (n + 1) →₀ ℕ | x.degree = d} :=
    ((Finsupp.finite_of_degree_le d).subset fun x (hx : x.degree = d) => le_of_eq hx).to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport A {x : Fin (n + 1) →₀ ℕ | x.degree = d})

theorem free_homogeneousSubmodule (A : Type) [CommRing A] (d : ℕ) :
    Module.Free A ↥(homogeneousSubmodule (Fin (n + 1)) A d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  exact Module.Free.of_basis (MvPolynomial.basisRestrictSupport A {x : Fin (n + 1) →₀ ℕ | x.degree = d})

theorem decompose_eq (q : MvPolynomial (Fin (n + 1)) A) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) A) q d : MvPolynomial (Fin (n + 1)) A) =
      homogeneousComponent d q :=
  MvPolynomial.decomposition.decompose'_apply q d

private noncomputable def _root_.GotzmannLocalLifting.proj (A : Type) [CommRing A] (d : ℕ) :
    MvPolynomial (Fin (n + 1)) A →ₗ[A] ↥(homogeneousSubmodule (Fin (n + 1)) A d) :=
  LinearMap.codRestrict (homogeneousSubmodule (Fin (n + 1)) A d)
    ((homogeneousComponent d : MvPolynomial (Fin (n + 1)) A →ₗ[A] MvPolynomial (Fin (n + 1)) A))
    (fun p => homogeneousComponent_mem d p)

p2m_export "GotzmannLocalLifting" "proj"
@[scoped simp] theorem proj_apply_coe (d : ℕ) (p : MvPolynomial (Fin (n + 1)) A) :
    (proj A d p : MvPolynomial (Fin (n + 1)) A) = homogeneousComponent d p := rfl

theorem proj_of_mem (d : ℕ) (p : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    proj A d (p : MvPolynomial (Fin (n + 1)) A) = p := by
  apply Subtype.ext
  rw [proj_apply_coe, homogeneousComponent_of_mem p.2, if_pos rfl]

theorem homogeneousComponent_mul_add {F : MvPolynomial (Fin (n + 1)) A} {m : ℕ} (hF : F.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) A) (d : ℕ) :
    homogeneousComponent (m + d) (a * F) = homogeneousComponent d a * F := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) A)
    (a := a) (show F ∈ homogeneousSubmodule (Fin (n + 1)) A m from hF) (Nat.le_add_right m d)
  rw [decompose_eq, decompose_eq, Nat.add_sub_cancel_left] at this
  exact this

theorem homogeneousComponent_mul_of_lt {F : MvPolynomial (Fin (n + 1)) A} {m : ℕ} (hF : F.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) A) {e : ℕ} (he : e < m) :
    homogeneousComponent e (a * F) = 0 := by
  classical
  have := DirectSum.coe_decompose_mul_of_right_mem (𝒜 := homogeneousSubmodule (Fin (n + 1)) A)
    (a := a) e (show F ∈ homogeneousSubmodule (Fin (n + 1)) A m from hF)
  rw [decompose_eq, if_neg (not_le.mpr he)] at this
  exact this

theorem map_homogeneousComponent {B : Type} [CommRing B] (f : A →+* B) (d : ℕ)
    (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial.map f (homogeneousComponent d p) = homogeneousComponent d (MvPolynomial.map f p) := by
  ext s
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

end Pieces

section SpanF

variable {A : Type} [CommRing A] {g m : ℕ}
  (F : Fin g → MvPolynomial (Fin (n + 1)) A) (hF : ∀ i, (F i).IsHomogeneous m)

theorem mem_span_iff (u : MvPolynomial (Fin (n + 1)) A) :
    u ∈ Ideal.span (Set.range F) ↔ ∃ a : Fin g → MvPolynomial (Fin (n + 1)) A, ∑ i, a i * F i = u :=
  Ideal.mem_span_range_iff_exists_fun

theorem sum_mul_mem (a : Fin g → MvPolynomial (Fin (n + 1)) A) :
    ∑ i, a i * F i ∈ Ideal.span (Set.range F) :=
  (mem_span_iff F _).mpr ⟨a, rfl⟩

include hF

theorem homogeneousComponent_sum_mul_add (a : Fin g → MvPolynomial (Fin (n + 1)) A) (d : ℕ) :
    homogeneousComponent (m + d) (∑ i, a i * F i) = ∑ i, homogeneousComponent d (a i) * F i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => homogeneousComponent_mul_add (hF i) (a i) d

theorem homogeneousComponent_sum_mul_of_lt (a : Fin g → MvPolynomial (Fin (n + 1)) A) {e : ℕ} (he : e < m) :
    homogeneousComponent e (∑ i, a i * F i) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => homogeneousComponent_mul_of_lt (hF i) (a i) he

theorem isHomogeneous_sum_mul (a : Fin g → MvPolynomial (Fin (n + 1)) A) (d : ℕ)
    (ha : ∀ i, (a i).IsHomogeneous d) : (∑ i, a i * F i).IsHomogeneous (m + d) := by
  rw [Nat.add_comm m d]
  exact IsHomogeneous.sum _ _ _ fun i _ => (ha i).mul (hF i)

theorem exists_eq_sum_of_mem (u : MvPolynomial (Fin (n + 1)) A) (hu : u ∈ Ideal.span (Set.range F)) (d : ℕ)
    (hud : u.IsHomogeneous (m + d)) :
    ∃ a : Fin g → MvPolynomial (Fin (n + 1)) A, (∀ i, (a i).IsHomogeneous d) ∧ ∑ i, a i * F i = u := by
  obtain ⟨a, rfl⟩ := (mem_span_iff F _).mp hu
  refine ⟨fun i => homogeneousComponent d (a i), fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← homogeneousComponent_sum_mul_add F hF,
    homogeneousComponent_of_mem (show ∑ i, a i * F i ∈ homogeneousSubmodule (Fin (n + 1)) A (m + d) from hud),
    if_pos rfl]

theorem eq_zero_of_mem_of_lt (u : MvPolynomial (Fin (n + 1)) A) (hu : u ∈ Ideal.span (Set.range F)) {e : ℕ}
    (he : e < m) (hue : u.IsHomogeneous e) : u = 0 := by
  obtain ⟨a, rfl⟩ := (mem_span_iff F _).mp hu
  have := homogeneousComponent_sum_mul_of_lt F hF a he
  rwa [homogeneousComponent_of_mem (show ∑ i, a i * F i ∈ homogeneousSubmodule (Fin (n + 1)) A e from hue),
    if_pos rfl] at this

theorem homogeneousComponent_mem_span {u : MvPolynomial (Fin (n + 1)) A} (hu : u ∈ Ideal.span (Set.range F))
    (e : ℕ) : homogeneousComponent e u ∈ Ideal.span (Set.range F) := by
  have H := Ideal.homogeneous_span (homogeneousSubmodule (Fin (n + 1)) A) (Set.range F)
    (by rintro _ ⟨i, rfl⟩; exact ⟨m, hF i⟩)
  have := H e hu
  rwa [decompose_eq] at this

end SpanF

section Local

variable {A : Type} [CommRing A] [IsLocalRing A]

def InM (p : MvPolynomial (Fin (n + 1)) A) : Prop := ∀ s, coeff s p ∈ IsLocalRing.maximalIdeal A

theorem inM_iff_map_eq_zero (p : MvPolynomial (Fin (n + 1)) A) :
    InM p ↔ MvPolynomial.map (IsLocalRing.residue A) p = 0 := by
  simp only [InM, CompatibilityTheory.MvPolynomial.ext_iff, CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero, IsLocalRing.residue_eq_zero_iff]

theorem inM_iff_mem_smul_top (p : MvPolynomial (Fin (n + 1)) A) :
    InM p ↔ p ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (MvPolynomial (Fin (n + 1)) A)) := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, MvPolynomial.algebraMap_eq, MvPolynomial.mem_map_C_iff]
  rfl

theorem InM.zero : InM (0 : MvPolynomial (Fin (n + 1)) A) := fun s => by simp

theorem InM.add {p q : MvPolynomial (Fin (n + 1)) A} (hp : InM p) (hq : InM q) : InM (p + q) := by
  rw [inM_iff_map_eq_zero] at *
  simp [hp, hq]

theorem InM.sub {p q : MvPolynomial (Fin (n + 1)) A} (hp : InM p) (hq : InM q) : InM (p - q) := by
  rw [inM_iff_map_eq_zero] at *
  simp [hp, hq]

theorem InM.mul_left {p : MvPolynomial (Fin (n + 1)) A} (q : MvPolynomial (Fin (n + 1)) A) (hp : InM p) :
    InM (q * p) := by
  rw [inM_iff_map_eq_zero] at *
  simp [hp]

theorem InM.smul {p : MvPolynomial (Fin (n + 1)) A} (a : A) (hp : InM p) : InM (a • p) := by
  rw [smul_eq_C_mul]; exact hp.mul_left _

theorem inM_smul_of_mem {a : A} (ha : a ∈ IsLocalRing.maximalIdeal A) (p : MvPolynomial (Fin (n + 1)) A) :
    InM (a • p) := fun s => by
  rw [CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ ha

theorem InM.sum {ι : Type} (s : Finset ι) {p : ι → MvPolynomial (Fin (n + 1)) A} (hp : ∀ i ∈ s, InM (p i)) :
    InM (∑ i ∈ s, p i) := by
  simp only [inM_iff_map_eq_zero, map_sum] at *
  exact Finset.sum_eq_zero hp

theorem InM.homogeneousComponent {p : MvPolynomial (Fin (n + 1)) A} (hp : InM p) (d : ℕ) :
    InM (homogeneousComponent d p) := fun s => by
  rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent]
  split_ifs
  · exact hp s
  · exact Submodule.zero_mem _

theorem inM_of_mem_smul (N : Submodule A (MvPolynomial (Fin (n + 1)) A)) {p : MvPolynomial (Fin (n + 1)) A}
    (hp : p ∈ IsLocalRing.maximalIdeal A • N) : InM p :=
  Submodule.smul_induction_on hp (fun _ ha q _ => inM_smul_of_mem ha q) (fun _ _ => InM.add)

theorem mem_smul_top_of_inM {e : ℕ} (p : ↥(homogeneousSubmodule (Fin (n + 1)) A e))
    (hp : InM (p : MvPolynomial (Fin (n + 1)) A)) :
    p ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A ↥(homogeneousSubmodule (Fin (n + 1)) A e)) := by
  have h1 := (inM_iff_mem_smul_top _).mp hp
  have h2 : proj A e (p : MvPolynomial (Fin (n + 1)) A) ∈
      (IsLocalRing.maximalIdeal A • (⊤ : Submodule A (MvPolynomial (Fin (n + 1)) A))).map (proj A e) :=
    Submodule.mem_map_of_mem h1
  rw [Submodule.map_smul'', proj_of_mem] at h2
  exact Submodule.smul_mono le_rfl le_top h2

theorem inM_of_mem_smul_top {e : ℕ} (p : ↥(homogeneousSubmodule (Fin (n + 1)) A e))
    (hp : p ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A ↥(homogeneousSubmodule (Fin (n + 1)) A e))) :
    InM (p : MvPolynomial (Fin (n + 1)) A) := by
  have h2 := Submodule.mem_map_of_mem (f := (homogeneousSubmodule (Fin (n + 1)) A e).subtype) hp
  rw [Submodule.map_smul''] at h2
  exact inM_of_mem_smul _ h2

theorem one_tmul_eq_zero_iff {V : Type} [AddCommGroup V] [Module A V] (v : V) :
    (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] v = 0 ↔ v ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A V) := by
  rw [← Submodule.Quotient.mk_eq_zero (IsLocalRing.maximalIdeal A • (⊤ : Submodule A V)),
    ← (TensorProduct.quotTensorEquivQuotSMul V (IsLocalRing.maximalIdeal A)).symm.map_eq_zero_iff,
    TensorProduct.quotTensorEquivQuotSMul_symm_mk]
  exact Iff.rfl

variable {g m : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) A)

def Lifts (d : ℕ) : Prop :=
  ∀ a : Fin g → MvPolynomial (Fin (n + 1)) A, (∀ i, (a i).IsHomogeneous d) → InM (∑ i, a i * F i) →
    ∃ μ : Fin g → MvPolynomial (Fin (n + 1)) A, (∀ i, InM (μ i)) ∧ ∑ i, a i * F i = ∑ i, μ i * F i

theorem exists_eq_sum_of_mem_smul {y : MvPolynomial (Fin (n + 1)) A}
    (hy : y ∈ IsLocalRing.maximalIdeal A • (Ideal.span (Set.range F)).restrictScalars A) :
    ∃ μ : Fin g → MvPolynomial (Fin (n + 1)) A, (∀ i, InM (μ i)) ∧ y = ∑ i, μ i * F i := by
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro a ha w hw
    obtain ⟨b, rfl⟩ := (mem_span_iff F w).mp hw
    refine ⟨fun i => a • b i, fun i => inM_smul_of_mem ha _, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_mul_assoc a (b i) (F i)).symm
  · rintro x y ⟨μ, hμ, rfl⟩ ⟨ν, hν, rfl⟩
    refine ⟨fun i => μ i + ν i, fun i => (hμ i).add (hν i), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm

variable (hF : ∀ i, (F i).IsHomogeneous m)
include hF

theorem lifts_of_projective (d : ℕ) (hproj : Module.Projective A (piece (Ideal.span (Set.range F)) (m + d))) :
    Lifts F d := by
  intro a ha hInM
  set I := Ideal.span (Set.range F) with hI
  let N := ↥(homogeneousSubmodule (Fin (n + 1)) A (m + d))
  let K : Submodule A N := Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A (m + d)).subtype
    (I.restrictScalars A)

  obtain ⟨s, hs⟩ := Module.projective_lifting_property K.mkQ (LinearMap.id) (Submodule.mkQ_surjective K)
  have hs' : ∀ z, K.mkQ (s z) = z := fun z => LinearMap.congr_fun hs z
  have hr_mem : ∀ x : N, (LinearMap.id - s ∘ₗ K.mkQ : N →ₗ[A] N) x ∈ K := by
    intro x
    have h : K.mkQ ((LinearMap.id - s ∘ₗ K.mkQ : N →ₗ[A] N) x) = 0 := by
      rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hs', LinearMap.id_apply, sub_self]
    exact (Submodule.Quotient.mk_eq_zero K).mp h
  let r : N →ₗ[A] K := LinearMap.codRestrict K (LinearMap.id - s ∘ₗ K.mkQ : N →ₗ[A] N) hr_mem

  set y := ∑ i, a i * F i with hy
  have hyh : y ∈ homogeneousSubmodule (Fin (n + 1)) A (m + d) := isHomogeneous_sum_mul F hF a d ha
  have hyI : y ∈ I := sum_mul_mem F a
  let yN : N := ⟨y, hyh⟩
  have hyK : yN ∈ K := by
    change ((yN : N) : MvPolynomial (Fin (n + 1)) A) ∈ I
    exact hyI
  have hyN : yN ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N) := mem_smul_top_of_inM yN hInM

  have hryN : (r yN : N) = yN := by
    change (LinearMap.id - s ∘ₗ K.mkQ : N →ₗ[A] N) yN = yN
    have : K.mkQ yN = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hyK
    rw [LinearMap.sub_apply, LinearMap.comp_apply, this, map_zero, LinearMap.id_apply, sub_zero]
  have h1 : r yN ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A K) := by
    have := Submodule.mem_map_of_mem (f := r) hyN
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this

  have h2 : y ∈ IsLocalRing.maximalIdeal A • I.restrictScalars A := by
    have := Submodule.mem_map_of_mem (f := (homogeneousSubmodule (Fin (n + 1)) A (m + d)).subtype ∘ₗ K.subtype) h1
    rw [Submodule.map_smul''] at this
    have hle : (⊤ : Submodule A K).map ((homogeneousSubmodule (Fin (n + 1)) A (m + d)).subtype ∘ₗ K.subtype) ≤
        I.restrictScalars A := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have hyeq : ((homogeneousSubmodule (Fin (n + 1)) A (m + d)).subtype ∘ₗ K.subtype) (r yN) = y := by
      change ((r yN : N) : MvPolynomial (Fin (n + 1)) A) = y
      rw [hryN]
    rw [hyeq] at this
    exact Submodule.smul_mono le_rfl hle this
  obtain ⟨μ, hμ, hμeq⟩ := exists_eq_sum_of_mem_smul F h2
  exact ⟨μ, hμ, hμeq⟩

omit hF in

theorem lifts_of_forall_relation (h0 : Lifts F 0) (h1 : Lifts F 1)
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A)),
      (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * MvPolynomial.map (IsLocalRing.residue A) (F i) = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A))
        {l : Fin g → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A) |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧
          ∑ i, l i * MvPolynomial.map (IsLocalRing.residue A) (F i) = 0})
    (d : ℕ) : Lifts F d := by
  classical
  intro a ha hInM
  set ρ : MvPolynomial (Fin (n + 1)) A →+* MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A) :=
    MvPolynomial.map (IsLocalRing.residue A) with hρ
  set S : Set (Fin g → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A)) :=
    {l | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * ρ (F i) = 0} with hS

  have hsyz : ∑ i, ρ (a i) * ρ (F i) = 0 := by
    have := (inM_iff_map_eq_zero _).mp hInM
    simpa [map_sum, map_mul] using this
  have hc := hrel d (fun i => ρ (a i)) (fun i => (ha i).map _) hsyz
  rw [Submodule.mem_span_iff_exists_finset_subset] at hc
  obtain ⟨cf, t, ht, -, hsum⟩ := hc

  have hlift : ∀ l ∈ S, ∃ L : Fin g → MvPolynomial (Fin (n + 1)) A, (∀ i, ρ (L i) = l i) ∧ ∑ i, L i * F i = 0 := by
    rintro l ⟨⟨d', hd', hl⟩, hl0⟩
    have hex : ∀ i, ∃ Li : MvPolynomial (Fin (n + 1)) A, ρ Li = l i ∧ Li.IsHomogeneous d' := fun i => by
      obtain ⟨q, hq⟩ := MvPolynomial.map_surjective (IsLocalRing.residue A) IsLocalRing.residue_surjective (l i)
      refine ⟨homogeneousComponent d' q, ?_, homogeneousComponent_isHomogeneous _ _⟩
      rw [hρ, map_homogeneousComponent, hq,
        homogeneousComponent_of_mem (show l i ∈ homogeneousSubmodule _ _ d' from hl i), if_pos rfl]
    choose L hLρ hLh using hex
    have hInM' : InM (∑ i, L i * F i) := by
      rw [inM_iff_map_eq_zero, ← hρ, map_sum]
      simpa [map_mul, hLρ] using hl0
    have hLd : Lifts F d' := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd' with rfl | rfl
      · exact h0
      · exact h1
    obtain ⟨μ, hμ, hμeq⟩ := hLd L hLh hInM'
    refine ⟨fun i => L i - μ i, fun i => ?_, ?_⟩
    · rw [map_sub, hLρ, (inM_iff_map_eq_zero _).mp (hμ i), sub_zero]
    · simp only [sub_mul, Finset.sum_sub_distrib, hμeq, sub_self]
  choose! L hLρ hL0 using hlift

  have hcf : ∀ l, ∃ C' : MvPolynomial (Fin (n + 1)) A, ρ C' = cf l := fun l =>
    MvPolynomial.map_surjective (IsLocalRing.residue A) IsLocalRing.residue_surjective _
  choose Cf hCf using hcf
  refine ⟨fun i => a i - ∑ l ∈ t, Cf l * L l i, fun i => ?_, ?_⟩
  ·
    rw [inM_iff_map_eq_zero, ← hρ, map_sub, map_sum]
    have hi := congrFun hsum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [← hi]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, hCf, hLρ l (ht hl)]
  ·
    have hzero : ∑ i, (∑ l ∈ t, Cf l * L l i) * F i = 0 := by
      calc ∑ i, (∑ l ∈ t, Cf l * L l i) * F i = ∑ i, ∑ l ∈ t, Cf l * L l i * F i :=
              Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
        _ = ∑ l ∈ t, ∑ i, Cf l * L l i * F i := Finset.sum_comm
        _ = ∑ l ∈ t, Cf l * ∑ i, L l i * F i := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
        _ = 0 := Finset.sum_eq_zero fun l hl => by rw [hL0 l (ht hl), mul_zero]
    have : ∑ i, (a i - ∑ l ∈ t, Cf l * L l i) * F i = ∑ i, a i * F i - ∑ i, (∑ l ∈ t, Cf l * L l i) * F i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
    rw [this, hzero, sub_zero]

noncomputable def presMap (d : ℕ) :
    (Fin g → ↥(homogeneousSubmodule (Fin (n + 1)) A d)) →ₗ[A] ↥(homogeneousSubmodule (Fin (n + 1)) A (m + d)) :=
  LinearMap.codRestrict (homogeneousSubmodule (Fin (n + 1)) A (m + d))
    (∑ i : Fin g, LinearMap.mulRight A (F i) ∘ₗ (homogeneousSubmodule (Fin (n + 1)) A d).subtype ∘ₗ
      LinearMap.proj i)
    (fun a => by
      have : (∑ i : Fin g, LinearMap.mulRight A (F i) ∘ₗ (homogeneousSubmodule (Fin (n + 1)) A d).subtype ∘ₗ
          LinearMap.proj i) a = ∑ i, (a i : MvPolynomial (Fin (n + 1)) A) * F i := by
        simp [LinearMap.sum_apply]
      rw [this]
      exact isHomogeneous_sum_mul F hF (fun i => (a i : MvPolynomial (Fin (n + 1)) A)) d (fun i => (a i).2))

omit [IsLocalRing A] in
theorem presMap_apply_coe (d : ℕ) (a : Fin g → ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    (presMap F hF d a : MvPolynomial (Fin (n + 1)) A) = ∑ i, (a i : MvPolynomial (Fin (n + 1)) A) * F i := by
  simp [presMap, LinearMap.sum_apply]

omit [IsLocalRing A] in
theorem range_presMap (d : ℕ) :
    LinearMap.range (presMap F hF d) =
      Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A (m + d)).subtype
        ((Ideal.span (Set.range F)).restrictScalars A) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    change (presMap F hF d a : MvPolynomial (Fin (n + 1)) A) ∈ Ideal.span (Set.range F)
    rw [presMap_apply_coe]
    exact sum_mul_mem F _
  · intro hx
    change (x : MvPolynomial (Fin (n + 1)) A) ∈ Ideal.span (Set.range F) at hx
    obtain ⟨a, ha, hax⟩ := exists_eq_sum_of_mem F hF x hx d x.2
    refine ⟨fun i => ⟨a i, ha i⟩, Subtype.ext ?_⟩
    rw [presMap_apply_coe]
    exact hax

theorem free_piece_add (d : ℕ) (hL : Lifts F d) : Module.Free A (piece (Ideal.span (Set.range F)) (m + d)) := by
  classical
  haveI := finite_homogeneousSubmodule (n := n) A d
  haveI := finite_homogeneousSubmodule (n := n) A (m + d)
  haveI := free_homogeneousSubmodule (n := n) A (m + d)
  set f := presMap F hF d with hf
  have hker : LinearMap.ker (f.baseChange (IsLocalRing.ResidueField A)) ≤
      LinearMap.range ((LinearMap.ker f).subtype.baseChange (IsLocalRing.ResidueField A)) := by
    intro z hz
    obtain ⟨a, rfl⟩ := TensorProduct.mk_surjective A (Fin g → ↥(homogeneousSubmodule (Fin (n + 1)) A d))
      (IsLocalRing.ResidueField A) IsLocalRing.residue_surjective z
    change f.baseChange (IsLocalRing.ResidueField A) ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] a) = 0 at hz
    rw [LinearMap.baseChange_tmul] at hz

    have h1 := (one_tmul_eq_zero_iff _).mp hz
    have h2 : InM (∑ i, (a i : MvPolynomial (Fin (n + 1)) A) * F i) := by
      rw [← presMap_apply_coe F hF d a]
      exact inM_of_mem_smul_top _ h1
    obtain ⟨μ, hμ, hμeq⟩ := hL (fun i => (a i : MvPolynomial (Fin (n + 1)) A)) (fun i => (a i).2) h2

    let a' : Fin g → ↥(homogeneousSubmodule (Fin (n + 1)) A d) := fun i =>
      ⟨homogeneousComponent d (μ i), homogeneousComponent_mem d (μ i)⟩
    have ha' : f a' = f a := by
      apply Subtype.ext
      rw [hf, presMap_apply_coe, presMap_apply_coe]
      change ∑ i, homogeneousComponent d (μ i) * F i = ∑ i, (a i : MvPolynomial (Fin (n + 1)) A) * F i
      rw [← homogeneousComponent_sum_mul_add F hF μ d, ← hμeq,
        homogeneousComponent_of_mem (isHomogeneous_sum_mul F hF _ d fun i => (a i).2), if_pos rfl]
    have hker' : a - a' ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, ha', sub_self]
    have ha'mem : a' ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Fin g → ↥(homogeneousSubmodule (Fin (n + 1)) A d))) := by
      rw [← Finset.univ_sum_single a']
      refine Submodule.sum_mem _ fun i _ => ?_
      have hi : a' i ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :=
        mem_smul_top_of_inM (a' i) ((hμ i).homogeneousComponent d)
      have := Submodule.mem_map_of_mem (f := LinearMap.single A (fun _ : Fin g => ↥(homogeneousSubmodule (Fin (n + 1)) A d)) i) hi
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    have hzero : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] a' = 0 := (one_tmul_eq_zero_iff _).mpr ha'mem
    refine ⟨(1 : IsLocalRing.ResidueField A) ⊗ₜ[A] ⟨a - a', hker'⟩, ?_⟩
    rw [LinearMap.baseChange_tmul, Submodule.subtype_apply, TensorProduct.tmul_sub, hzero, sub_zero]
    rfl
  have hfree := Module.free_quotient_range_of_ker_baseChange_residueField_le f hker
  rw [range_presMap F hF d] at hfree
  exact hfree

omit [IsLocalRing A] hF in

theorem free_piece_of_lt (hF : ∀ i, (F i).IsHomogeneous m) {e : ℕ} (he : e < m) :
    Module.Free A (piece (Ideal.span (Set.range F)) e) := by
  haveI := free_homogeneousSubmodule (n := n) A e
  have hbot : Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A e).subtype
      ((Ideal.span (Set.range F)).restrictScalars A) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    exact eq_zero_of_mem_of_lt F hF x hx he x.2
  change Module.Free A (↥(homogeneousSubmodule (Fin (n + 1)) A e) ⧸
    Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A e).subtype ((Ideal.span (Set.range F)).restrictScalars A))
  rw [hbot]
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ rfl).symm

end Local

end GotzmannLocalLifting
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_HilbertFunctor_free_piece_of_isLocalRing_of_forall_relation_mem_span.GotzmannLocalLifting"

open GotzmannLocalLifting in
theorem solution
    (n m g : ℕ) (A : Type) [CommRing A] [IsLocalRing A]
    (F : Fin g → MvPolynomial (Fin (n + 1)) A) (hF : ∀ i, (F i).IsHomogeneous m)
    (h₀ : Module.Projective A (piece (Ideal.span (Set.range F)) m))
    (h₁ : Module.Projective A (piece (Ideal.span (Set.range F)) (m + 1)))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A)),
      (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * MvPolynomial.map (IsLocalRing.residue A) (F i) = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A))
        {l : Fin g → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A) |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧
          ∑ i, l i * MvPolynomial.map (IsLocalRing.residue A) (F i) = 0}) :
    ∀ e, Module.Free A (piece (Ideal.span (Set.range F)) e) := by
  have h0 : Lifts F 0 := lifts_of_projective F hF 0 h₀
  have h1 : Lifts F 1 := lifts_of_projective F hF 1 h₁
  have hL : ∀ d, Lifts F d := lifts_of_forall_relation F h0 h1 hrel
  intro e
  by_cases he : e < m
  · exact free_piece_of_lt F hF he
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp he)
    exact free_piece_add F hF d (hL d)
end S_AlgebraicGeometry_HilbertFunctor_free_piece_of_isLocalRing_of_forall_relation_mem_span
end FermatProofs
end
section

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

theorem AlgebraicGeometry.HilbertFunctor.free_piece_of_isLocalRing_of_forall_relation_mem_span
    (n m g : ℕ) (A : Type) [CommRing A] [IsLocalRing A]
    (F : Fin g → MvPolynomial (Fin (n + 1)) A) (hF : ∀ i, (F i).IsHomogeneous m)
    (h₀ : Module.Projective A (piece (Ideal.span (Set.range F)) m))
    (h₁ : Module.Projective A (piece (Ideal.span (Set.range F)) (m + 1)))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A)),
      (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * MvPolynomial.map (IsLocalRing.residue A) (F i) = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A))
        {l : Fin g → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A) |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧
          ∑ i, l i * MvPolynomial.map (IsLocalRing.residue A) (F i) = 0}) :
    ∀ e, Module.Free A (piece (Ideal.span (Set.range F)) e) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_free_piece_of_isLocalRing_of_forall_relation_mem_span.solution
end
section
namespace FermatProofs.S_MvPolynomial_relation_mem_span_of_forall_finrank_piece_succ_le

set_option autoImplicit false

namespace LinearSyzygies

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] {σ τ ι : Type} [Fintype ι]

theorem decompose_eq (q : MvPolynomial σ K) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule σ K) q d : MvPolynomial σ K) = homogeneousComponent d q :=
  MvPolynomial.decomposition.decompose'_apply q d

theorem hc_mul_left_of_le {a b : MvPolynomial σ K} {i d : ℕ} (ha : a.IsHomogeneous i) (h : i ≤ d) :
    homogeneousComponent d (a * b) = a * homogeneousComponent (d - i) b := by
  have := DirectSum.coe_decompose_mul_of_left_mem_of_le (𝒜 := homogeneousSubmodule σ K) (b := b)
    (show a ∈ homogeneousSubmodule σ K i from ha) h
  rwa [decompose_eq, decompose_eq] at this

theorem hc_mul_left_of_not_le {a b : MvPolynomial σ K} {i d : ℕ} (ha : a.IsHomogeneous i) (h : ¬i ≤ d) :
    homogeneousComponent d (a * b) = 0 := by
  have := DirectSum.coe_decompose_mul_of_left_mem_of_not_le (𝒜 := homogeneousSubmodule σ K) (b := b)
    (show a ∈ homogeneousSubmodule σ K i from ha) h
  rwa [decompose_eq] at this

theorem hc_mul_right_of_le {a b : MvPolynomial σ K} {i d : ℕ} (hb : b.IsHomogeneous i) (h : i ≤ d) :
    homogeneousComponent d (a * b) = homogeneousComponent (d - i) a * b := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := homogeneousSubmodule σ K) (a := a)
    (show b ∈ homogeneousSubmodule σ K i from hb) h
  rwa [decompose_eq, decompose_eq] at this

theorem hc_of_isHomogeneous_self {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    homogeneousComponent d p = p := by
  rw [homogeneousComponent_of_mem (show p ∈ homogeneousSubmodule σ K d from hp), if_pos rfl]

theorem hc_of_isHomogeneous_ne {p : MvPolynomial σ K} {d e : ℕ} (hp : p.IsHomogeneous e) (h : d ≠ e) :
    homogeneousComponent d p = 0 := by
  rw [homogeneousComponent_of_mem (show p ∈ homogeneousSubmodule σ K e from hp), if_neg h]

theorem map_homogeneousComponent (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (hφh : ∀ (d : ℕ) (p : MvPolynomial σ K), p.IsHomogeneous d → (φ p).IsHomogeneous d)
    (d : ℕ) (p : MvPolynomial σ K) :
    homogeneousComponent d (φ p) = φ (homogeneousComponent d p) := by
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
  rw [Finset.sum_eq_single d]
  · exact hc_of_isHomogeneous_self (hφh d _ (homogeneousComponent_isHomogeneous d p))
  · intro e _ hed
    exact hc_of_isHomogeneous_ne (hφh e _ (homogeneousComponent_isHomogeneous e p)) (Ne.symm hed)
  · intro hd
    have : p.totalDegree < d := by
      simp only [Finset.mem_range, not_lt] at hd
      omega
    rw [homogeneousComponent_eq_zero _ _ this, map_zero, map_zero]

noncomputable def hcv (d : ℕ) (v : ι → MvPolynomial σ K) : ι → MvPolynomial σ K :=
  fun i => homogeneousComponent d (v i)

def genSet (F : ι → MvPolynomial σ K) : Set (ι → MvPolynomial σ K) :=
  {l | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0}

noncomputable def V (F : ι → MvPolynomial σ K) : Submodule (MvPolynomial σ K) (ι → MvPolynomial σ K) :=
  Submodule.span (MvPolynomial σ K) (genSet F)

theorem rel_of_mem_V {F : ι → MvPolynomial σ K} {v : ι → MvPolynomial σ K} (hv : v ∈ V F) :
    ∑ i, v i * F i = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | add x y _ _ hx hy =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]

theorem homogeneousComponentVec_mem {F : ι → MvPolynomial σ K} {v : ι → MvPolynomial σ K} (hv : v ∈ V F) (d : ℕ) :
    hcv d v ∈ V F := by
  induction hv using Submodule.span_induction generalizing d with
  | mem l hl =>
      obtain ⟨d', _, hl'⟩ := hl.1
      by_cases h : d = d'
      · subst h
        have : hcv d l = l := funext fun i => hc_of_isHomogeneous_self (hl' i)
        rw [this]; exact Submodule.subset_span hl
      · have : hcv d l = 0 := funext fun i => hc_of_isHomogeneous_ne (hl' i) h
        rw [this]; exact zero_mem _
  | zero =>
      have : hcv d (0 : ι → MvPolynomial σ K) = 0 := funext fun i => by simp [hcv]
      rw [this]; exact zero_mem _
  | add x y _ _ hx hy =>
      have : hcv d (x + y) = hcv d x + hcv d y := funext fun i => by simp [hcv]
      rw [this]; exact add_mem (hx d) (hy d)
  | smul p v _ ih =>
      have hp : p = ∑ e ∈ Finset.range (p.totalDegree + 1), homogeneousComponent e p :=
        (sum_homogeneousComponent p).symm
      have hsplit : hcv d (p • v) =
          ∑ e ∈ Finset.range (p.totalDegree + 1), hcv d (homogeneousComponent e p • v) := by
        funext i
        simp only [hcv, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        conv_lhs => rw [hp, Finset.sum_mul]
        rw [map_sum]
      rw [hsplit]
      refine Submodule.sum_mem _ fun e _ => ?_
      by_cases hed : e ≤ d
      · have h2 : hcv d (homogeneousComponent e p • v) = homogeneousComponent e p • hcv (d - e) v := by
          funext i
          simp only [hcv, Pi.smul_apply, smul_eq_mul]
          exact hc_mul_left_of_le (homogeneousComponent_isHomogeneous e p) hed
        rw [h2]; exact Submodule.smul_mem _ _ (ih (d - e))
      · have h2 : hcv d (homogeneousComponent e p • v) = 0 := by
          funext i
          simp only [hcv, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact hc_mul_left_of_not_le (homogeneousComponent_isHomogeneous e p) hed
        rw [h2]; exact zero_mem _

theorem sub_C_coeff_zero_mem (a : MvPolynomial τ K) :
    a - C (coeff 0 a) ∈ Ideal.span (Set.range (X : τ → MvPolynomial τ K)) := by
  classical
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro mono hmono
  have hne : mono ≠ 0 := by
    rintro rfl
    rw [mem_support_iff, coeff_sub, coeff_zero_C, sub_self] at hmono
    exact hmono rfl
  obtain ⟨i, hi⟩ : ∃ i, mono i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  exact ⟨i, Set.mem_univ i, hi⟩

section Core

variable (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (ψ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K)
  (hφψ : ∀ p, φ (ψ p) = p)
  (ℓ : MvPolynomial σ K) (hℓ : ℓ.IsHomogeneous 1) (hℓ0 : ℓ ≠ 0) (hφℓ : φ ℓ = 0)
  (hker : ∀ p, φ p = 0 → ∃ q, p = ℓ * q)
  (hφh : ∀ (d : ℕ) (p : MvPolynomial σ K), p.IsHomogeneous d → (φ p).IsHomogeneous d)
  (hψh : ∀ (d : ℕ) (p : MvPolynomial τ K), p.IsHomogeneous d → (ψ p).IsHomogeneous d)
  {m : ℕ} (F : ι → MvPolynomial σ K) (hF : ∀ i, (F i).IsHomogeneous m)
  (hcol : ∀ f : MvPolynomial σ K, f.IsHomogeneous m →
    ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))

include hφψ hℓ hφℓ hker hψh hF hcol in

theorem lift_linear_relation (r' : ι → MvPolynomial τ K) (hr'1 : ∀ i, (r' i).IsHomogeneous 1)
    (hr'rel : ∑ i, r' i * φ (F i) = 0) :
    ∃ r : ι → MvPolynomial σ K, r ∈ genSet F ∧ (∀ i, (r i).IsHomogeneous 1) ∧ ∀ i, φ (r i) = r' i := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial σ K, R = ∑ i, ψ (r' i) * F i := ⟨_, rfl⟩
  have hRJ : R ∈ Ideal.span (Set.range F) :=
    hR ▸ Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hRh : R.IsHomogeneous (1 + m) :=
    hR ▸ IsHomogeneous.sum _ _ _ fun i _ => (hψh 1 _ (hr'1 i)).mul (hF i)
  have hφR : φ R = 0 := by
    rw [hR, map_sum]
    simp only [map_mul, hφψ]
    exact hr'rel
  obtain ⟨q, hq⟩ := hker R hφR
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial σ K, G = homogeneousComponent m q := ⟨_, rfl⟩
  have hGh : G.IsHomogeneous m := hG ▸ homogeneousComponent_isHomogeneous m q
  have hRG : R = ℓ * G := by
    rw [← hc_of_isHomogeneous_self hRh, hq, hc_mul_left_of_le hℓ (Nat.le_add_right 1 m),
      Nat.add_sub_cancel_left, hG]
  have hGJ : G ∈ Ideal.span (Set.range F) := hcol G hGh (by rw [← hRG]; exact hRJ)
  obtain ⟨p, hp⟩ := Ideal.mem_span_range_iff_exists_fun.mp hGJ

  have hGsum : G = ∑ i, C (coeff 0 (p i)) * F i := by
    rw [← hc_of_isHomogeneous_self hGh, ← hp, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc_mul_right_of_le (hF i) le_rfl, Nat.sub_self, homogeneousComponent_zero]
  have hhom : ∀ i, (ψ (r' i) - C (coeff 0 (p i)) * ℓ).IsHomogeneous 1 := fun i =>
    (hψh 1 _ (hr'1 i)).sub (by simpa using (isHomogeneous_C σ (coeff 0 (p i))).mul hℓ)
  refine ⟨fun i => ψ (r' i) - C (coeff 0 (p i)) * ℓ, ⟨⟨1, le_rfl, hhom⟩, ?_⟩, hhom, fun i => ?_⟩
  · calc ∑ i, (ψ (r' i) - C (coeff 0 (p i)) * ℓ) * F i
          = ∑ i, ψ (r' i) * F i - ℓ * ∑ i, C (coeff 0 (p i)) * F i := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [← hR, ← hGsum, hRG, sub_self]
  · simp [map_sub, map_mul, hφψ, hφℓ]

include hφψ hℓ hφℓ hker hψh hF hcol in

theorem claimA (y : ι → MvPolynomial τ K) (hy : y ∈ V (fun i => φ (F i))) :
    ∃ v ∈ V F, ∃ w : ι → K, (∑ i, C (w i) * φ (F i) = 0) ∧ ∀ i, y i = φ (v i) + C (w i) := by
  classical
  have hlift := lift_linear_relation φ ψ hφψ ℓ hℓ hφℓ hker hψh F hF hcol
  induction hy using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨⟨d', hd', hyh⟩, hyrel⟩ := hy
      interval_cases d'
      ·
        have hyC : ∀ i, y i = C (coeff 0 (y i)) := fun i => by
          rw [← homogeneousComponent_zero, hc_of_isHomogeneous_self (hyh i)]
        refine ⟨0, zero_mem _, fun i => coeff 0 (y i), ?_, fun i => ?_⟩
        · rw [← hyrel]; exact Finset.sum_congr rfl fun i _ => by rw [← hyC i]
        · rw [Pi.zero_apply, map_zero, zero_add]; exact hyC i
      ·
        obtain ⟨r, hrgen, -, hφr⟩ := hlift y hyh hyrel
        refine ⟨r, Submodule.subset_span hrgen, 0, by simp, fun i => ?_⟩
        rw [Pi.zero_apply, map_zero, add_zero, hφr]
  | zero => exact ⟨0, zero_mem _, 0, by simp, fun i => by simp⟩
  | add y z _ _ hy hz =>
      obtain ⟨v₁, hv₁, w₁, hw₁, h₁⟩ := hy
      obtain ⟨v₂, hv₂, w₂, hw₂, h₂⟩ := hz
      refine ⟨v₁ + v₂, add_mem hv₁ hv₂, w₁ + w₂, ?_, fun i => ?_⟩
      · simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hw₁, hw₂, add_zero]
      · rw [Pi.add_apply, h₁ i, h₂ i, Pi.add_apply, Pi.add_apply, map_add, map_add]; ring
  | smul a y _ ih =>
      obtain ⟨v₀, hv₀, w₀, hw₀, h₀⟩ := ih

      have hq := sub_C_coeff_zero_mem (K := K) a
      have key : ∃ v₁ ∈ V F, ∀ i, (a - C (coeff 0 a)) * C (w₀ i) = φ (v₁ i) := by
        refine Submodule.span_induction
          (p := fun x _ => ∃ v₁ ∈ V F, ∀ i, x * C (w₀ i) = φ (v₁ i)) ?_ ?_ ?_ ?_ hq
        · intro x hx
          obtain ⟨k, rfl⟩ := hx
          have h1 : ∀ i, (X k * C (w₀ i) : MvPolynomial τ K).IsHomogeneous 1 := fun i => by
            simpa using (isHomogeneous_X K k).mul (isHomogeneous_C τ (w₀ i))
          have h2 : ∑ i, X k * C (w₀ i) * φ (F i) = 0 := by
            simp only [mul_assoc, ← Finset.mul_sum, hw₀, mul_zero]
          obtain ⟨r, hrgen, -, hφr⟩ := hlift (fun i => X k * C (w₀ i)) h1 h2
          exact ⟨r, Submodule.subset_span hrgen, fun i => (hφr i).symm⟩
        · exact ⟨0, zero_mem _, fun i => by simp⟩
        · intro x x' _ _ hx hx'
          obtain ⟨v₁, hv₁, h₁⟩ := hx
          obtain ⟨v₂, hv₂, h₂⟩ := hx'
          exact ⟨v₁ + v₂, add_mem hv₁ hv₂, fun i => by rw [add_mul, h₁ i, h₂ i, Pi.add_apply, map_add]⟩
        · intro b x _ hx
          obtain ⟨v₁, hv₁, h₁⟩ := hx
          refine ⟨ψ b • v₁, Submodule.smul_mem _ _ hv₁, fun i => ?_⟩
          rw [smul_eq_mul, mul_assoc, h₁ i, Pi.smul_apply, smul_eq_mul, map_mul, hφψ]
      obtain ⟨v₁, hv₁, hv₁eq⟩ := key
      refine ⟨ψ a • v₀ + v₁, add_mem (Submodule.smul_mem _ _ hv₀) hv₁, fun i => coeff 0 a * w₀ i, ?_, fun i => ?_⟩
      · simp only [map_mul, mul_assoc, ← Finset.mul_sum, hw₀, mul_zero]
      · rw [Pi.smul_apply, smul_eq_mul, h₀ i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hφψ,
          map_mul C, ← hv₁eq i]
        ring

include hφψ hℓ hℓ0 hφℓ hker hφh hψh hF hcol in

theorem core
    (hIH : ∀ (d : ℕ) (c' : ι → MvPolynomial τ K), (∀ i, (c' i).IsHomogeneous d) →
      ∑ i, c' i * φ (F i) = 0 → c' ∈ V (fun i => φ (F i)))
    (d : ℕ) (c : ι → MvPolynomial σ K) (hc : ∀ i, (c i).IsHomogeneous d) (hcF : ∑ i, c i * F i = 0) :
    c ∈ V F := by
  classical
  induction d using Nat.strong_induction_on generalizing c with
  | _ d ih =>
    rcases d with _ | d
    · exact Submodule.subset_span ⟨⟨0, zero_le_one, hc⟩, hcF⟩
    ·
      have hφc : ∀ i, (φ (c i)).IsHomogeneous (d + 1) := fun i => hφh _ _ (hc i)
      have hφrel : ∑ i, φ (c i) * φ (F i) = 0 := by
        have := congrArg φ hcF
        rwa [map_sum, map_zero, Finset.sum_congr rfl fun i _ => map_mul φ (c i) (F i)] at this
      obtain ⟨v, hv, w, -, heq⟩ :=
        claimA φ ψ hφψ ℓ hℓ hφℓ hker hψh F hF hcol _ (hIH (d + 1) (fun i => φ (c i)) hφc hφrel)
      have hv' : hcv (d + 1) v ∈ V F := homogeneousComponentVec_mem hv (d + 1)
      have hφcv : ∀ i, φ (c i - hcv (d + 1) v i) = 0 := fun i => by
        have e2 : homogeneousComponent (d + 1) (C (w i) : MvPolynomial τ K) = 0 :=
          hc_of_isHomogeneous_ne (isHomogeneous_C τ (w i)) (Nat.succ_ne_zero d)
        rw [map_sub, ← hc_of_isHomogeneous_self (hφc i), heq i, map_add, e2, add_zero,
          map_homogeneousComponent φ hφh, sub_eq_zero]
        rfl

      choose q hq using fun i => hker _ (hφcv i)
      have hce : ∀ i, c i - hcv (d + 1) v i = ℓ * homogeneousComponent d (q i) := fun i => by
        have h1 : (c i - hcv (d + 1) v i).IsHomogeneous (d + 1) :=
          (hc i).sub (homogeneousComponent_isHomogeneous _ _)
        rw [← hc_of_isHomogeneous_self h1, hq i, hc_mul_left_of_le hℓ (Nat.le_add_left 1 d), Nat.add_sub_cancel]
      have herel : ∑ i, homogeneousComponent d (q i) * F i = 0 := by
        have h1 : ∑ i, (c i - hcv (d + 1) v i) * F i = 0 := by
          simp only [sub_mul, Finset.sum_sub_distrib, hcF, rel_of_mem_V hv', sub_self]
        have h2 : ℓ * ∑ i, homogeneousComponent d (q i) * F i = 0 := by
          rw [Finset.mul_sum, ← h1]
          exact Finset.sum_congr rfl fun i _ => by rw [hce i, mul_assoc]
        exact (mul_eq_zero.mp h2).resolve_left hℓ0
      have heV := ih d (Nat.lt_succ_self d) (fun i => homogeneousComponent d (q i))
        (fun i => homogeneousComponent_isHomogeneous _ _) herel
      have hc_eq : c = hcv (d + 1) v + ℓ • fun i => homogeneousComponent d (q i) := funext fun i => by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hce i]; ring
      rw [hc_eq]
      exact add_mem hv' (Submodule.smul_mem _ _ heV)

end Core

section Pieces

open AlgebraicGeometry.HilbertFunctor

variable {L : Type} [Field L] {n : ℕ}

noncomputable def Ik (I : Ideal (MvPolynomial (Fin (n + 1)) L)) (d : ℕ) :
    Submodule L ↥(homogeneousSubmodule (Fin (n + 1)) L d) :=
  Submodule.comap (homogeneousSubmodule (Fin (n + 1)) L d).subtype (I.restrictScalars L)

theorem mem_Ik {I : Ideal (MvPolynomial (Fin (n + 1)) L)} {d : ℕ}
    (x : ↥(homogeneousSubmodule (Fin (n + 1)) L d)) :
    x ∈ Ik I d ↔ (x : MvPolynomial (Fin (n + 1)) L) ∈ I := Iff.rfl

theorem idealDegreePart_mono {I I' : Ideal (MvPolynomial (Fin (n + 1)) L)} (h : I ≤ I') (d : ℕ) : Ik I d ≤ Ik I' d :=
  fun x hx => (mem_Ik x).mpr (h ((mem_Ik x).mp hx))

scoped instance finite_homogeneousSubmodule (d : ℕ) :
    Module.Finite L ↥(homogeneousSubmodule (Fin (n + 1)) L d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {x : Fin (n + 1) →₀ ℕ | x.degree = d} :=
    ((Finsupp.finite_of_degree_le d).subset fun x (hx : x.degree = d) => le_of_eq hx).to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport L {x : Fin (n + 1) →₀ ℕ | x.degree = d})

scoped instance finite_piece (I : Ideal (MvPolynomial (Fin (n + 1)) L)) (d : ℕ) : Module.Finite L (piece I d) :=
  Module.Finite.quotient L _

theorem finrank_piece_add (I : Ideal (MvPolynomial (Fin (n + 1)) L)) (d : ℕ) :
    Module.finrank L (piece I d) + Module.finrank L ↥(Ik I d) =
      Module.finrank L ↥(homogeneousSubmodule (Fin (n + 1)) L d) := by
  unfold Ik; exact Submodule.finrank_quotient_add_finrank _

theorem finrank_piece_eq_zero_of_forall {I : Ideal (MvPolynomial (Fin (n + 1)) L)} {d : ℕ}
    (h : ∀ f : MvPolynomial (Fin (n + 1)) L, f.IsHomogeneous d → f ∈ I) : Module.finrank L (piece I d) = 0 := by
  have htop : Ik I d = ⊤ := eq_top_iff.mpr fun x _ => (mem_Ik x).mpr (h x x.2)
  have h1 := finrank_piece_add I d
  rw [htop, finrank_top] at h1
  omega

theorem span_homogeneous (s : Set (MvPolynomial (Fin (n + 1)) L))
    (hs : ∀ p ∈ s, ∃ i : ℕ, p.IsHomogeneous i) :
    ∀ p ∈ Ideal.span s, ∀ d : ℕ, homogeneousComponent d p ∈ Ideal.span s := by
  intro p hp d
  have H := Ideal.homogeneous_span (homogeneousSubmodule (Fin (n + 1)) L) s (fun x hx => hs x hx)
  have := H d hp
  rwa [decompose_eq] at this

theorem homogeneous_of_gen {m : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) L))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) L), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s) :
    ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J := by
  obtain ⟨s, hs, rfl⟩ := hJ
  exact span_homogeneous s fun p hp => ⟨m, hs p hp⟩

theorem homogeneous_sup {m : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) L))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) L), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (ℓ : MvPolynomial (Fin (n + 1)) L) (hℓ : ℓ.IsHomogeneous 1) :
    ∀ p ∈ J ⊔ Ideal.span {ℓ}, ∀ i : ℕ, homogeneousComponent i p ∈ J ⊔ Ideal.span {ℓ} := by
  obtain ⟨s, hs, rfl⟩ := hJ
  have : Ideal.span s ⊔ Ideal.span {ℓ} = Ideal.span (s ∪ {ℓ}) := (Submodule.span_union s {ℓ}).symm
  rw [this]
  refine span_homogeneous (s ∪ {ℓ}) ?_
  rintro p (hp | hp)
  · exact ⟨m, hs p hp⟩
  · exact ⟨1, by rw [Set.mem_singleton_iff.mp hp]; exact hℓ⟩

theorem finrank_piece_succ_eq_add (I : Ideal (MvPolynomial (Fin (n + 1)) L))
    (hI : ∀ p ∈ I, ∀ i : ℕ, homogeneousComponent i p ∈ I)
    (ℓ : MvPolynomial (Fin (n + 1)) L) (hℓ : ℓ.IsHomogeneous 1) (k : ℕ)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) L, f.IsHomogeneous k → ℓ * f ∈ I → f ∈ I) :
    Module.finrank L (piece I (k + 1)) =
      Module.finrank L (piece I k) + Module.finrank L (piece (I ⊔ Ideal.span {ℓ}) (k + 1)) := by
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have h0 : Module.finrank L (piece I k) = 0 :=
      finrank_piece_eq_zero_of_forall fun f hf => hcol f hf (by rw [zero_mul]; exact I.zero_mem)
    have hbot : Ideal.span ({0} : Set (MvPolynomial (Fin (n + 1)) L)) = ⊥ := Ideal.span_singleton_eq_bot.mpr rfl
    rw [h0, zero_add, hbot, sup_bot_eq]
  let μ : ↥(homogeneousSubmodule (Fin (n + 1)) L k) →ₗ[L] ↥(homogeneousSubmodule (Fin (n + 1)) L (k + 1)) :=
    LinearMap.codRestrict (homogeneousSubmodule (Fin (n + 1)) L (k + 1))
      ((LinearMap.mulLeft L ℓ) ∘ₗ (homogeneousSubmodule (Fin (n + 1)) L k).subtype)
      (fun f => by
        show (ℓ * (f : MvPolynomial (Fin (n + 1)) L)).IsHomogeneous (k + 1)
        have := hℓ.mul f.2; rwa [Nat.add_comm 1 k] at this)
  have hμ : ∀ f : ↥(homogeneousSubmodule (Fin (n + 1)) L k),
      (μ f : MvPolynomial (Fin (n + 1)) L) = ℓ * f := fun f => rfl
  have hμinj : Function.Injective μ := by
    intro f g hfg
    have := congrArg Subtype.val hfg
    rw [hμ, hμ] at this
    exact Subtype.ext (mul_left_cancel₀ hℓ0 this)
  have hA1 : Ik (I ⊔ Ideal.span {ℓ}) (k + 1) = Ik I (k + 1) ⊔ LinearMap.range μ := by
    apply le_antisymm
    · intro x hx
      rw [mem_Ik] at hx
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have hx1 : (x : MvPolynomial (Fin (n + 1)) L) = homogeneousComponent (k + 1) x :=
        (hc_of_isHomogeneous_self x.2).symm
      have hgl : homogeneousComponent (k + 1) (g * ℓ) = homogeneousComponent k g * ℓ := by
        rw [hc_mul_right_of_le hℓ (Nat.le_add_left 1 k), Nat.add_sub_cancel]
      have hyk : homogeneousComponent (k + 1) y ∈ homogeneousSubmodule (Fin (n + 1)) L (k + 1) :=
        homogeneousComponent_isHomogeneous _ _
      have hgk : homogeneousComponent k g ∈ homogeneousSubmodule (Fin (n + 1)) L k :=
        homogeneousComponent_isHomogeneous _ _
      have hxeq : (x : MvPolynomial (Fin (n + 1)) L) =
          homogeneousComponent (k + 1) y + ℓ * homogeneousComponent k g := by
        calc (x : MvPolynomial (Fin (n + 1)) L) = homogeneousComponent (k + 1) (y + g * ℓ) := by
              rw [hyz]; exact hx1
          _ = homogeneousComponent (k + 1) y + ℓ * homogeneousComponent k g := by
              rw [map_add, hgl, mul_comm ℓ]
      have hxeq' : x = ⟨homogeneousComponent (k + 1) y, hyk⟩ + μ ⟨homogeneousComponent k g, hgk⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_add, hμ]
        exact hxeq
      rw [hxeq']
      exact Submodule.add_mem_sup ((mem_Ik _).mpr (hI y hy (k + 1))) (LinearMap.mem_range_self μ _)
    · apply sup_le (idealDegreePart_mono (I := I) (I' := I ⊔ Ideal.span {ℓ}) le_sup_left (k + 1))
      rintro _ ⟨f, rfl⟩
      rw [mem_Ik, hμ]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ℓ))
  have hA2 : Ik I (k + 1) ⊓ LinearMap.range μ = (Ik I k).map μ := by
    apply le_antisymm
    · rintro y ⟨hyI, ⟨f, rfl⟩⟩
      have hyI' : ℓ * (f : MvPolynomial (Fin (n + 1)) L) ∈ I := by rw [← hμ]; exact (mem_Ik _).mp hyI
      have hf : f ∈ Ik I k := (mem_Ik f).mpr (hcol f f.2 hyI')
      exact Submodule.mem_map_of_mem hf
    · rintro _ ⟨f, hf, rfl⟩
      refine ⟨(mem_Ik _).mpr ?_, LinearMap.mem_range_self μ f⟩
      rw [hμ]; exact I.mul_mem_left ℓ ((mem_Ik f).mp hf)
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (Ik I (k + 1)) (LinearMap.range μ)
  rw [← hA1, hA2, LinearMap.finrank_range_of_inj hμinj,
    (Submodule.equivMapOfInjective μ hμinj (Ik I k)).symm.finrank_eq] at e1
  have e2 := finrank_piece_add I k
  have e3 := finrank_piece_add I (k + 1)
  have e4 := finrank_piece_add (I ⊔ Ideal.span {ℓ}) (k + 1)
  omega

theorem finrank_homogeneousSubmodule (d : ℕ) :
    Module.finrank L ↥(homogeneousSubmodule (Fin (n + 1)) L d) = Nat.card {x : Fin (n + 1) →₀ ℕ // x.degree = d} := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  exact Module.finrank_eq_nat_card_basis
    (MvPolynomial.basisRestrictSupport L {x : Fin (n + 1) →₀ ℕ | x.degree = d})

theorem finrank_homogeneousSubmodule_le (d : ℕ) :
    Module.finrank L ↥(homogeneousSubmodule (Fin (n + 1)) L d) ≤ (n + d).choose n := by
  classical
  rw [finrank_homogeneousSubmodule]
  let e : {s : Fin (n + 1) →₀ ℕ // s.degree = d} → Sym (Fin (n + 1)) d := fun s =>
    ⟨Finsupp.toMultiset s.1, by
      have h2 := s.2
      rw [Finsupp.degree_apply] at h2
      rw [Finsupp.card_toMultiset]
      simpa [Finsupp.sum] using h2⟩
  have he : Function.Injective e := by
    intro s t h
    have h1 : Finsupp.toMultiset s.1 = Finsupp.toMultiset t.1 :=
      congrArg (fun x : Sym (Fin (n + 1)) d => (x : Multiset (Fin (n + 1)))) h
    have h2 := congrArg Multiset.toFinsupp h1
    rw [Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp] at h2
    exact Subtype.ext h2
  haveI : Finite {s : Fin (n + 1) →₀ ℕ // s.degree = d} := Finite.of_injective e he
  have := Nat.card_le_card_of_injective e he
  rw [Nat.card_eq_fintype_card (α := Sym (Fin (n + 1)) d), Sym.card_sym_eq_choose, Fintype.card_fin,
    show n + 1 + d - 1 = n + d by omega] at this
  rw [Nat.choose_symm_add]; exact this

theorem finrank_piece_le (I : Ideal (MvPolynomial (Fin (n + 1)) L)) (d : ℕ) :
    Module.finrank L (piece I d) ≤ (n + d).choose n := by
  have := finrank_piece_add I d
  have := finrank_homogeneousSubmodule_le (n := n) (L := L) d
  omega

end Pieces

section Hyperplane

variable {n : ℕ} (a : Fin (n + 1) → K)

noncomputable def ell : MvPolynomial (Fin (n + 1)) K := ∑ i, C (a i) * X i

theorem ell_def : ell a = ∑ i, C (a i) * X i := rfl

noncomputable def gsub : Fin (n + 1) → MvPolynomial (Fin n) K :=
  Fin.lastCases (C (-(a (Fin.last n))⁻¹) * ∑ j : Fin n, C (a j.castSucc) * X j) (fun j => X j)

theorem hyperplaneSubst_castSucc (j : Fin n) : gsub a j.castSucc = X j := by
  simp [gsub]

theorem hyperplaneSubst_last : gsub a (Fin.last n) = C (-(a (Fin.last n))⁻¹) * ∑ j : Fin n, C (a j.castSucc) * X j := by
  simp [gsub]

noncomputable def phi : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K := aeval (gsub a)

noncomputable def psi : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K := rename Fin.castSucc

theorem phi_X (i : Fin (n + 1)) : phi a (X i) = gsub a i := aeval_X _ _

theorem phi_psi (p : MvPolynomial (Fin n) K) : phi a (psi p) = p := by
  unfold phi psi
  rw [aeval_rename]
  have : gsub a ∘ Fin.castSucc = X := funext (hyperplaneSubst_castSucc a)
  rw [this, aeval_X_left_apply]

theorem phi_surjective : Function.Surjective (phi a) := fun p => ⟨psi p, phi_psi a p⟩

theorem hyperplaneSubst_isHomogeneous (i : Fin (n + 1)) : (gsub a i).IsHomogeneous 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [hyperplaneSubst_last]
    simpa using (isHomogeneous_C (Fin n) (-(a (Fin.last n))⁻¹)).mul
      (IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X (a j.castSucc) j)
  · rw [hyperplaneSubst_castSucc]; exact isHomogeneous_X K j

theorem phi_isHomogeneous (d : ℕ) (p : MvPolynomial (Fin (n + 1)) K) (hp : p.IsHomogeneous d) :
    (phi a p).IsHomogeneous d := by
  have h__af := hp.aeval (gsub a) (hyperplaneSubst_isHomogeneous a)
  simp at h__af
  exact h__af

theorem psi_isHomogeneous (d : ℕ) (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous d) :
    (psi (K := K) p).IsHomogeneous d := hp.rename_isHomogeneous

theorem ell_isHomogeneous : (ell a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (a i) i

theorem eval_ell (x : Fin (n + 1) → K) : eval x (ell a) = ∑ i, a i * x i := by
  simp [ell, map_sum]

variable (ha : a (Fin.last n) ≠ 0)
include ha

theorem ell_ne_zero : ell a ≠ 0 := by
  intro h
  have := congrArg (eval (Pi.single (Fin.last n) (1 : K))) h
  rw [eval_ell, map_zero, Finset.sum_eq_single (Fin.last n) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero])
    (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, mul_one] at this
  exact ha this

theorem phi_ell : phi a (ell a) = 0 := by
  have hC : C (a (Fin.last n)) * C (-(a (Fin.last n))⁻¹) = (-1 : MvPolynomial (Fin n) K) := by
    rw [← C_mul, mul_neg, mul_inv_cancel₀ ha, C_neg, C_1]
  rw [ell_def, map_sum]
  simp only [map_mul, algHom_C, MvPolynomial.algebraMap_eq, phi_X]
  rw [Fin.sum_univ_castSucc]
  simp only [hyperplaneSubst_castSucc, hyperplaneSubst_last]
  rw [← mul_assoc, hC]
  ring

theorem ker_phi (p : MvPolynomial (Fin (n + 1)) K) (hp : phi a p = 0) : ∃ q, p = ell a * q := by
  suffices h : ∀ p : MvPolynomial (Fin (n + 1)) K, ∃ q, p - psi (phi a p) = ell a * q by
    obtain ⟨q, hq⟩ := h p
    exact ⟨q, by rwa [hp, map_zero, sub_zero] at hq⟩
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [psi, phi]⟩
  | add p q hp hq =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨s, hs⟩ := hq
      exact ⟨r + s, by rw [map_add, map_add, mul_add, ← hr, ← hs]; ring⟩
  | mul_X p i hp =>
      obtain ⟨r, hr⟩ := hp
      have hX : ∃ κ : K, X i - psi (phi a (X i)) = ell a * C κ := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · refine ⟨(a (Fin.last n))⁻¹, ?_⟩
          have hC : C (a (Fin.last n)) * C ((a (Fin.last n))⁻¹) = (1 : MvPolynomial (Fin (n + 1)) K) := by
            rw [← C_mul, mul_inv_cancel₀ ha, C_1]
          have h1 : psi (phi a (X (Fin.last n))) =
              C (-(a (Fin.last n))⁻¹) * ∑ j : Fin n, C (a j.castSucc) * X j.castSucc := by
            rw [phi_X, hyperplaneSubst_last]
            simp only [psi, map_mul, rename_C, map_sum, rename_X]
          rw [h1, ell_def, Fin.sum_univ_castSucc, C_neg]
          linear_combination (-(X (Fin.last n) : MvPolynomial (Fin (n + 1)) K)) * hC
        · exact ⟨0, by rw [phi_X, hyperplaneSubst_castSucc]; simp [psi]⟩
      obtain ⟨κ, hκ⟩ := hX
      refine ⟨r * X i + psi (phi a p) * C κ, ?_⟩
      rw [map_mul, map_mul]
      linear_combination (X i) * hr + (psi (phi a p)) * hκ

end Hyperplane

section Transport

open AlgebraicGeometry.HilbertFunctor

variable {n : ℕ} (a : Fin (n + 2) → K) (ha : a (Fin.last (n + 1)) ≠ 0)
include ha

theorem finrank_piece_transport (I : Ideal (MvPolynomial (Fin (n + 2)) K))
    (hI : ∀ p ∈ I, ∀ i : ℕ, homogeneousComponent i p ∈ I) (k : ℕ) :
    Module.finrank K (piece (I ⊔ Ideal.span {ell a}) k) =
      Module.finrank K (piece (Ideal.map (phi a) I) k) := by
  let φk : ↥(homogeneousSubmodule (Fin (n + 2)) K k) →ₗ[K] ↥(homogeneousSubmodule (Fin (n + 1)) K k) :=
    LinearMap.codRestrict (homogeneousSubmodule (Fin (n + 1)) K k)
      ((phi a).toLinearMap ∘ₗ (homogeneousSubmodule (Fin (n + 2)) K k).subtype)
      (fun x => phi_isHomogeneous a k x x.2)
  have hφk : ∀ x : ↥(homogeneousSubmodule (Fin (n + 2)) K k), (φk x : MvPolynomial (Fin (n + 1)) K) = phi a x :=
    fun x => rfl
  let N := Submodule.comap (homogeneousSubmodule (Fin (n + 1)) K k).subtype
    ((Ideal.map (phi a) I).restrictScalars K)
  let Θ : ↥(homogeneousSubmodule (Fin (n + 2)) K k) →ₗ[K] piece (Ideal.map (phi a) I) k := N.mkQ ∘ₗ φk
  have hΘ : ∀ x, Θ x = N.mkQ (φk x) := fun x => rfl
  have hΘsurj : Function.Surjective Θ := by
    intro y
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    refine ⟨⟨psi (K := K) y, psi_isHomogeneous k _ y.2⟩, ?_⟩
    rw [hΘ]
    congr 1
    exact Subtype.ext (phi_psi a y)
  have hker : LinearMap.ker Θ =
      Submodule.comap (homogeneousSubmodule (Fin (n + 2)) K k).subtype ((I ⊔ Ideal.span {ell a}).restrictScalars K) := by
    ext x
    rw [LinearMap.mem_ker, hΘ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (φk x : MvPolynomial (Fin (n + 1)) K) ∈ Ideal.map (phi a) I ↔
      (x : MvPolynomial (Fin (n + 2)) K) ∈ I ⊔ Ideal.span {ell a}
    rw [hφk]
    constructor
    · intro hx
      obtain ⟨j, hj, hjx⟩ := (Ideal.mem_map_iff_of_surjective (phi a) (phi_surjective a)).mp hx
      have h1 : phi a ((x : MvPolynomial (Fin (n + 2)) K) - homogeneousComponent k j) = 0 := by
        rw [map_sub, ← map_homogeneousComponent (phi a) (phi_isHomogeneous a), hjx,
          hc_of_isHomogeneous_self (phi_isHomogeneous a k _ x.2), sub_self]
      obtain ⟨q, hq⟩ := ker_phi a ha _ h1
      have : (x : MvPolynomial (Fin (n + 2)) K) = homogeneousComponent k j + ell a * q := by
        rw [← hq]; ring
      rw [this]
      exact Submodule.add_mem_sup (hI j hj k) (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · intro hx
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [← hyz, map_add, map_mul, phi_ell a ha, mul_zero, add_zero]
      exact Ideal.mem_map_of_mem _ hy
  have e1 := LinearMap.quotKerEquivOfSurjective Θ hΘsurj
  rw [← e1.finrank_eq]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).finrank_eq

end Transport

section InfiniteField

open AlgebraicGeometry.HilbertFunctor

theorem rel_mem_V_fin_zero {g : ℕ} (F : Fin g → MvPolynomial (Fin 0) K) (d : ℕ) (c : Fin g → MvPolynomial (Fin 0) K)
    (hc : ∀ i, (c i).IsHomogeneous d) (hcF : ∑ i, c i * F i = 0) : c ∈ V F := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Submodule.subset_span ⟨⟨0, zero_le_one, hc⟩, hcF⟩
  · have : c = 0 := funext fun i => by
      ext u
      have hu : u = 0 := Finsupp.ext fun j => j.elim0
      rw [Pi.zero_apply, CompatibilityTheory.MvPolynomial.coeff_zero]
      exact (hc i).coeff_eq_zero (by rw [hu, map_zero]; omega)
    rw [this]; exact zero_mem _

theorem exists_eval_ne_zero [Infinite K] {n : ℕ} {G₁ G₂ : MvPolynomial (Fin (n + 1)) K} (h₁ : G₁ ≠ 0) (h₂ : G₂ ≠ 0) :
    ∃ a : Fin (n + 1) → K, MvPolynomial.eval a G₁ ≠ 0 ∧ MvPolynomial.eval a G₂ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply mul_ne_zero h₁ h₂
  apply MvPolynomial.funext
  intro a
  rw [map_mul, map_zero]
  by_cases h1 : MvPolynomial.eval a G₁ = 0
  · rw [h1, zero_mul]
  · rw [hcon a h1, mul_zero]

theorem span_range_generated {n m g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K) (hF : ∀ i, (F i).IsHomogeneous m) :
    ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ Ideal.span (Set.range F) = Ideal.span s :=
  ⟨Set.range F, by rintro _ ⟨i, rfl⟩; exact hF i, rfl⟩

theorem infinite_main [Infinite K] : ∀ (n : ℕ) (m : ℕ), 1 ≤ m → ∀ (g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) K),
    (∀ i, (F i).IsHomogeneous m) →
    Module.finrank K (piece (Ideal.span (Set.range F)) (m + 1)) =
      Nat.macaulayPow m (Module.finrank K (piece (Ideal.span (Set.range F)) m)) →
    ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i = 0 → c ∈ V F
  | 0 => by
      intro m hm g F hF hmax d c hc hcF
      obtain ⟨G₂, hG₂, H₂⟩ :=
        MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow 0 m K
          (Ideal.span (Set.range F)) (span_range_generated F hF) hmax
      obtain ⟨a, ha₂, haX⟩ := exists_eval_ne_zero hG₂ (X_ne_zero (Fin.last 0) : (X (Fin.last 0) : MvPolynomial (Fin 1) K) ≠ 0)
      have ha : a (Fin.last 0) ≠ 0 := by rwa [eval_X] at haX
      have hcol : ∀ f : MvPolynomial (Fin 1) K, f.IsHomogeneous m →
          ell a * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F) :=
        fun f hf h => H₂ a ha₂ m le_rfl f hf h
      exact core (phi a) psi (phi_psi a) (ell a) (ell_isHomogeneous a) (ell_ne_zero a ha) (phi_ell a ha)
        (ker_phi a ha) (phi_isHomogeneous a) (fun d p hp => psi_isHomogeneous d p hp) F hF hcol
        (fun d c' hc' hrel => rel_mem_V_fin_zero _ d c' hc' hrel) d c hc hcF
  | n + 1 => by
      intro m hm g F hF hmax d c hc hcF
      have hJgen := span_range_generated F hF
      have hJh := homogeneous_of_gen (Ideal.span (Set.range F)) hJgen
      obtain ⟨G₁, hG₁, H₁⟩ :=
        MvPolynomial.exists_forall_eval_ne_zero_macaulayPow_finrank_piece_sup_add_le (n + 1) m hm K
          (Ideal.span (Set.range F)) hJh
      obtain ⟨G₂, hG₂, H₂⟩ :=
        MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow (n + 1) m K
          (Ideal.span (Set.range F)) hJgen hmax
      obtain ⟨a, ha₁₂, haX⟩ := exists_eval_ne_zero (mul_ne_zero hG₁ hG₂)
        (X_ne_zero (Fin.last (n + 1)) : (X (Fin.last (n + 1)) : MvPolynomial (Fin (n + 2)) K) ≠ 0)
      rw [map_mul] at ha₁₂
      obtain ⟨ha₁, ha₂⟩ := mul_ne_zero_iff.mp ha₁₂
      have ha : a (Fin.last (n + 1)) ≠ 0 := by rwa [eval_X] at haX
      have hcol : ∀ f : MvPolynomial (Fin (n + 2)) K, f.IsHomogeneous m →
          ell a * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F) :=
        fun f hf h => H₂ a ha₂ m le_rfl f hf h

      have hA := finrank_piece_succ_eq_add (Ideal.span (Set.range F)) hJh (ell a) (ell_isHomogeneous a) m hcol
      have hrt := H₁ a ha₁
      have hmac := MvPolynomial.finrank_piece_succ_le_macaulayPow (n + 1) m hm K
        (Ideal.span (Set.range F) ⊔ Ideal.span {ell a}) (homogeneous_sup _ hJgen _ (ell_isHomogeneous a))
      rw [← ell_def] at hrt
      set s0 := Module.finrank K (piece (Ideal.span (Set.range F)) m)
      set s1 := Module.finrank K (piece (Ideal.span (Set.range F)) (m + 1))
      set t0 := Module.finrank K (piece (Ideal.span (Set.range F) ⊔ Ideal.span {ell a}) m)
      set t1 := Module.finrank K (piece (Ideal.span (Set.range F) ⊔ Ideal.span {ell a}) (m + 1))
      have ht1 : t1 = Nat.macaulayPow m t0 := by omega

      have hJbar : Ideal.map (phi a) (Ideal.span (Set.range F)) = Ideal.span (Set.range fun i => phi a (F i)) := by
        rw [Ideal.map_span, ← Set.range_comp]; rfl
      have hF' : ∀ i, (phi a (F i)).IsHomogeneous m := fun i => phi_isHomogeneous a m _ (hF i)
      have hmax' : Module.finrank K (piece (Ideal.span (Set.range fun i => phi a (F i))) (m + 1)) =
          Nat.macaulayPow m (Module.finrank K (piece (Ideal.span (Set.range fun i => phi a (F i))) m)) := by
        rw [← hJbar, ← finrank_piece_transport a ha _ hJh, ← finrank_piece_transport a ha _ hJh]
        exact ht1
      have hIH := infinite_main n m hm g (fun i => phi a (F i)) hF' hmax'
      exact core (phi a) psi (phi_psi a) (ell a) (ell_isHomogeneous a) (ell_ne_zero a ha) (phi_ell a ha)
        (ker_phi a ha) (phi_isHomogeneous a) (fun d p hp => psi_isHomogeneous d p hp) F hF hcol hIH d c hc hcF

end InfiniteField

section DegreeZero

theorem of_degree_zero {n g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K) (hF : ∀ i, (F i).IsHomogeneous 0)
    (a : Fin (n + 1) → K) (ha : a (Fin.last n) ≠ 0) :
    ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous 0 →
      ell a * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F) := by
  intro f _ h
  by_cases h0 : ∃ i₀, F i₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := h0
    have hFC : F i₀ = C (coeff 0 (F i₀)) := by
      rw [← homogeneousComponent_zero, hc_of_isHomogeneous_self (hF i₀)]
    have hx : coeff 0 (F i₀) ≠ 0 := fun hx => hi₀ (by rw [hFC, hx, C_0])
    have htop : Ideal.span (Set.range F) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i₀, rfl⟩)
        (by rw [hFC]; exact (isUnit_iff_ne_zero.mpr hx).map C)
    rw [htop]; exact Submodule.mem_top
  · push Not at h0
    have hbot : Ideal.span (Set.range F) = ⊥ := by
      rw [Ideal.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact h0 i
    rw [hbot, Ideal.mem_bot] at h ⊢
    exact (mul_eq_zero.mp h).resolve_left (ell_ne_zero a ha)

theorem zero_degree_main : ∀ (n g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (F i).IsHomogeneous 0) →
    ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i = 0 → c ∈ V F
  | 0 => by
      intro g F hF d c hc hcF
      let a : Fin 1 → K := fun _ => 1
      have ha : a (Fin.last 0) ≠ 0 := one_ne_zero
      exact core (phi a) psi (phi_psi a) (ell a) (ell_isHomogeneous a) (ell_ne_zero a ha) (phi_ell a ha)
        (ker_phi a ha) (phi_isHomogeneous a) (fun d p hp => psi_isHomogeneous d p hp) F hF
        (of_degree_zero F hF a ha)
        (fun d c' hc' hrel => rel_mem_V_fin_zero _ d c' hc' hrel) d c hc hcF
  | n + 1 => by
      intro g F hF d c hc hcF
      let a : Fin (n + 2) → K := fun _ => 1
      have ha : a (Fin.last (n + 1)) ≠ 0 := one_ne_zero
      have hF' : ∀ i, (phi a (F i)).IsHomogeneous 0 := fun i => phi_isHomogeneous a 0 _ (hF i)
      exact core (phi a) psi (phi_psi a) (ell a) (ell_isHomogeneous a) (ell_ne_zero a ha) (phi_ell a ha)
        (ker_phi a ha) (phi_isHomogeneous a) (fun d p hp => psi_isHomogeneous d p hp) F hF
        (of_degree_zero F hF a ha)
        (zero_degree_main n g (fun i => phi a (F i)) hF') d c hc hcF

end DegreeZero

section Descent

variable {σ : Type} (L : Type) [Field L] [Algebra K L]

noncomputable def Λ (f : L →ₗ[K] K) (q : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ u ∈ q.support, monomial u (f (coeff u q))

theorem coeff_Λ (f : L →ₗ[K] K) (q : MvPolynomial σ L) (u : σ →₀ ℕ) : coeff u (Λ L f q) = f (coeff u q) := by
  classical
  unfold Λ
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp h, map_zero]

theorem Λ_zero (f : L →ₗ[K] K) : Λ L f (0 : MvPolynomial σ L) = 0 := by
  ext u; rw [coeff_Λ, CompatibilityTheory.MvPolynomial.coeff_zero, CompatibilityTheory.MvPolynomial.coeff_zero, map_zero]

theorem Λ_add (f : L →ₗ[K] K) (q q' : MvPolynomial σ L) : Λ L f (q + q') = Λ L f q + Λ L f q' := by
  ext u; simp only [coeff_Λ, CompatibilityTheory.MvPolynomial.coeff_add, map_add]

theorem Λ_sum (f : L →ₗ[K] K) {α : Type} (s : Finset α) (q : α → MvPolynomial σ L) :
    Λ L f (∑ i ∈ s, q i) = ∑ i ∈ s, Λ L f (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Λ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Λ_add, ih]

theorem Λ_map_mul (f : L →ₗ[K] K) (p : MvPolynomial σ K) (q : MvPolynomial σ L) :
    Λ L f (map (algebraMap K L) p * q) = p * Λ L f q := by
  classical
  ext u
  rw [coeff_Λ, CompatibilityTheory.MvPolynomial.coeff_mul, CompatibilityTheory.MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [CompatibilityTheory.MvPolynomial.coeff_map, coeff_Λ, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem Λ_C_mul (f : L →ₗ[K] K) (x : L) (q : MvPolynomial σ L) :
    Λ L f (C x * q) = Λ L (f ∘ₗ LinearMap.mulLeft K x) q := by
  ext u; rw [coeff_Λ, coeff_Λ, CompatibilityTheory.MvPolynomial.coeff_C_mul]; rfl

theorem Λ_map (f : L →ₗ[K] K) (hf : f 1 = 1) (p : MvPolynomial σ K) : Λ L f (map (algebraMap K L) p) = p := by
  have h := Λ_map_mul L f p 1
  rw [mul_one] at h
  have h1 : Λ L f (1 : MvPolynomial σ L) = 1 := by
    classical
    ext u
    rw [coeff_Λ, CompatibilityTheory.MvPolynomial.coeff_one, CompatibilityTheory.MvPolynomial.coeff_one]
    split_ifs
    · exact hf
    · exact map_zero f
  rw [h, h1, mul_one]

theorem Λ_isHomogeneous (f : L →ₗ[K] K) {q : MvPolynomial σ L} {d : ℕ} (hq : q.IsHomogeneous d) :
    (Λ L f q).IsHomogeneous d := by
  intro u hu
  ((first | rewrite [coeff_Λ] at hu | (unfold MvPolynomial.coeff at hu; rewrite [coeff_Λ] at hu) | (have hh_ := coeff_Λ; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at hu); rewrite [hh_] at hu; clear hh_) | (have hh_ := @coeff_Λ; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at hu); rewrite [hh_] at hu; clear hh_) | erw [coeff_Λ] at hu | simp only [coeff_Λ] at hu | skip); (try with_reducible rfl))
  exact hq fun h => hu (by rw [h, map_zero])

theorem exists_functional_one : ∃ f : L →ₗ[K] K, f 1 = 1 := by
  let b := Module.Basis.ofVectorSpace K L
  have h1 : b.repr 1 ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff]; exact one_ne_zero
  obtain ⟨β, hβ⟩ : ∃ β, b.repr 1 β ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (Finsupp.ext h)
  refine ⟨(b.repr 1 β)⁻¹ • b.coord β, ?_⟩
  rw [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hβ]

theorem descend {n g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hV : ∀ (d : ℕ) (c' : Fin g → MvPolynomial (Fin (n + 1)) L), (∀ i, (c' i).IsHomogeneous d) →
      ∑ i, c' i * map (algebraMap K L) (F i) = 0 → c' ∈ V (fun i => map (algebraMap K L) (F i)))
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) : c ∈ V F := by
  classical
  obtain ⟨f, hf⟩ := exists_functional_one (K := K) L
  have key : ∀ y ∈ V (fun i => map (algebraMap K L) (F i)), ∀ f : L →ₗ[K] K,
      (fun i => Λ L f (y i)) ∈ V F := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        intro f
        obtain ⟨⟨d', hd', hyh⟩, hyrel⟩ := hy
        refine Submodule.subset_span ⟨⟨d', hd', fun i => Λ_isHomogeneous L f (hyh i)⟩, ?_⟩
        have h1 : ∑ i, Λ L f (y i) * F i = Λ L f (∑ i, map (algebraMap K L) (F i) * y i) := by
          rw [Λ_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Λ_map_mul, mul_comm]
        have h2 : ∑ i, map (algebraMap K L) (F i) * y i = 0 := by
          rw [← hyrel]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [h1, h2, Λ_zero]
    | zero =>
        intro f
        have : (fun i => Λ L f ((0 : Fin g → MvPolynomial (Fin (n + 1)) L) i)) = 0 :=
          funext fun i => by simp [Λ_zero]
        rw [this]; exact zero_mem _
    | add y z _ _ hy hz =>
        intro f
        have : (fun i => Λ L f ((y + z) i)) = (fun i => Λ L f (y i)) + fun i => Λ L f (z i) :=
          funext fun i => by simp [Λ_add]
        rw [this]; exact add_mem (hy f) (hz f)
    | smul b y _ ih =>
        intro f
        have hb : ∀ i, Λ L f ((b • y) i) =
            ∑ u ∈ b.support, monomial u (1 : K) * Λ L (f ∘ₗ LinearMap.mulLeft K (coeff u b)) (y i) := by
          intro i
          rw [Pi.smul_apply, smul_eq_mul]
          conv_lhs => rw [b.as_sum, Finset.sum_mul]
          rw [Λ_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have : (monomial u (coeff u b) : MvPolynomial (Fin (n + 1)) L) =
              map (algebraMap K L) (monomial u 1) * C (coeff u b) := by
            rw [map_monomial, map_one, mul_comm, C_mul_monomial, mul_one]
          rw [this, mul_assoc, Λ_map_mul, Λ_C_mul]
        have : (fun i => Λ L f ((b • y) i)) = ∑ u ∈ b.support,
            (monomial u (1 : K)) • fun i => Λ L (f ∘ₗ LinearMap.mulLeft K (coeff u b)) (y i) := by
          funext i
          rw [hb i, Finset.sum_apply]
          rfl
        rw [this]
        exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (ih _)
  have hmc : (fun i => map (algebraMap K L) (c i)) ∈ V (fun i => map (algebraMap K L) (F i)) := by
    refine hV d _ (fun i => (hc i).map _) ?_
    have := congrArg (map (algebraMap K L)) hcF
    rwa [map_sum, map_zero, Finset.sum_congr rfl fun i _ => map_mul _ (c i) (F i)] at this
  have h := key _ hmc f
  have hcid : (fun i => Λ L f (map (algebraMap K L) (c i))) = c := funext fun i => Λ_map L f hf (c i)
  rwa [hcid] at h

end Descent

section Assembly

open AlgebraicGeometry.HilbertFunctor

theorem finrank_piece_map {n : ℕ} (L : Type) [Field L] [Algebra K L] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J) (d : ℕ) :
    Module.finrank L (piece (J.map (MvPolynomial.map (algebraMap K L))) d) = Module.finrank K (piece J d) := by
  obtain ⟨-, h⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map n K L J hJ
  obtain ⟨e, -⟩ := h d
  rw [← e.finrank_eq, Module.finrank_baseChange]

theorem main (n m g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m)
    (hmax : ∀ J' : Ideal (MvPolynomial (Fin (n + 1)) K),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J' = Ideal.span s) →
      Module.finrank K (piece J' m) = Module.finrank K (piece (Ideal.span (Set.range F)) m) →
      Module.finrank K (piece J' (m + 1)) ≤ Module.finrank K (piece (Ideal.span (Set.range F)) (m + 1)))
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) : c ∈ V F := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact zero_degree_main n g F hF d c hc hcF
  · have hJgen := span_range_generated F hF
    have hJh := homogeneous_of_gen (Ideal.span (Set.range F)) hJgen

    have hmaxeq : Module.finrank K (piece (Ideal.span (Set.range F)) (m + 1)) =
        Nat.macaulayPow m (Module.finrank K (piece (Ideal.span (Set.range F)) m)) := by
      apply le_antisymm (MvPolynomial.finrank_piece_succ_le_macaulayPow n m hm K _ hJh)
      obtain ⟨J₁, hJ₁, h1, h2⟩ :=
        MvPolynomial.exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow n m hm
          (Module.finrank K (piece (Ideal.span (Set.range F)) m)) (finrank_piece_le _ _) K
      rw [← h2]
      exact hmax J₁ hJ₁ h1

    refine descend (AlgebraicClosure K) F ?_ d c hc hcF
    intro d' c' hc' hrel
    have hFL : ∀ i, (map (algebraMap K (AlgebraicClosure K)) (F i)).IsHomogeneous m := fun i => (hF i).map _
    refine infinite_main (K := AlgebraicClosure K) n m hm g _ hFL ?_ d' c' hc' hrel
    have hJL : Ideal.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) (Ideal.span (Set.range F)) =
        Ideal.span (Set.range fun i => MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← hJL, finrank_piece_map (AlgebraicClosure K) _ hJh, finrank_piece_map (AlgebraicClosure K) _ hJh]
    exact hmaxeq

end Assembly

end LinearSyzygies
p2m_reactivate "FermatProofs.S_MvPolynomial_relation_mem_span_of_forall_finrank_piece_succ_le.LinearSyzygies"

open MvPolynomial AlgebraicGeometry.HilbertFunctor in
theorem solution
    (n m g : ℕ) (K : Type) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m)
    (hmax : ∀ J' : Ideal (MvPolynomial (Fin (n + 1)) K),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J' = Ideal.span s) →
      Module.finrank K (piece J' m) = Module.finrank K (piece (Ideal.span (Set.range F)) m) →
      Module.finrank K (piece J' (m + 1)) ≤ Module.finrank K (piece (Ideal.span (Set.range F)) (m + 1)))
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) :
    c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K |
        (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} :=
  LinearSyzygies.main n m g F hF hmax d c hc hcF
end S_MvPolynomial_relation_mem_span_of_forall_finrank_piece_succ_le
end FermatProofs
end
section

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor

theorem MvPolynomial.relation_mem_span_of_forall_finrank_piece_succ_le
    (n m g : ℕ) (K : Type) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m)
    (hmax : ∀ J' : Ideal (MvPolynomial (Fin (n + 1)) K),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J' = Ideal.span s) →
      Module.finrank K (piece J' m) = Module.finrank K (piece (Ideal.span (Set.range F)) m) →
      Module.finrank K (piece J' (m + 1)) ≤ Module.finrank K (piece (Ideal.span (Set.range F)) (m + 1)))
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) :
    c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K |
        (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_relation_mem_span_of_forall_finrank_piece_succ_le.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_of_projective_piece_succ

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GotzmannPointOfProjectivePiece

variable {n : ℕ}

section Pieces

variable {A : Type} [CommRing A]

theorem finite_homogeneousSubmodule (A : Type) [CommRing A] (d : ℕ) :
    Module.Finite A ↥(homogeneousSubmodule (Fin (n + 1)) A d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {x : Fin (n + 1) →₀ ℕ | x.degree = d} :=
    ((Finsupp.finite_of_degree_le d).subset fun x (hx : x.degree = d) => le_of_eq hx).to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport A {x : Fin (n + 1) →₀ ℕ | x.degree = d})

theorem free_homogeneousSubmodule (A : Type) [CommRing A] (d : ℕ) :
    Module.Free A ↥(homogeneousSubmodule (Fin (n + 1)) A d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  exact Module.Free.of_basis (MvPolynomial.basisRestrictSupport A {x : Fin (n + 1) →₀ ℕ | x.degree = d})

theorem finite_piece (A : Type) [CommRing A] (J : Ideal (MvPolynomial (Fin (n + 1)) A)) (d : ℕ) :
    Module.Finite A (piece J d) := by
  haveI := finite_homogeneousSubmodule (n := n) A d
  exact Module.Finite.quotient A _

theorem natCard_degree_eq (d : ℕ) : Nat.card {s : Fin (n + 1) →₀ ℕ // s.degree = d} = (n + d).choose n := by
  classical
  let e : {s : Fin (n + 1) →₀ ℕ // s.degree = d} ≃ Sym (Fin (n + 1)) d :=
    { toFun := fun s => ⟨Finsupp.toMultiset s.1, by
        have h2 := s.2
        rw [Finsupp.degree_apply] at h2
        rw [Finsupp.card_toMultiset]
        simpa [Finsupp.sum] using h2⟩
      invFun := fun t => ⟨Multiset.toFinsupp (t : Multiset (Fin (n + 1))), by
        have h1 := Finsupp.card_toMultiset (Multiset.toFinsupp (t : Multiset (Fin (n + 1))))
        rw [Multiset.toFinsupp_toMultiset] at h1
        rw [Finsupp.degree_apply]
        have h2 : (t : Multiset (Fin (n + 1))).card = d := t.2
        simpa [Finsupp.sum, h2] using h1.symm⟩
      left_inv := fun s => by
        apply Subtype.ext
        simp
      right_inv := fun t => by
        apply Subtype.ext
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
    show n + 1 + d - 1 = n + d by omega, Nat.choose_symm_add]

theorem finrank_homogeneousSubmodule (A : Type) [CommRing A] [Nontrivial A] (d : ℕ) :
    Module.finrank A ↥(homogeneousSubmodule (Fin (n + 1)) A d) = (n + d).choose n := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  exact (Module.finrank_eq_nat_card_basis
    (MvPolynomial.basisRestrictSupport A {x : Fin (n + 1) →₀ ℕ | x.degree = d})).trans (natCard_degree_eq d)

theorem decompose_eq (q : MvPolynomial (Fin (n + 1)) A) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) A) q d : MvPolynomial (Fin (n + 1)) A) =
      homogeneousComponent d q :=
  MvPolynomial.decomposition.decompose'_apply q d

theorem homogeneousComponent_mul_add {G : MvPolynomial (Fin (n + 1)) A} {m : ℕ} (hG : G.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) A) (d : ℕ) :
    homogeneousComponent (m + d) (a * G) = homogeneousComponent d a * G := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) A)
    (a := a) (show G ∈ homogeneousSubmodule (Fin (n + 1)) A m from hG) (Nat.le_add_right m d)
  rw [decompose_eq, decompose_eq, Nat.add_sub_cancel_left] at this
  exact this

theorem homogeneousComponent_mul_of_lt {G : MvPolynomial (Fin (n + 1)) A} {m : ℕ} (hG : G.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) A) {e : ℕ} (he : e < m) :
    homogeneousComponent e (a * G) = 0 := by
  classical
  have := DirectSum.coe_decompose_mul_of_right_mem (𝒜 := homogeneousSubmodule (Fin (n + 1)) A)
    (a := a) e (show G ∈ homogeneousSubmodule (Fin (n + 1)) A m from hG)
  rw [decompose_eq, if_neg (not_le.mpr he)] at this
  exact this

theorem span_homogeneous (A : Type) [CommRing A] (s : Set (MvPolynomial (Fin (n + 1)) A)) (m : ℕ)
    (hs : ∀ p ∈ s, p.IsHomogeneous m) :
    ∀ p ∈ Ideal.span s, ∀ d : ℕ, homogeneousComponent d p ∈ Ideal.span s := by
  intro p hp d
  have H := Ideal.homogeneous_span (homogeneousSubmodule (Fin (n + 1)) A) s (fun x hx => ⟨m, hs x hx⟩)
  have := H d hp
  rwa [decompose_eq] at this

theorem exists_equiv_prod_ker {Q₁ Q₂ : Type} [AddCommGroup Q₁] [Module A Q₁] [AddCommGroup Q₂] [Module A Q₂]
    [Module.Projective A Q₂] (π : Q₁ →ₗ[A] Q₂) (hπ : Function.Surjective π) :
    ∃ e : Q₁ ≃ₗ[A] Q₂ × LinearMap.ker π, ∀ x, (e x).1 = π x := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hs' : ∀ y, π (s y) = y := fun y => by simpa using LinearMap.congr_fun hs y
  refine ⟨{ toFun := fun x => (π x, ⟨x - s (π x), by simp [hs']⟩)
            invFun := fun yk => s yk.1 + yk.2
            map_add' := fun x y => by ext <;> simp [map_add]; abel
            map_smul' := fun a x => by ext <;> simp [map_smul, smul_sub]
            left_inv := fun x => by simp
            right_inv := fun yk => by
              obtain ⟨y, k, hk⟩ := yk
              have hk' : π k = 0 := hk
              ext <;> simp [hs', hk'] }, fun x => rfl⟩

end Pieces

section SpanF

variable {A : Type} [CommRing A] {g m : ℕ}
  (F : Fin g → MvPolynomial (Fin (n + 1)) A) (hF : ∀ i, (F i).IsHomogeneous m)

theorem mem_span_iff (u : MvPolynomial (Fin (n + 1)) A) :
    u ∈ Ideal.span (Set.range F) ↔ ∃ a : Fin g → MvPolynomial (Fin (n + 1)) A, ∑ i, a i * F i = u :=
  Ideal.mem_span_range_iff_exists_fun

theorem sum_mul_mem (a : Fin g → MvPolynomial (Fin (n + 1)) A) :
    ∑ i, a i * F i ∈ Ideal.span (Set.range F) :=
  (mem_span_iff F _).mpr ⟨a, rfl⟩

theorem map_span_range (B : Type) [CommRing B] (φ : A →+* B) :
    (Ideal.span (Set.range F)).map (MvPolynomial.map φ) =
      Ideal.span (Set.range fun i => MvPolynomial.map φ (F i)) := by
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

include hF

theorem span_range_homogeneous :
    ∀ p ∈ Ideal.span (Set.range F), ∀ d : ℕ, homogeneousComponent d p ∈ Ideal.span (Set.range F) :=
  span_homogeneous A _ m (by rintro _ ⟨i, rfl⟩; exact hF i)

theorem span_range_generated :
    ∃ s : Set (MvPolynomial (Fin (n + 1)) A), (∀ p ∈ s, p.IsHomogeneous m) ∧
      Ideal.span (Set.range F) = Ideal.span s :=
  ⟨Set.range F, by rintro _ ⟨i, rfl⟩; exact hF i, rfl⟩

theorem homogeneousComponent_sum_mul_add (a : Fin g → MvPolynomial (Fin (n + 1)) A) (d : ℕ) :
    homogeneousComponent (m + d) (∑ i, a i * F i) = ∑ i, homogeneousComponent d (a i) * F i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => homogeneousComponent_mul_add (hF i) (a i) d

theorem isHomogeneous_sum_mul (a : Fin g → MvPolynomial (Fin (n + 1)) A) (d : ℕ)
    (ha : ∀ i, (a i).IsHomogeneous d) : (∑ i, a i * F i).IsHomogeneous (m + d) := by
  rw [Nat.add_comm m d]
  exact IsHomogeneous.sum _ _ _ fun i _ => (ha i).mul (hF i)

theorem exists_eq_sum_of_mem (u : MvPolynomial (Fin (n + 1)) A) (hu : u ∈ Ideal.span (Set.range F)) (d : ℕ)
    (hud : u.IsHomogeneous (m + d)) :
    ∃ a : Fin g → MvPolynomial (Fin (n + 1)) A, (∀ i, (a i).IsHomogeneous d) ∧ ∑ i, a i * F i = u := by
  obtain ⟨a, rfl⟩ := (mem_span_iff F _).mp hu
  refine ⟨fun i => homogeneousComponent d (a i), fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← homogeneousComponent_sum_mul_add F hF,
    homogeneousComponent_of_mem (show ∑ i, a i * F i ∈ homogeneousSubmodule (Fin (n + 1)) A (m + d) from hud),
    if_pos rfl]

theorem eq_zero_of_mem_of_lt (u : MvPolynomial (Fin (n + 1)) A) (hu : u ∈ Ideal.span (Set.range F)) {e : ℕ}
    (he : e < m) (hue : u.IsHomogeneous e) : u = 0 := by
  obtain ⟨a, rfl⟩ := (mem_span_iff F _).mp hu
  have : homogeneousComponent e (∑ i, a i * F i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => homogeneousComponent_mul_of_lt (hF i) (a i) he
  rwa [homogeneousComponent_of_mem (show ∑ i, a i * F i ∈ homogeneousSubmodule (Fin (n + 1)) A e from hue),
    if_pos rfl] at this

theorem comap_eq_bot_of_lt {e : ℕ} (he : e < m) :
    Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A e).subtype
      ((Ideal.span (Set.range F)).restrictScalars A) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply Subtype.ext
  exact eq_zero_of_mem_of_lt F hF x hx he x.2

noncomputable def presMap (d : ℕ) :
    (Fin g → ↥(homogeneousSubmodule (Fin (n + 1)) A d)) →ₗ[A] ↥(homogeneousSubmodule (Fin (n + 1)) A (m + d)) :=
  LinearMap.codRestrict (homogeneousSubmodule (Fin (n + 1)) A (m + d))
    (∑ i : Fin g, LinearMap.mulRight A (F i) ∘ₗ (homogeneousSubmodule (Fin (n + 1)) A d).subtype ∘ₗ
      LinearMap.proj i)
    (fun a => by
      have : (∑ i : Fin g, LinearMap.mulRight A (F i) ∘ₗ (homogeneousSubmodule (Fin (n + 1)) A d).subtype ∘ₗ
          LinearMap.proj i) a = ∑ i, (a i : MvPolynomial (Fin (n + 1)) A) * F i := by
        simp [LinearMap.sum_apply]
      rw [this]
      exact isHomogeneous_sum_mul F hF (fun i => (a i : MvPolynomial (Fin (n + 1)) A)) d (fun i => (a i).2))

theorem presMap_apply_coe (d : ℕ) (a : Fin g → ↥(homogeneousSubmodule (Fin (n + 1)) A d)) :
    (presMap F hF d a : MvPolynomial (Fin (n + 1)) A) = ∑ i, (a i : MvPolynomial (Fin (n + 1)) A) * F i := by
  simp [presMap, LinearMap.sum_apply]

theorem range_presMap (d : ℕ) :
    LinearMap.range (presMap F hF d) =
      Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A (m + d)).subtype
        ((Ideal.span (Set.range F)).restrictScalars A) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    change (presMap F hF d a : MvPolynomial (Fin (n + 1)) A) ∈ Ideal.span (Set.range F)
    rw [presMap_apply_coe]
    exact sum_mul_mem F _
  · intro hx
    change (x : MvPolynomial (Fin (n + 1)) A) ∈ Ideal.span (Set.range F) at hx
    obtain ⟨a, ha, hax⟩ := exists_eq_sum_of_mem F hF x hx d x.2
    refine ⟨fun i => ⟨a i, ha i⟩, Subtype.ext ?_⟩
    rw [presMap_apply_coe]
    exact hax

theorem finitePresentation_piece (e : ℕ) : Module.FinitePresentation A (piece (Ideal.span (Set.range F)) e) := by
  haveI := finite_homogeneousSubmodule (n := n) A e
  haveI := free_homogeneousSubmodule (n := n) A e
  haveI : Module.FinitePresentation A ↥(homogeneousSubmodule (Fin (n + 1)) A e) :=
    Module.finitePresentation_of_projective A _
  refine Module.finitePresentation_of_surjective
    (Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A e).subtype
      ((Ideal.span (Set.range F)).restrictScalars A)).mkQ (Submodule.mkQ_surjective _) ?_
  rw [Submodule.ker_mkQ]
  by_cases he : e < m
  · rw [comap_eq_bot_of_lt F hF he]
    exact Submodule.fg_bot
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp he)
    haveI := finite_homogeneousSubmodule (n := n) A d
    rw [← range_presMap F hF d, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _

end SpanF

theorem finrank_piece_of_lt {g m : ℕ} (K : Type) [Field K] (G : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hG : ∀ i, (G i).IsHomogeneous m) {e : ℕ} (he : e < m) :
    Module.finrank K (piece (Ideal.span (Set.range G)) e) = (n + e).choose n := by
  have hbot := comap_eq_bot_of_lt G hG he
  change Module.finrank K (↥(homogeneousSubmodule (Fin (n + 1)) K e) ⧸
    Submodule.comap (homogeneousSubmodule (Fin (n + 1)) K e).subtype ((Ideal.span (Set.range G)).restrictScalars K)) = _
  rw [hbot, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, finrank_homogeneousSubmodule]

section AtPrime

variable {A : Type} [CommRing A] {g m : ℕ} (h : ℕ → ℕ)
  (h₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = h e → Module.finrank K (piece J (e + 1)) ≤ h (e + 1))
  (F : Fin g → MvPolynomial (Fin (n + 1)) A) (hF : ∀ i, (F i).IsHomogeneous m)
  (hm : Module.Projective A (piece (Ideal.span (Set.range F)) m) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece (Ideal.span (Set.range F)) m) p = h m)
  (hm₁ : Module.Projective A (piece (Ideal.span (Set.range F)) (m + 1)) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece (Ideal.span (Set.range F)) (m + 1)) p = h (m + 1))

include hF in

theorem finrank_piece_residueField (p : PrimeSpectrum A) (d : ℕ)
    (hproj : Module.Projective A (piece (Ideal.span (Set.range F)) d)) :
    Module.finrank p.asIdeal.ResidueField
        (piece (Ideal.span (Set.range fun i => MvPolynomial.map (algebraMap A p.asIdeal.ResidueField) (F i))) d) =
      Module.rankAtStalk (piece (Ideal.span (Set.range F)) d) p := by
  haveI := hproj
  haveI := finite_piece A (Ideal.span (Set.range F)) d
  obtain ⟨-, hbc⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map n A
    p.asIdeal.ResidueField (Ideal.span (Set.range F)) (span_range_homogeneous F hF)
  obtain ⟨e, -⟩ := hbc d
  rw [← map_span_range F, ← e.finrank_eq, Module.rankAtStalk_eq]

include h₂ hF hm hm₁ in

theorem free_piece_atPrime (p : PrimeSpectrum A) (e : ℕ) :
    Module.Free (Localization.AtPrime p.asIdeal)
      (piece (Ideal.span (Set.range fun i =>
        MvPolynomial.map (algebraMap A (Localization.AtPrime p.asIdeal)) (F i))) e) := by
  set Ap := Localization.AtPrime p.asIdeal with hAp
  set Fp : Fin g → MvPolynomial (Fin (n + 1)) Ap := fun i => MvPolynomial.map (algebraMap A Ap) (F i) with hFp
  have hFp' : ∀ i, (Fp i).IsHomogeneous m := fun i => (hF i).map _
  obtain ⟨-, hbc⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map n A Ap
    (Ideal.span (Set.range F)) (span_range_homogeneous F hF)

  have hprojp : ∀ d, Module.Projective A (piece (Ideal.span (Set.range F)) d) →
      Module.Projective Ap (piece (Ideal.span (Set.range Fp)) d) := by
    intro d hd
    haveI := hd
    obtain ⟨e, -⟩ := hbc d
    haveI : Module.Projective Ap (Ap ⊗[A] piece (Ideal.span (Set.range F)) d) := Module.Projective.tensorProduct
    have := Module.Projective.of_equiv e
    rwa [map_span_range F] at this
  have h0 := hprojp m hm.1
  have h1 := hprojp (m + 1) hm₁.1

  set K := IsLocalRing.ResidueField Ap with hK
  set Fk : Fin g → MvPolynomial (Fin (n + 1)) K := fun i => MvPolynomial.map (IsLocalRing.residue Ap) (Fp i)
    with hFk
  have hFk' : ∀ i, (Fk i).IsHomogeneous m := fun i => (hFp' i).map _
  have hFk_eq : Fk = fun i => MvPolynomial.map (algebraMap A K) (F i) := by
    funext i
    simp only [hFk, hFp, MvPolynomial.map_map]
    congr 1

  have hdim : ∀ d, Module.Projective A (piece (Ideal.span (Set.range F)) d) →
      (∀ q : PrimeSpectrum A, Module.rankAtStalk (piece (Ideal.span (Set.range F)) d) q = h d) →
      Module.finrank K (piece (Ideal.span (Set.range Fk)) d) = h d := by
    intro d hd hr
    rw [hFk_eq]
    exact (finrank_piece_residueField F hF p d hd).trans (hr p)
  have hKm := hdim m hm.1 hm.2
  have hKm₁ := hdim (m + 1) hm₁.1 hm₁.2

  have hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * MvPolynomial.map (IsLocalRing.residue Ap) (Fp i) = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧
          ∑ i, l i * MvPolynomial.map (IsLocalRing.residue Ap) (Fp i) = 0} := by
    intro d c hc hcF
    refine MvPolynomial.relation_mem_span_of_forall_finrank_piece_succ_le n m g K Fk hFk' ?_ d c hc hcF
    intro J' hJ' hJ'm
    rw [hKm] at hJ'm
    rw [hKm₁]
    exact h₂ m le_rfl K J' hJ' hJ'm
  exact AlgebraicGeometry.HilbertFunctor.free_piece_of_isLocalRing_of_forall_relation_mem_span n m g Ap Fp hFp'
    h0 h1 hrel e

end AtPrime

end GotzmannPointOfProjectivePiece

open GotzmannPointOfProjectivePiece in
theorem solution
    (n m : ℕ) (h : ℕ → ℕ) (h₁ : ∀ d, d < m → h d = Nat.choose (n + d) n)
    (h₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = h e → Module.finrank K (piece J (e + 1)) ≤ h (e + 1))
    (h₃ : ∀ e, m ≤ e → ∃ (K : Type) (_ : Field K) (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) ∧
      Module.finrank K (piece J e) = h e ∧ Module.finrank K (piece J (e + 1)) = h (e + 1))
    (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∃ s : Set (MvPolynomial (Fin (n + 1)) A), (∀ p ∈ s, p.IsHomogeneous m) ∧ I = Ideal.span s)
    (hm : Module.Projective A (piece I m) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece I m) p = h m)
    (hm₁ : Module.Projective A (piece I (m + 1)) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece I (m + 1)) p = h (m + 1)) :
    ∃ P : Point A n h, P.I = I := by
  classical
  obtain ⟨s, hs, hIs⟩ := hI

  obtain ⟨g, F, hF, hIF⟩ : ∃ (g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) A),
      (∀ i, (F i).IsHomogeneous m) ∧ Ideal.span (Set.range F) = I := by
    haveI := hm.1
    haveI := finite_homogeneousSubmodule (n := n) A m
    let Km : Submodule A ↥(homogeneousSubmodule (Fin (n + 1)) A m) :=
      Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A m).subtype (I.restrictScalars A)
    obtain ⟨E, -⟩ := exists_equiv_prod_ker Km.mkQ (Submodule.mkQ_surjective _)
    haveI : Module.Finite A (LinearMap.ker Km.mkQ) :=
      Module.Finite.of_surjective ((LinearMap.snd A _ _).comp E.toLinearMap) fun k => ⟨E.symm (0, k), by simp⟩
    obtain ⟨g, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := ↥(LinearMap.ker Km.mkQ))
    have hvI : ∀ i, (((v i : ↥(LinearMap.ker Km.mkQ)) : ↥(homogeneousSubmodule (Fin (n + 1)) A m)) :
        MvPolynomial (Fin (n + 1)) A) ∈ I := by
      intro i
      have h1 : ((v i : ↥(LinearMap.ker Km.mkQ)) : ↥(homogeneousSubmodule (Fin (n + 1)) A m)) ∈ Km :=
        (Submodule.Quotient.mk_eq_zero Km).mp (LinearMap.mem_ker.mp (v i).2)
      exact h1
    refine ⟨g, fun i => (((v i : ↥(LinearMap.ker Km.mkQ)) : ↥(homogeneousSubmodule (Fin (n + 1)) A m)) :
        MvPolynomial (Fin (n + 1)) A), fun i => ((v i : ↥(LinearMap.ker Km.mkQ)) :
        ↥(homogeneousSubmodule (Fin (n + 1)) A m)).2, ?_⟩
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hvI i
    · rw [hIs, Ideal.span_le]
      intro q hq
      have hqI : q ∈ I := hIs ▸ Ideal.subset_span hq
      have hqKm : (⟨q, hs q hq⟩ : ↥(homogeneousSubmodule (Fin (n + 1)) A m)) ∈ LinearMap.ker Km.mkQ :=
        LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero Km).mpr
          (show ((⟨q, hs q hq⟩ : ↥(homogeneousSubmodule (Fin (n + 1)) A m)) : MvPolynomial (Fin (n + 1)) A) ∈ I
            from hqI))
      have hqK : (⟨⟨q, hs q hq⟩, hqKm⟩ : ↥(LinearMap.ker Km.mkQ)) ∈ Submodule.span A (Set.range v) := by
        rw [hv]; exact Submodule.mem_top

      let ψ : ↥(LinearMap.ker Km.mkQ) →ₗ[A] MvPolynomial (Fin (n + 1)) A :=
        (homogeneousSubmodule (Fin (n + 1)) A m).subtype ∘ₗ (LinearMap.ker Km.mkQ).subtype
      have hq' : q ∈ Submodule.span A (Set.range fun i => ψ (v i)) := by
        have := Submodule.mem_map_of_mem (f := ψ) hqK
        rw [Submodule.map_span, ← Set.range_comp] at this
        exact this
      exact Submodule.span_le_restrictScalars A (MvPolynomial (Fin (n + 1)) A) _ hq'
  subst hIF

  have hproj : ∀ d, Module.Projective A (piece (Ideal.span (Set.range F)) d) := by
    intro d
    haveI := finitePresentation_piece F hF d
    refine Module.projective_of_localization_maximal fun P hP => ?_
    let p : PrimeSpectrum A := ⟨P, hP.isPrime⟩
    have hfree := free_piece_atPrime h h₂ F hF hm hm₁ p d
    rw [← map_span_range F] at hfree
    haveI := hfree
    obtain ⟨-, hbc⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map n A
      (Localization.AtPrime P) (Ideal.span (Set.range F)) (span_range_homogeneous F hF)
    obtain ⟨e, -⟩ := hbc d
    exact Module.Projective.of_equiv
      ((LocalizedModule.equivTensorProduct P.primeCompl (piece (Ideal.span (Set.range F)) d)).trans e).symm

  have hrank : ∀ (d : ℕ) (p : PrimeSpectrum A), Module.rankAtStalk (piece (Ideal.span (Set.range F)) d) p = h d := by
    intro d p
    rw [← finrank_piece_residueField F hF p d (hproj d)]
    set K := p.asIdeal.ResidueField
    set Fk : Fin g → MvPolynomial (Fin (n + 1)) K := fun i => MvPolynomial.map (algebraMap A K) (F i)
    have hFk : ∀ i, (Fk i).IsHomogeneous m := fun i => (hF i).map _
    by_cases hd : d < m
    · rw [finrank_piece_of_lt K Fk hFk hd, h₁ d hd]
    · have hKm : Module.finrank K (piece (Ideal.span (Set.range Fk)) m) = h m :=
        (finrank_piece_residueField F hF p m (hproj m)).trans (hm.2 p)
      have hKm₁ : Module.finrank K (piece (Ideal.span (Set.range Fk)) (m + 1)) = h (m + 1) :=
        (finrank_piece_residueField F hF p (m + 1) (hproj (m + 1))).trans (hm₁.2 p)
      exact MvPolynomial.finrank_piece_eq_of_maximal_growth n m h h₂ h₃ K (Ideal.span (Set.range Fk))
        (span_range_generated Fk hFk) hKm hKm₁ d (not_lt.mp hd)
  exact ⟨{ I := Ideal.span (Set.range F)
           homogeneous := span_range_homogeneous F hF
           finite_piece := fun d => finite_piece A _ d
           projective_piece := hproj
           rankAtStalk_piece := hrank }, rfl⟩
end S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_of_projective_piece_succ
end FermatProofs
end
section

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

theorem AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_of_projective_piece_succ
    (n m : ℕ) (h : ℕ → ℕ) (h₁ : ∀ d, d < m → h d = Nat.choose (n + d) n)
    (h₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = h e → Module.finrank K (piece J (e + 1)) ≤ h (e + 1))
    (h₃ : ∀ e, m ≤ e → ∃ (K : Type) (_ : Field K) (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) ∧
      Module.finrank K (piece J e) = h e ∧ Module.finrank K (piece J (e + 1)) = h (e + 1))
    (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∃ s : Set (MvPolynomial (Fin (n + 1)) A), (∀ p ∈ s, p.IsHomogeneous m) ∧ I = Ideal.span s)
    (hm : Module.Projective A (piece I m) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece I m) p = h m)
    (hm₁ : Module.Projective A (piece I (m + 1)) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece I (m + 1)) p = h (m + 1)) :
    ∃ P : Point A n h, P.I = I := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_of_projective_piece_succ.solution
end
