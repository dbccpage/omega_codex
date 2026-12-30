import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.RegularDifferential
set_option autoImplicit false
open scoped Matrix
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.HomComplexMatrixModel
open IntegralDuality IntegralDuality.FreeResolutionFromExactness
variable {Γ : Type} [Group Γ] (Fr : FiniteFreeGroupRingResolution Γ PUnit) (nn : ℕ)

def mF {a b : ℕ} (A : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) : Rep.free ℤ Γ (Fin a) ⟶ Rep.free ℤ Γ (Fin b) :=
  Rep.freeLift ℤ Γ (Rep.free ℤ Γ (Fin b)) (fun i => ∑ l, Finsupp.single l (A i l))

theorem mF_hom_single {a b : ℕ} (A : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) (i : Fin a) (r : MonoidAlgebra ℤ Γ) :
    ⇑((mF A).hom (Finsupp.single i r)) = fun l => r * A i l := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => funext l; simp
  | add a b ha hb => rw [Finsupp.single_add, map_add, Finsupp.coe_add, ha, hb]; funext l; simp [add_mul]
  | single g c =>
    funext l
    simp [mF, Finsupp.single_apply]
    induction A i l using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [mul_add, ha, hb]
    | single h r => simp [MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single]

theorem mF_hom_eq_vecMul {a b : ℕ} (A : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) (x : Fin a →₀ MonoidAlgebra ℤ Γ) :
    ⇑((mF A).hom x) = ⇑x ᵥ* A := by
  induction x using Finsupp.induction_linear with
  | zero => funext l; simp [Matrix.vecMul]
  | add a b ha hb => rw [map_add, Finsupp.coe_add, ha, hb, Finsupp.coe_add, Matrix.add_vecMul]
  | single i r =>
    rw [mF_hom_single]; funext l
    simp [Matrix.vecMul, dotProduct, Finsupp.single_apply]

open Classical in
def DifferentialInnerInverse (k : ℕ) : Matrix (Fin (Fr.m k)) (Fin (Fr.m (k + 1))) (MonoidAlgebra ℤ Γ) :=
  if h : ∃ Y : Matrix (Fin (Fr.m k)) (Fin (Fr.m (k + 1))) (MonoidAlgebra ℤ Γ), Fr.d k * Y * Fr.d k = Fr.d k then h.choose else 0

def TruncationIdempotent (k : ℕ) : Matrix (Fin (Fr.m k)) (Fin (Fr.m k)) (MonoidAlgebra ℤ Γ) :=
  if k < nn then 1 else if k = nn then 1 - DifferentialInnerInverse Fr k * Fr.d k else 0

def TruncationTerm (k : ℕ) : Submodule ℤ (Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) :=
  LinearMap.eqLocus (mF (TruncationIdempotent Fr nn k)).hom.toLinearMap LinearMap.id

theorem mem_truncationTerm_iff (k : ℕ) (x : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) : x ∈ TruncationTerm Fr nn k ↔ ⇑x ᵥ* TruncationIdempotent Fr nn k = ⇑x := by
  rw [TruncationTerm, LinearMap.mem_eqLocus, ← mF_hom_eq_vecMul]
  exact ⟨fun h => congrArg DFunLike.coe h, fun h => DFunLike.coe_injective h⟩

theorem Wk_le_comap_free_action (k : ℕ) (g : Γ) : TruncationTerm Fr nn k ≤ (TruncationTerm Fr nn k).comap ((Rep.free ℤ Γ (Fin (Fr.m k))).ρ g) := by
  intro x hx
  rw [Submodule.mem_comap, TruncationTerm, LinearMap.mem_eqLocus] at *
  change (mF (TruncationIdempotent Fr nn k)).hom ((Rep.free ℤ Γ (Fin (Fr.m k))).ρ g x) = (Rep.free ℤ Γ (Fin (Fr.m k))).ρ g x
  rw [(mF (TruncationIdempotent Fr nn k)).hom.isIntertwining]
  exact congrArg _ hx

abbrev TruncatedResolutionTerm (k : ℕ) : Rep ℤ Γ := Rep.subrepresentation (Rep.free ℤ Γ (Fin (Fr.m k))) (TruncationTerm Fr nn k) (Wk_le_comap_free_action Fr nn k)

theorem Em_lt {k : ℕ} (h : k < nn) : TruncationIdempotent Fr nn k = 1 := by simp [TruncationIdempotent, h]
theorem Em_gt {k : ℕ} (h : nn < k) : TruncationIdempotent Fr nn k = 0 := by
  simp [TruncationIdempotent, show ¬ k < nn by omega, show k ≠ nn by omega]
theorem Em_eq : TruncationIdempotent Fr nn nn = 1 - DifferentialInnerInverse Fr nn * Fr.d nn := by simp [TruncationIdempotent]

theorem mem_lt {k : ℕ} (h : k < nn) (x : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) : x ∈ TruncationTerm Fr nn k := by
  rw [mem_truncationTerm_iff, Em_lt Fr nn h, Matrix.vecMul_one]
theorem mem_gt {k : ℕ} (h : nn < k) (x : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) (hx : x ∈ TruncationTerm Fr nn k) : x = 0 := by
  rw [mem_truncationTerm_iff, Em_gt Fr nn h, Matrix.vecMul_zero] at hx
  exact DFunLike.coe_injective hx.symm

theorem differential_mem_truncationTerm (k : ℕ) (x : Fin (Fr.m (k + 1)) →₀ MonoidAlgebra ℤ Γ) (hx : x ∈ TruncationTerm Fr nn (k + 1)) :
    (dF Fr k).hom x ∈ TruncationTerm Fr nn k := by
  by_cases h : k < nn
  · exact mem_lt Fr nn h _
  · rw [mem_gt Fr nn (by omega) x hx, map_zero]; exact Submodule.zero_mem _

def dT (k : ℕ) : TruncatedResolutionTerm Fr nn (k + 1) ⟶ TruncatedResolutionTerm Fr nn k :=
  Rep.ofHom ⟨(dF Fr k).hom.toLinearMap.restrict (differential_mem_truncationTerm Fr nn k), fun g => LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun ((dF Fr k).hom.isIntertwining' g) (x : Fin (Fr.m (k + 1)) →₀ MonoidAlgebra ℤ Γ))⟩

theorem truncatedDifferential_apply (k : ℕ) (x : TruncatedResolutionTerm Fr nn (k + 1)) :
    (((dT Fr nn k).hom x : TruncationTerm Fr nn k) : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) =
      (dF Fr k).hom (x : Fin (Fr.m (k + 1)) →₀ MonoidAlgebra ℤ Γ) := rfl

theorem truncatedDifferential_comp_self (k : ℕ) : dT Fr nn (k + 1) ≫ dT Fr nn k = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext ?_))
  have h := congrArg (fun f => f.hom (x : Fin (Fr.m (k + 2)) →₀ MonoidAlgebra ℤ Γ)) (resolution_differential_comp_eq_zero Fr k)
  change (dF Fr k).hom ((dF Fr (k + 1)).hom (x : Fin (Fr.m (k + 2)) →₀ MonoidAlgebra ℤ Γ)) = 0
  exact h

def truncatedComplex : ChainComplex (Rep ℤ Γ) ℕ := ChainComplex.of (TruncatedResolutionTerm Fr nn) (dT Fr nn) (truncatedDifferential_comp_self Fr nn)

end ArtinGaloisProofs.HomComplexMatrixModel
