import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientComparisonOperators
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B}

section op
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D))
  (σ : Representation R (GL (Fin D.N) D.K) M)

def mkLin {ι : Type} (Rs : Finset ι) (a : ι → R) (p : ι → FiniteAdelicGL₁₁ D)
    (hinv : ∀ (F : LevelInvariantFunctions₂ D (R := R) (M := M) U), ∀ u ∈ U, ∀ g, ∑ x ∈ Rs, a x • F.1 (g * u * p x) = ∑ x ∈ Rs, a x • F.1 (g * p x)) :
    LevelInvariantFunctions₂ D (R := R) (M := M) U →ₗ[R] LevelInvariantFunctions₂ D (R := R) (M := M) U where
  toFun F := ⟨fun g => ∑ x ∈ Rs, a x • F.1 (g * p x), fun u hu g => hinv F u hu g⟩
  map_add' F F' := Subtype.ext (funext fun g => by simp [Finset.sum_add_distrib, smul_add])
  map_smul' r F := Subtype.ext (funext fun g => by simp [Finset.smul_sum, smul_comm r])

def mkOp {ι : Type} (Rs : Finset ι) (a : ι → R) (p : ι → FiniteAdelicGL₁₁ D)
    (hinv : ∀ (F : LevelInvariantFunctions₂ D (R := R) (M := M) U), ∀ u ∈ U, ∀ g, ∑ x ∈ Rs, a x • F.1 (g * u * p x) = ∑ x ∈ Rs, a x • F.1 (g * p x)) :
    Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ) :=
  Rep.ofHom ⟨mkLin U Rs a p hinv, fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => by
    show ∑ x ∈ Rs, a x • σ γ (F.1 ((iK D γ)⁻¹ * (g * p x))) = σ γ (∑ x ∈ Rs, a x • F.1 ((iK D γ)⁻¹ * g * p x))
    simp [mul_assoc])⟩

theorem mkOp_apply {ι : Type} (Rs : Finset ι) (a : ι → R) (p : ι → FiniteAdelicGL₁₁ D)
    (hinv : ∀ (F : LevelInvariantFunctions₂ D (R := R) (M := M) U), ∀ u ∈ U, ∀ g, ∑ x ∈ Rs, a x • F.1 (g * u * p x) = ∑ x ∈ Rs, a x • F.1 (g * p x))
    (F : LevelInvariantFunctions₂ D (R := R) (M := M) U) (g : FiniteAdelicGL₁₁ D) :
    (((mkOp U σ Rs a p hinv).hom F : LevelInvariantFunctions₂ D (R := R) (M := M) U) : FiniteAdelicGL₁₁ D → M) g = ∑ x ∈ Rs, a x • (F : FiniteAdelicGL₁₁ D → M) (g * p x) := rfl

def ind (m : M) (q : FiniteAdelicGL₁₁ D ⧸ U) : LevelInvariantFunctions₂ D (R := R) (M := M) U :=
  ⟨fun g => if (g : FiniteAdelicGL₁₁ D ⧸ U) = q then m else 0, fun u hu g => by
    show (if ((g * u : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = q then m else 0) = _
    rw [QuotientGroup.mk_mul_of_mem g hu]⟩

theorem ind_apply (m : M) (q : FiniteAdelicGL₁₁ D ⧸ U) (g : FiniteAdelicGL₁₁ D) :
    ((ind U m q : LevelInvariantFunctions₂ D (R := R) (M := M) U) : FiniteAdelicGL₁₁ D → M) g = if (g : FiniteAdelicGL₁₁ D ⧸ U) = q then m else 0 := rfl

theorem sum_cosets {ι : Type} (S : Finset ι) (a : ι → R) (p : ι → FiniteAdelicGL₁₁ D) (Q : Finset (FiniteAdelicGL₁₁ D ⧸ U))
    (hQ : ∀ x ∈ S, (p x : FiniteAdelicGL₁₁ D ⧸ U) ∈ Q) (F : LevelInvariantFunctions₂ D (R := R) (M := M) U) :
    ∑ x ∈ S, a x • F.1 (p x) = ∑ q ∈ Q, (∑ x ∈ S with (p x : FiniteAdelicGL₁₁ D ⧸ U) = q, a x) • F.1 (Quotient.out q) := by
  rw [← Finset.sum_fiberwise_of_maps_to hQ]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hq := (Finset.mem_filter.1 hx).2
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (p x)
  rw [← hq]
  exact congrArg (a x • ·) ((congrArg F.1 hu).trans (F.2 u u.2 (p x))).symm
end op

theorem transfer {U : Subgroup (FiniteAdelicGL₁₁ D)} {M Mp : Type} [AddCommGroup M] [Module ℂ M] [Nontrivial M]
    [AddCommGroup Mp] [Module (Ql B.p) Mp] {ι κ : Type} (R1 : Finset ι) (R2 : Finset κ) (a : ι → Ql B.p)
    (b : κ → Ql B.p) (p : ι → FiniteAdelicGL₁₁ D) (p' : κ → FiniteAdelicGL₁₁ D)
    (h : ∀ F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U, ∑ x ∈ R1, B.iC (a x) • F.1 (p x) = ∑ y ∈ R2, B.iC (b y) • F.1 (p' y))
    (F : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Mp) U) : ∑ x ∈ R1, a x • F.1 (p x) = ∑ y ∈ R2, b y • F.1 (p' y) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let Q : Finset (FiniteAdelicGL₁₁ D ⧸ U) := R1.image (fun x => (p x : FiniteAdelicGL₁₁ D ⧸ U)) ∪ R2.image (fun y => (p' y : FiniteAdelicGL₁₁ D ⧸ U))
  rw [sum_cosets U R1 a p Q (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)) F,
    sum_cosets U R2 b p' Q (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)) F]
  refine Finset.sum_congr rfl fun q _ => congrArg (· • _) ?_
  have hq := h (ind U m q)
  simp only [ind_apply, smul_ite, smul_zero, ← Finset.sum_filter, ← Finset.sum_smul, ← map_sum] at hq
  exact B.iC.injective (smul_left_injective ℂ hm hq)
end ArtinGaloisProofs.CoefficientComparisonOperators
