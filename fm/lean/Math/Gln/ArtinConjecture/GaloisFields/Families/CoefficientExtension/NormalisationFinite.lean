import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.DualBasisFormula
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Polynomial
open scoped TensorProduct
namespace ArtinGaloisProofs.NormalisationBaseChange
open ArtinGalois.Fam

section gen
variable {B Z R : Type} [CommRing B] [CommRing Z] [IsDomain Z] [Algebra B Z] [CommRing R]

abbrev bB (B Z : Type) [CommRing B] [CommRing Z] [IsDomain Z] [Algebra B Z] :
    B →+* integralClosure Z (FractionRing Z) :=
  (algebraMap Z (integralClosure Z (FractionRing Z))).comp (algebraMap B Z)

abbrev NormalisationBaseChange₂ (B Z : Type) [CommRing B] [CommRing Z] [IsDomain Z] [Algebra B Z] {R : Type} [CommRing R] (φ : B →+* R) :
    Type := Via (bB B Z) ⊗[B] Via φ

def normalisationIncludeLeft (φ : B →+* R) : integralClosure Z (FractionRing Z) →+* NormalisationBaseChange₂ B Z φ :=
  Algebra.TensorProduct.includeLeftRingHom (R := B) (A := Via (bB B Z)) (B := Via φ)

def normalisationIncludeRight (φ : B →+* R) : R →+* NormalisationBaseChange₂ B Z φ :=
  (Algebra.TensorProduct.includeRight (R := B) (A := Via (bB B Z)) (B := Via φ)).toRingHom

theorem eLg_apply (φ : B →+* R) (a : integralClosure Z (FractionRing Z)) :
    normalisationIncludeLeft (B := B) φ a = (show Via (bB B Z) from a) ⊗ₜ[B] (1 : Via φ) := rfl

theorem eRg_apply (φ : B →+* R) (r : R) :
    normalisationIncludeRight (B := B) (Z := Z) φ r = (1 : Via (bB B Z)) ⊗ₜ[B] (show Via φ from r) := rfl

def toV (B Z : Type) [CommRing B] [CommRing Z] [IsDomain Z] [Algebra B Z] : Z →+* integralClosure Z (FractionRing Z) :=
  algebraMap Z (integralClosure Z (FractionRing Z))

theorem normalisationIncludeRight_comp (φ : B →+* R) : (normalisationIncludeRight (Z := Z) φ).comp φ = (normalisationIncludeLeft φ).comp (bB B Z) := by
  ext b
  show (1 : Via (bB B Z)) ⊗ₜ[B] (algebraMap B (Via φ) b) = (algebraMap B (Via (bB B Z)) b) ⊗ₜ[B] (1 : Via φ)
  rw [← Algebra.TensorProduct.algebraMap_apply', ← Algebra.TensorProduct.algebraMap_apply]

theorem tmul_eq (φ : B →+* R) (a : Via (bB B Z)) (r : Via φ) :
    a ⊗ₜ[B] r = normalisationIncludeLeft φ a * normalisationIncludeRight φ r := by
  show a ⊗ₜ[B] r = (a ⊗ₜ[B] (1 : Via φ)) * ((1 : Via (bB B Z)) ⊗ₜ[B] r)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem dual_bar [IsDomain B] [IsIntegrallyClosed B] [CharZero B] [Module.Finite B Z] [FaithfulSMul B Z]
    (t : Z) (ht : (minpoly B t).natDegree = Module.finrank B Z) (z : integralClosure Z (FractionRing Z)) :
    ∃ g : B[X], g.natDegree < (minpoly B t).natDegree ∧
      toV B Z (aeval t (derivative (minpoly B t))) * z = toV B Z (aeval t g) := by
  obtain ⟨g, hg, e⟩ := ArtinGaloisProofs.F11_one.dual_formula t ht z.1 z.2
  refine ⟨g, ht ▸ hg, Subtype.ext ?_⟩
  simpa [toV] using e

theorem part_one [IsDomain B] [IsIntegrallyClosed B] [CharZero B] [Module.Finite B Z] [FaithfulSMul B Z]
    (φ : B →+* R) (t : Z) (ht : (minpoly B t).natDegree = Module.finrank B Z) (f : NormalisationBaseChange₂ B Z φ) :
    ∃ q : R[X], q.natDegree < (minpoly B t).natDegree ∧
      normalisationIncludeLeft φ (toV B Z (aeval t (derivative (minpoly B t)))) * f = q.eval₂ (normalisationIncludeRight (Z := Z) φ) (normalisationIncludeLeft φ (toV B Z t)) := by
  have hd : 0 < (minpoly B t).natDegree := minpoly.natDegree_pos (IsIntegral.of_finite B t)
  induction f using TensorProduct.induction_on with
  | zero => exact ⟨0, by simpa using hd, by rw [mul_zero, eval₂_zero]⟩
  | tmul z r =>
    have key : ∀ (z : integralClosure Z (FractionRing Z)) (r : R), ∃ q : R[X], q.natDegree < (minpoly B t).natDegree ∧
        normalisationIncludeLeft φ (toV B Z (aeval t (derivative (minpoly B t)))) * (normalisationIncludeLeft φ z * normalisationIncludeRight (Z := Z) φ r) =
          q.eval₂ (normalisationIncludeRight (Z := Z) φ) (normalisationIncludeLeft φ (toV B Z t)) := by
      intro z r
      obtain ⟨g, hg, e⟩ := dual_bar t ht z
      refine ⟨Polynomial.C r * g.map φ,
        lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt (natDegree_map_le) hg), ?_⟩
      have h2 : eval₂ (bB B Z) (toV B Z t) g = toV B Z (aeval t g) := by
        rw [aeval_def, Polynomial.hom_eval₂]; rfl
      rw [eval₂_mul, eval₂_C, eval₂_map, normalisationIncludeRight_comp, ← Polynomial.hom_eval₂, h2, ← e, map_mul]
      ring
    obtain ⟨q, h1, h2⟩ := key z r
    refine ⟨q, h1, ?_⟩
    rw [tmul_eq φ z r]
    exact h2
  | add x y hx hy =>
    obtain ⟨q1, h1, e1⟩ := hx
    obtain ⟨q2, h2, e2⟩ := hy
    exact ⟨q1 + q2, lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h1 h2), by rw [mul_add, e1, e2, eval₂_add]⟩

theorem includeLeft_mem_nonZeroDivisors {T S : Type} [CommRing T] [IsDomain T] [Algebra B T] [CommRing S] [Algebra B S] [Module.Flat B S]
    (a : T) (ha : a ≠ 0) :
    Algebra.TensorProduct.includeLeftRingHom (R := B) (B := S) a ∈ nonZeroDivisors (T ⊗[B] S) := by
  let g := LinearMap.rTensor S (LinearMap.mulLeft B a)
  have hg : Function.Injective g :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (mul_right_injective₀ ha)
  have e : ∀ x, g x = Algebra.TensorProduct.includeLeftRingHom (R := B) (B := S) a * x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [g, Algebra.TensorProduct.tmul_mul_tmul]
    | add u v hu hv => rw [map_add, hu, hv, mul_add]
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  exact hg (by rw [e, hx, map_zero])

attribute [local instance] FractionRing.liftAlgebra in
theorem bar_finite [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B] [CharZero B] [Module.Finite B Z]
    [FaithfulSMul B Z] : Module.Finite B (Via (bB B Z)) := by
  let K := FractionRing B
  let L := FractionRing Z
  haveI : Algebra.IsAlgebraic B Z := Algebra.IsIntegral.isAlgebraic
  haveI : Module.IsTorsionFree B Z := FaithfulSMul.to_isTorsionFree (R := B) (A := Z)
  have hr : Module.finrank K L = Module.finrank B Z := IsFractionRing.finrank_eq B K Z L
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [hr]; exact Module.finrank_pos)
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective B K)
  haveI : Algebra.IsSeparable K L := inferInstance
  haveI : Algebra.IsIntegral B Z := Algebra.IsIntegral.of_finite B Z
  let C := integralClosure Z L
  haveI : IsIntegralClosure C B L := ⟨Subtype.val_injective, fun {x} => by
    refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => ?_⟩
    · exact ⟨⟨x, hx.tower_top⟩, rfl⟩
    · rw [← hy]; exact isIntegral_trans (R := B) _ y.2⟩
  haveI : Module.Finite B C := IsIntegralClosure.finite B K L C
  have h : algebraMap B C = bB B Z := RingHom.ext fun b => Subtype.ext (by
    simp [C, IsScalarTower.algebraMap_apply B Z L]; rfl)
  have := RingHom.finite_algebraMap.2 (inferInstance : Module.Finite B C)
  rw [h] at this
  exact this

end gen
end ArtinGaloisProofs.NormalisationBaseChange
