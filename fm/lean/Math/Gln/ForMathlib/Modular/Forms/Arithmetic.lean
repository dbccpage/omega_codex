import Gln.ForMathlib.Modular.Functions.Basic
import Gln.ForMathlib.Modular.Functions.Fricke
import Gln.ForMathlib.Valuation.IntegralClosure.Basic
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Matrix Finset SetLike
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace Modular

variable {N : ℕ} {k : ℤ} {f : MatMod N → QSeriesFunction N}

instance : MulAction SL(2, ZMod N) (MatMod N) := .compHom _ SpecialLinearGroup.coeMonoidHom

theorem bijective_reduce_mul (g : SL(2, ℤ)) :
    Function.Bijective fun Y : MatMod N => reduce N g * Y :=
  MulAction.bijective (g : SL(2, ZMod N))

theorem apply_smul_of_mem_forms (hf : f ∈ forms N (MatMod N) k) (g : SL(2, ℤ))
    (Y : MatMod N) (τ : ℍ) :
    f (reduce N g * Y) (g • τ) = (denom g τ ^ 2) ^ k * f Y τ :=
  hf g Y τ

variable [NeZero N]

theorem apply_neg_of_mem_forms (hf : f ∈ forms N (MatMod N) k) (Y : MatMod N) : f (-Y) = f Y := by
  ext τ
  simpa [reduce, Matrix.map_neg, denom] using apply_smul_of_mem_forms hf (-1) Y τ

structure IsArithmeticForm (k : ℤ) (f : MatMod N → QSeriesFunction N) : Prop where
  mem_forms : f ∈ forms N (MatMod N) k
  mem_coeffSubring (Y : MatMod N) :
      (f Y).series ∈ coeffSubring (cyclotomicIntegers N)
  isConjugate (σ : ℂ ≃+* ℂ) (Y : MatMod N) :
    (f Y).IsConjugate σ (f (!![cyclotomicExponent N σ, 0; 0, 1] * Y))

variable (N) in
def arithmeticForms (k : ℤ) : AddSubgroup (MatMod N → QSeriesFunction N) where
  carrier := {f | IsArithmeticForm k f}
  add_mem' := fun ⟨form, mem, conj⟩ ⟨form', mem', conj'⟩ =>
    ⟨add_mem form form', fun Y => add_mem (mem Y) (mem' Y),
      fun σ Y => (conj σ Y).add (conj' σ Y)⟩
  zero_mem' := ⟨zero_mem _, fun _ => zero_mem _, fun _ _ => map_zero _⟩
  neg_mem' := fun ⟨form, mem, conj⟩ =>
    ⟨neg_mem form, fun Y => neg_mem (mem Y), fun σ Y => (map_neg ..).trans congr(-$(conj σ Y))⟩

instance : GradedMonoid (arithmeticForms N) where
  one_mem := ⟨one_mem_graded _, fun _ => one_mem _, fun _ _ => map_one _⟩
  mul_mem := fun _ _ _ _ ⟨form, mem, conj⟩ ⟨form', mem', conj'⟩ =>
    ⟨mul_mem_graded form form', fun Y => mul_mem (mem Y) (mem' Y),
      fun σ Y => (conj σ Y).mul (conj' σ Y)⟩

theorem const_mem_arithmeticForms {c : MatMod N → ℂ}
    (mem : ∀ Y, c Y ∈ cyclotomicIntegers N)
    (fixed : ∀ (g : SL(2, ℤ)) Y, c (reduce N g * Y) = c Y)
    (map_eq : ∀ (σ : ℂ ≃+* ℂ) Y, σ (c Y) = c (!![cyclotomicExponent N σ, 0; 0, 1] * Y)) :
    (fun Y => algebraMap ℂ _ (c Y)) ∈ arithmeticForms N 0 where
  mem_forms := mem_weightZeroForms.2 fun g Y _ => fixed g Y
  mem_coeffSubring Y := by simpa using single_mem_coeffSubring 0 (mem Y)
  isConjugate σ Y := by simp [QSeriesFunction.IsConjugate, map_eq]

theorem indicator_mem_arithmeticForms (P : MatMod N → Prop) [DecidablePred P]
    (hP : ∀ g Y, IsUnit g → (P (g * Y) ↔ P Y)) :
    (fun Y => algebraMap ℂ _ (if P Y then 1 else 0)) ∈ arithmeticForms N 0 := by
  refine const_mem_arithmeticForms (by simp [ite_mem]) (fun g Y => ?_) fun σ Y => ?_
  · simp only [hP _ Y (isUnit_reduce N g)]
  · have unit : IsUnit !![cyclotomicExponent N σ, 0; 0, 1] := by
      simp [isUnit_iff_isUnit_det, isUnit_cyclotomicExponent]
    simp only [hP _ Y unit, apply_ite σ, map_one, map_zero]

omit [NeZero N] in
theorem mul_mulVec_eq_zero_iff (v : Fin 2 → ZMod N) (g Y : MatMod N) (hg : IsUnit g) :
    (g * Y) *ᵥ v = 0 ↔ Y *ᵥ v = 0 := by
  rw [← mulVec_mulVec, (mulVec_injective_of_isUnit hg).eq_iff' (mulVec_zero _)]

theorem IsArithmeticForm.comp_mul_right (hf : IsArithmeticForm k f) (W : MatMod N) :
    IsArithmeticForm k fun Y => f (Y * W) where
  mem_forms g Y τ := (mul_assoc _ Y W ▸ apply_smul_of_mem_forms hf.mem_forms g (Y * W) τ :)
  mem_coeffSubring _ := hf.mem_coeffSubring _
  isConjugate σ Y := mul_assoc _ Y W ▸ hf.isConjugate σ _

theorem IsArithmeticForm.mem_coeffSubring_valuationSubring (hf : IsArithmeticForm k f)
    (O : ValuationSubring ℂ) (Y : MatMod N) : (f Y).series ∈ coeffSubring O.toSubring :=
  fun n => cyclotomicIntegers_le O (hf.mem_coeffSubring Y n)

theorem IsArithmeticForm.coe_mem_weightZeroForms (hf : IsArithmeticForm 0 f) :
    (fun g => f g.1) ∈ weightZeroForms N SL(2, ZMod N) :=
  fun γ g => hf.mem_forms γ g.1

theorem levelOneMonomial_mem_arithmeticForms (a b : ℕ) (n : ℤ) :
    (fun _ => levelOneMonomial N a b n) ∈ arithmeticForms N (2 * a + 3 * b + 6 * n) where
  mem_forms := levelOneMonomial_mem_forms a b n
  mem_coeffSubring _ := levelOneMonomial_mem_coeffSubring _
  isConjugate _ _ :=
    mapRingHom_eq_self_of_mem_coeffSubring_bot (levelOneMonomial_mem_coeffSubring ⊥) _

noncomputable def torsionForm (v : Fin 2 → ZMod N) (Y : MatMod N) : QSeriesFunction N :=
  (6 * N : ℂ) ^ 2 • (hasQExpansion_torsionValue (Y *ᵥ v)).toQSeriesFunction

@[simp] theorem torsionForm_apply (v : Fin 2 → ZMod N) (Y : MatMod N) (τ : ℍ) :
    torsionForm v Y τ = (6 * N) ^ 2 * torsionValue N (Y *ᵥ v) τ := (rfl)

theorem torsionForm_mem_arithmeticForms (v : Fin 2 → ZMod N) :
    torsionForm v ∈ arithmeticForms N 1 := by
  have coeff_eq (Y) (n : ℤ) : (torsionForm v Y).series.coeff n = if n < 0 then 0 else
      (6 * N) ^ 2 * (eisensteinCoeff (Y *ᵥ v) n.natAbs - eisensteinCoeff (N := N) 0 n.natAbs) := by
    simp [torsionForm, PowerSeries.coeff_coe, -mulVec_fin_two]
  have law (g : SL(2, ℤ)) (Y τ) :
      torsionForm v (reduce N g * Y) (g • τ) = (denom g τ ^ 2) ^ (1 : ℤ) * torsionForm v Y τ := by
    simp only [torsionForm_apply, ← mulVec_mulVec, torsionValue_smul, zpow_one, mul_left_comm]
  refine ⟨law, fun Y n => ?_, fun σ Y => ?_⟩
  · simp [coeff_eq, ite_mem, mul_sub, sub_mem, mul_eisensteinCoeff_mem_cyclotomicIntegers]
  · ext n
    simp [coeff_eq, apply_ite σ, map_eisensteinCoeff, map_ofNat, -mulVec_fin_two, -cons_mul,
      -cons_mulVec]

variable (N) in
noncomputable def arithmeticModularFunctions : Subring (MatMod N → ℍ → ℂ) :=
  (GradeZero.subring (arithmeticForms N)).map (QSeriesFunction.toFun.toRingHom.compLeft _)

namespace arithmeticModularFunctions

theorem div_discriminant_mem (hf : f ∈ arithmeticForms N 6) :
    (fun Y τ => f Y τ / discriminant τ) ∈ arithmeticModularFunctions N :=
  ⟨_, mul_mem_graded hf
    (levelOneMonomial_mem_arithmeticForms 0 0 (-1)), by simp [funext_iff, div_eq_mul_inv]⟩

theorem jInvariant_mem : (fun _ => jInvariant) ∈ arithmeticModularFunctions N := by
  simpa using! div_discriminant_mem (N := N) (levelOneMonomial_mem_arithmeticForms 3 0 0)

theorem indicator_mem (P : MatMod N → Prop) [DecidablePred P]
    (hP : ∀ g Y, IsUnit g → (P (g * Y) ↔ P Y)) :
    (fun Y _ => if P Y then 1 else 0) ∈ arithmeticModularFunctions N :=
  ⟨_, indicator_mem_arithmeticForms P hP, rfl⟩

theorem fricke_mem (v : Fin 2 → ZMod N) :
    ((6 * N : ℂ) ^ 2 • fun Y => fricke N (Y *ᵥ v)) ∈ arithmeticModularFunctions N := by
  have form :=
    mul_mem_graded (levelOneMonomial_mem_arithmeticForms 1 1 0) (torsionForm_mem_arithmeticForms v)
  convert div_discriminant_mem form using 2
  simp [funext_iff, fricke, field]

theorem stdAddChar_det_mem : (fun Y _ => stdAddChar Y.det) ∈ arithmeticModularFunctions N :=
  ⟨_, const_mem_arithmeticForms (fun _ => stdAddChar_mem_cyclotomicIntegers _)
    (by simp [det_reduce]) (by simp [map_stdAddChar, -cons_mul]), rfl⟩

variable {f : MatMod N → ℍ → ℂ} (hf : f ∈ arithmeticModularFunctions N) (Y : MatMod N) {τ : ℍ}
include hf

theorem apply_smul (g : SL(2, ℤ)) (τ : ℍ) : f (reduce N g * Y) (g • τ) = f Y τ := by
  obtain ⟨f, hf, rfl⟩ := hf
  exact mem_weightZeroForms.1 hf.mem_forms g Y τ

theorem comp_mul_right : (fun W => f (W * Y)) ∈ arithmeticModularFunctions N := by
  obtain ⟨f, hf, rfl⟩ := hf
  exact ⟨_, hf.comp_mul_right Y, rfl⟩

theorem mem_modularFunctions (O : ValuationSubring ℂ) : f Y ∈ modularFunctions N O := by
  obtain ⟨f, hf, rfl⟩ := hf
  exact coe_mem_modularFunctions hf.mem_forms (hf.mem_coeffSubring_valuationSubring O) dvd_rfl Y

theorem apply_mem_of_jInvariant_mem {O : ValuationSubring ℂ} (hj : jInvariant τ ∈ O) : f Y τ ∈ O :=
  apply_mem_of_mem_modularFunctions (mem_modularFunctions hf Y O) hj

end arithmeticModularFunctions

end Modular
