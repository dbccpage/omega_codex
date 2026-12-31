import Gln.ForMathlib.Curve.Extension.Integral
import Gln.ForMathlib.Curve.Reduction.Defs
import Gln.ForMathlib.Valuation.Extension.Basic
import Gln.ForMathlib.Valuation.Gauss.Norm
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.CommutativeAlgebra.Localization.UnitIn

open IsLocalRing Module

noncomputable section

namespace ValuationSubring

variable {K : Type*} [Field K]

theorem exists_composite_valuation_lt_one {R : Type*} [CommRing R] [IsLocalRing R]
    {U : ValuationSubring K} (ι : R →+* K) (hU : ∀ a, ι a ∈ U) :
    ∃ A, (∀ a, ι a ∈ U.composite A) ∧ ∀ a ∈ maximalIdeal R,
    (U.composite A).valuation (ι a) < 1 := by
  obtain ⟨A, mem, local_hom⟩ := exists_factor_valuationRing ((residue U).comp (ι.codRestrict U hU))
  refine ⟨A, fun a ↦ ?_, fun a ha ↦ ?_⟩
  · exact (U.coe_mem_composite_iff A ⟨ι a, hU a⟩).2 (mem a)
  · rw [U.valuation_composite_lt_one_iff A, U.reduce_coe ⟨_, hU a⟩]
    exact ⟨hU a, (A.valuation_lt_one_iff ⟨_, mem a⟩).1 fun unit ↦ ha (local_hom.map_nonunit a unit)⟩

end ValuationSubring

namespace Curve.Place

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {x : Place F K} {W : ValuationSubring K}
  {f : K}

theorem mem_iff_value_mem (hx : x.deg = 1) (le : W ≤ x.ring) :
    f ∈ W ↔ f ∈ x.ring ∧ x.value f ∈ W.comap (algebraMap F K) := by
  refine (and_iff_right_of_imp (le ·)).symm.trans (and_congr_right fun hf ↦ ?_)
  have sub_mem : f - algebraMap F K (x.value f) ∈ W :=
    W.nonunits_le <| ValuationSubring.nonunits_le_nonunits.2 le <|
      x.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.1
        (x.valuation_sub_value_lt_one hx hf)
  rw [ValuationSubring.mem_comap]
  exact Iff.trans (by rw [sub_add_cancel]) (add_mem_cancel_left sub_mem)

end Curve.Place

namespace Curve.ConstantReduction

variable {F K : Type*} [Field F] {O : ValuationSubring F} [Field K] [Algebra F K]
  (V : ConstantReduction O K) {f g : K}

@[simp] theorem red_zero : V.red 0 = 0 := V.isAlgHomOn_red.map_zero

@[simp] theorem red_one : V.red 1 = 1 := V.isAlgHomOn_red.map_one

@[simp]
theorem red_algebraMap (a : O) :
    V.red (algebraMap O K a) = algebraMap (ResidueField O) V.Residue (residue O a) :=
  V.isAlgHomOn_red.map_algebraMap a

variable {V}

theorem red_add (hf : f ∈ V.ring) (hg : g ∈ V.ring) : V.red (f + g) = V.red f + V.red g :=
  V.isAlgHomOn_red.map_add hf hg

theorem red_sub (hf : f ∈ V.ring) (hg : g ∈ V.ring) : V.red (f - g) = V.red f - V.red g :=
  V.isAlgHomOn_red.map_sub hf hg

theorem red_mul (hf : f ∈ V.ring) (hg : g ∈ V.ring) : V.red (f * g) = V.red f * V.red g :=
  V.isAlgHomOn_red.map_mul hf hg

theorem red_pow (hf : f ∈ V.ring) (n : ℕ) : V.red (f ^ n) = V.red f ^ n :=
  V.isAlgHomOn_red.map_pow hf n

theorem red_sum_smul {ι : Type*} {s : Finset ι} (a : ι → O) {f : ι → K}
    (hf : ∀ i ∈ s, f i ∈ V.ring) :
    V.red (∑ i ∈ s, a i • f i) = ∑ i ∈ s, residue O (a i) • V.red (f i) := by
  simp only [V.isAlgHomOn_red.map_sum_smul a hf, ← ResidueField.algebraMap_eq, algebraMap_smul]

theorem red_zpow (hf : V.ring.valuation f = 1) (n : ℤ) : V.red (f ^ n) = V.red f ^ n :=
  have ⟨_, mem, inv_mem⟩ := V.ring.valuation_eq_one_iff_mem_and_inv_mem.1 hf
  V.isAlgHomOn_red.map_zpow mem inv_mem n

theorem red_inv (hf : V.ring.valuation f = 1) : V.red f⁻¹ = (V.red f)⁻¹ := by
  simpa using red_zpow hf (-1)

theorem red_div (hf : f ∈ V.ring) (hg : V.ring.valuation g = 1) :
    V.red (f / g) = V.red f / V.red g :=
  have ⟨_, mem, inv_mem⟩ := V.ring.valuation_eq_one_iff_mem_and_inv_mem.1 hg
  V.isAlgHomOn_red.map_div hf mem inv_mem

theorem red_ne_zero_iff : V.red f ≠ 0 ↔ V.ring.valuation f = 1 := by
  by_cases hf : f ∈ V.ring
  · rw [V.red_of_mem hf, residue_ne_zero_iff_isUnit, V.ring.valuation_eq_one_iff]
  · exact iff_of_false (by simp [red, V.ring.reduce_of_notMem hf])
      fun h ↦ hf (V.ring.mem_of_valuation_le_one f h.le)

theorem red_eq_zero_iff (hf : f ∈ V.ring) : V.red f = 0 ↔ V.ring.valuation f < 1 := by
  rw [V.red_of_mem hf, residue_eq_zero_iff, V.ring.valuation_lt_one_iff]

theorem exists_red_eq (x : V.Residue) : ∃ f ∈ V.ring, V.red f = x := by
  obtain ⟨f, rfl⟩ := residue_surjective x
  exact ⟨f, f.2, V.red_of_mem f.2⟩

end Curve.ConstantReduction
