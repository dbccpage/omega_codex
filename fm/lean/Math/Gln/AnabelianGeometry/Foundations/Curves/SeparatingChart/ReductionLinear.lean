import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.PerturbedChart
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ComponentReductionValues

section V
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem place_val_zero_of_valuation_lt_one (V : HPlace k L) {f : L} (h : V.1.valuation f < 1) : ArtinSchreierPicard.Val V f 0 := by
  show V.1.valuation _ < 1
  simpa using h

theorem place_val_sum (V : HPlace k L) {ι : Type} (T : Finset ι) (f : ι → L) (c : ι → k)
    (h : ∀ j ∈ T, ArtinSchreierPicard.Val V (f j) (c j)) : ArtinSchreierPicard.Val V (∑ j ∈ T, f j) (∑ j ∈ T, c j) := by
  induction T using Finset.induction_on with
  | empty => exact place_val_zero_of_valuation_lt_one V (by simp)
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact place_val_add V (h a (Finset.mem_insert_self a T)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem val_pow_char_pow (p : ℕ) [Fact p.Prime] [CharP L p] (V : HPlace k L) {f : L} {c : k} (h : ArtinSchreierPicard.Val V f c) (e : ℕ) :
    ArtinSchreierPicard.Val V (f ^ p ^ e) (c ^ p ^ e) := by
  show V.1.valuation _ < 1
  rw [map_pow, ← sub_pow_char_pow, map_pow]
  exact pow_lt_one₀ zero_le h (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem valuation_sum_const_mul_le (W : ValuationSubring L) {ι : Type} (T : Finset ι) (c : ι → k) (e : ι → L) (B : W.ValueGroup)
    (hc : ∀ j ∈ T, algebraMap k L (c j) ∈ W) (h : ∀ j ∈ T, W.valuation (e j) ≤ B) :
    W.valuation (∑ j ∈ T, algebraMap k L (c j) * e j) ≤ B := by
  apply Valuation.map_sum_le
  intro j hj
  rw [map_mul]
  calc _ ≤ 1 * W.valuation (e j) := mul_le_mul_of_nonneg_right ((W.valuation_le_one_iff _).2 (hc j hj)) zero_le
    _ ≤ B := by rw [one_mul]; exact h j hj

end V

section I
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)

theorem const_mem_integralOverChart (u : F) (c : b.O) : ArtinSchreierPicard.up b.O c ∈ IntegralOverChart b u := by
  have hm : ArtinSchreierPicard.up b.O c ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))) :=
    Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c.1, c.2, rfl⟩)
  exact isIntegral_algebraMap (R := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) (x := ⟨_, hm⟩)

theorem chart_mem_integralOverChart (u : F) : u ∈ IntegralOverChart b u := by
  have hm : u ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))) :=
    Subring.subset_closure (Set.mem_insert _ _)
  exact isIntegral_algebraMap (R := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) (x := ⟨_, hm⟩)

theorem add_mem_integralOverChart {u x y : F} (hx : x ∈ IntegralOverChart b u) (hy : y ∈ IntegralOverChart b u) : x + y ∈ IntegralOverChart b u := IsIntegral.add hx hy
theorem mul_mem_integralOverChart {u x y : F} (hx : x ∈ IntegralOverChart b u) (hy : y ∈ IntegralOverChart b u) : x * y ∈ IntegralOverChart b u := IsIntegral.mul hx hy
theorem pow_mem_It {u x : F} (hx : x ∈ IntegralOverChart b u) (n : ℕ) : x ^ n ∈ IntegralOverChart b u := IsIntegral.pow hx n

theorem sum_up_mul_mem_It {u : F} {ι : Type} (T : Finset ι) (c : ι → b.O) (e : ι → F) (he : ∀ j ∈ T, e j ∈ IntegralOverChart b u) :
    ∑ j ∈ T, ArtinSchreierPicard.up b.O (c j) * e j ∈ IntegralOverChart b u := by
  induction T using Finset.induction_on with
  | empty => exact isIntegral_zero
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_integralOverChart b (mul_mem_integralOverChart b (const_mem_integralOverChart b u _) (he a (Finset.mem_insert_self a T)))
      (ih fun j hj => he j (Finset.mem_insert_of_mem hj))
end I

section J
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem red_sum_const_mul (M : GaussModel b F) (i : Fin M.n) {ι : Type} (T : Finset ι) (c : ι → b.O) (e : ι → F)
    (he : ∀ j ∈ T, e j ∈ M.V i) :
    M.red i (∑ j ∈ T, ArtinSchreierPicard.up b.O (c j) * e j) = ∑ j ∈ T, algebraMap κ (M.Fb i) (b.r (c j)) * M.red i (e j) := by
  rw [(red_sum_and_sum_mem M i T _ fun j hj => mul_mem (integer_const_mem_gaussValuation M i (c j)) (he j hj)).1]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [red_mul_of_mem₂ M i (integer_const_mem_gaussValuation M i (c j)) (he j hj), gaussModel_red_const]
end J

end ComponentReductionValues
end PadicSections.G.LocalCurveModels
