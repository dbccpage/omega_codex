import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.CompleteHomogeneous
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.CongruentProducts

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_prod_sub_prod_le_of_norm_le_one₂ {F : Type} [NormedField F] [IsUltrametricDist F] {ι : Type}
    (s : Finset ι) (a b : ι → F) (r : ℝ) (hr : 0 ≤ r) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1)
    (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ r) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have ih' := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
        (fun k hk => hb k (Finset.mem_insert_of_mem hk)) (fun k hk => hab k (Finset.mem_insert_of_mem hk))
      have hpb : ‖∏ k ∈ s, b k‖ ≤ 1 := by
        rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun k hk => hb k (Finset.mem_insert_of_mem hk))
      have e : a i * ∏ k ∈ s, a k - b i * ∏ k ∈ s, b k =
          a i * (∏ k ∈ s, a k - ∏ k ∈ s, b k) + (a i - b i) * ∏ k ∈ s, b k := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖a i‖ * ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ ≤ 1 * r :=
              mul_le_mul (ha i (Finset.mem_insert_self i s)) ih' (norm_nonneg _) zero_le_one
          _ = r := one_mul r
      · rw [norm_mul]
        calc ‖a i - b i‖ * ‖∏ k ∈ s, b k‖ ≤ r * 1 :=
              mul_le_mul (hab i (Finset.mem_insert_self i s)) hpb (norm_nonneg _) hr
          _ = r := mul_one r

theorem completeHomogeneous_one_one {R : Type} [CommRing R] (k : ℕ) : hC ({1, 1} : Multiset R) k = (k : R) + 1 := by
  rw [completeHomogeneous_pair_eq_sum]; simp

theorem norm_coeff_prodOneSubMulX_le_one {F : Type} [NormedField F] [IsUltrametricDist F] (X : Multiset F)
    (hX : ∀ x ∈ X, ‖x‖ ≤ 1) (k : ℕ) : ‖(prodOneSubMulX X).coeff k‖ ≤ 1 := by
  induction X using Multiset.induction_on generalizing k with
  | empty =>
      simp only [prodOneSubMulX, Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
      split_ifs <;> simp
  | cons a s ih =>
      have ih' := ih (fun x hx => hX x (Multiset.mem_cons_of_mem hx))
      have ha := hX a (Multiset.mem_cons_self a s)
      have e : prodOneSubMulX (a ::ₘ s) = (1 - Polynomial.C a * Polynomial.X) * prodOneSubMulX s := by
        simp [prodOneSubMulX]
      rw [e, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
      refine (ultrametric_norm_sub_le_max₁₁ _ _).trans (max_le (ih' k) ?_)
      rw [norm_mul]
      rcases k with _ | k
      · simp
      · rw [Polynomial.coeff_X_mul]
        exact mul_le_one₀ ha (norm_nonneg _) (ih' k)

theorem finsum_const_mul_of_ne_zero {F : Type} [Field F] {ι : Type} (c : F) (hc : c ≠ 0) (g : ι → F) :
    ∑ᶠ i, c * g i = c * ∑ᶠ i, g i := by
  by_cases hfin : (Function.support g).Finite
  · exact (mul_finsum _ _).symm
  · have hs : Function.support (fun i => c * g i) = Function.support g := by
      ext i; simp [hc]
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support (by rw [hs]; exact hfin), mul_zero]

theorem norm_dirichletCoeff_sub_le {ka K : Type} [Field ka] [Field K] [Algebra ka K] {F : Type} [NormedField F]
    [IsUltrametricDist F] (pi : B.HPlace ka K → Kˣ) (la0 la1 : B.HDiv ka K → F) (ch : Ide ka K →* Fˣ)
    (f : Finset (B.HPlace ka K)) (n : ℤ) (hfin : {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n}.Finite)
    (r : ℝ) (hr : 0 ≤ r) (hch : ∀ x, ‖(ch x : F)‖ = 1)
    (hla : ∀ E : B.HDiv ka K, 0 ≤ E → ‖la0 E - la1 E‖ ≤ r) :
    ‖cf pi la0 ch f n - cf pi la1 ch f n‖ ≤ r := by
  have hS : {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n ∧ ∀ v ∈ f, E v = 0}.Finite :=
    hfin.subset fun E hE => ⟨hE.1, hE.2.1⟩
  have e0 : ∀ la : B.HDiv ka K → F, cf pi la ch f n =
      ∑ E ∈ hS.toFinset, la E * (ch (piE pi E) : F) := by
    intro la
    unfold cf
    rw [← finsum_mem_eq_finite_toFinset_sum _ hS]
    rfl
  rw [e0, e0, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr
  intro E hE
  rw [Set.Finite.mem_toFinset] at hE
  rw [← sub_mul, norm_mul, hch, mul_one]
  exact hla E hE.1

theorem norm_coeff_mul_sub_coeff_mul_le {F : Type} [NormedField F] [IsUltrametricDist F] (S0 S1 R : PowerSeries F)
    (r : ℝ) (hr : 0 ≤ r) (hS : ∀ n, ‖PowerSeries.coeff n S0 - PowerSeries.coeff n S1‖ ≤ r)
    (hR : ∀ n, ‖PowerSeries.coeff n R‖ ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (S0 * R) - PowerSeries.coeff n (S1 * R)‖ ≤ r := by
  rw [← map_sub, ← sub_mul, PowerSeries.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr
  intro p _
  rw [norm_mul, map_sub]
  calc ‖PowerSeries.coeff p.1 S0 - PowerSeries.coeff p.1 S1‖ * ‖PowerSeries.coeff p.2 R‖ ≤ r * 1 :=
        mul_le_mul (hS _) (hR _) (norm_nonneg _) hr
    _ = r := mul_one r

theorem coe_prodOneSubMulX_powerSeries {F : Type} [Field F] (X : Multiset F) :
    ((prodOneSubMulX X : Polynomial F) : PowerSeries F) =
      (X.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod := by
  unfold prodOneSubMulX
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

end FunctionFieldLFunctionRoots
end G
end PadicSections
