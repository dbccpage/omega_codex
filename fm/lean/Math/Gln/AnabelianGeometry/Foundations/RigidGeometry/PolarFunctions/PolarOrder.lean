import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ReductionOnIntegers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PolarOrderBound
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

def Pol (x : K) (a : ℕ) : Prop := ∀ j n, n < -(a : ℤ) → L.co x j n = 0

theorem pol_mul {x y : K} {a c : ℕ} (hx : Pol L x a) (hy : Pol L y c) : Pol L (x * y) (a + c) := by
  intro j n hn
  have h := L.mu x y j n
  have e : (fun i : ℤ => L.co x j i * L.co y j (n - i)) = fun _ => 0 := by
    funext i
    by_cases hi : i < -(a : ℤ)
    · rw [hx j i hi, zero_mul]
    · rw [hy j (n - i) (by push_cast at hn; omega), mul_zero]
  rw [e] at h
  exact h.unique hasSum_zero

theorem pol_one : Pol L (1 : K) 0 := by
  intro j n hn
  rw [UnitCoefficientShift.co_one, if_neg (by omega)]

theorem pol_mono {x : K} {a c : ℕ} (hx : Pol L x a) (h : a ≤ c) : Pol L x c := fun j n hn => hx j n (by omega)

theorem pol_pow {x : K} {a : ℕ} (hx : Pol L x a) (n : ℕ) : Pol L (x ^ n) (n * a) := by
  induction n with
  | zero => simpa using pol_one L
  | succ n ih => rw [pow_succ, show (n + 1) * a = n * a + a by ring]; exact pol_mul L ih hx

theorem pol_prod {ι : Type} (s : Finset ι) (g : ι → K) (a : ι → ℕ) (h : ∀ i, Pol L (g i) (a i)) :
    Pol L (∏ i ∈ s, g i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using pol_one L
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb]; exact pol_mul L (h b) ih

theorem pol_pt (j : Fin (r + 1)) (z : S) : Pol L (L.pt j z) 1 := by
  intro j' n hn
  set g : LaurentCoefficientFamily r S := Pi.single j (Pi.single (-1) z) with hg
  have hex : ∃ x, L.co x = g := by
    refine (L.rg g).2 ⟨⟨max ‖z‖ 0, fun j' i => ?_⟩, fun j' => ?_⟩
    · by_cases hj : j' = j
      · subst hj; simp only [g, Pi.single_eq_same]
        by_cases hi : i = -1
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      · simp [g, Pi.single_eq_of_ne hj]
    · refine (tendsto_const_nhds (x := (0 : S))).congr' ?_
      filter_upwards [eventually_lt_atBot (-1 : ℤ)] with i hi
      by_cases hj : j' = j
      · subst hj; simp [g, Pi.single_eq_of_ne hi.ne]
      · simp [g, Pi.single_eq_of_ne hj]
  have hco : L.co (L.of g) = g := Classical.epsilon_spec hex
  show L.co (1 - L.of g) j' n = 0
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, hco, UnitCoefficientShift.co_one, if_neg (by omega)]
  by_cases hj : j' = j
  · subst hj; simp [g, Pi.single_eq_of_ne (show n ≠ -1 by omega)]
  · simp [g, Pi.single_eq_of_ne hj]
end PolarOrderBound
end PadicSections.G.LocalCurveModels
