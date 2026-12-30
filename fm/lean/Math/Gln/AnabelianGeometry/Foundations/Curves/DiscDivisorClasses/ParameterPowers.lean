import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.CoefficientProducts
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem boundedLaurent_coeff_of {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (f : LaurentCoefficientFamily r S)
    (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M) (ht : ∀ j, Tendsto (f j) atBot (nhds 0)) : L.co (L.of f) = f :=
  Classical.epsilon_spec ((L.rg f).2 ⟨hb, ht⟩)
theorem boundedLaurent_coeff_one {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (n : ℤ) :
    L.co 1 j n = if n = 0 then 1 else 0 := by
  have := L.cs 1 j n
  rwa [map_one] at this
def DiscParameterPower {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (M : ℤ) : K :=
  L.of fun j' n => if j' = j then (if n = M then 1 else 0) else (if n = 0 then 1 else 0)
theorem tendsto_ite_eq_atBot_zero {S : Type} [NormedCommRing S] (M : ℤ) : Tendsto (fun n : ℤ => if n = M then (1 : S) else 0) atBot (nhds 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot M] with n hn
  rw [if_neg hn.ne]
theorem coeff_discParameterPower {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (M : ℤ) :
    L.co (DiscParameterPower L j M) = fun j' n => if j' = j then (if n = M then 1 else 0) else (if n = 0 then 1 else 0) := by
  apply boundedLaurent_coeff_of
  · refine ⟨max ‖(1 : S)‖ 0, fun j' i => ?_⟩
    split_ifs <;> simp
  · intro j'
    split_ifs
    · exact tendsto_ite_eq_atBot_zero M
    · exact tendsto_ite_eq_atBot_zero 0
theorem hasSum_ite_mul_shift {S : Type} [NormedCommRing S] (a : ℤ → S) (M n : ℤ) :
    HasSum (fun i => (if i = M then (1 : S) else 0) * a (n - i)) (a (n - M)) := by
  convert hasSum_single (f := fun i => (if i = M then (1 : S) else 0) * a (n - i)) M (fun i hi => by simp [hi]) using 1
  simp
theorem coeff_discParameterPower_mul {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (M : ℤ) (x : K) (n : ℤ) :
    L.co (DiscParameterPower L j M * x) j n = L.co x j (n - M) := by
  have h := L.mu (DiscParameterPower L j M) x j n
  rw [coeff_discParameterPower] at h
  simp only [if_true] at h
  exact h.unique (hasSum_ite_mul_shift _ M n)
theorem coeff_discParameterPower_mul_of_ne {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) {j j' : Fin (r + 1)} (hj : j' ≠ j) (M : ℤ) (x : K) :
    L.co (DiscParameterPower L j M * x) j' = L.co x j' := by
  funext n
  have h := L.mu (DiscParameterPower L j M) x j' n
  rw [coeff_discParameterPower] at h
  simp only [if_neg hj] at h
  have h2 := h.unique (hasSum_ite_mul_shift _ 0 n)
  rwa [sub_zero] at h2
theorem discParameterPower_add {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (M M' : ℤ) :
    DiscParameterPower L j M * DiscParameterPower L j M' = DiscParameterPower L j (M + M') := by
  apply boundedLaurent_coeff_injective L
  funext j' n
  by_cases hj : j' = j
  · subst hj
    rw [coeff_discParameterPower_mul, coeff_discParameterPower, coeff_discParameterPower]
    simp only [if_true]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  · rw [coeff_discParameterPower_mul_of_ne L hj]
    rw [coeff_discParameterPower, coeff_discParameterPower]
    simp only [if_neg hj]
theorem discParameterPower_zero {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) : DiscParameterPower L j 0 = 1 := by
  apply boundedLaurent_coeff_injective L
  funext j' n
  rw [coeff_discParameterPower, boundedLaurent_coeff_one]
  dsimp only
  split_ifs <;> rfl
end PadicSections.G.LocalCurveModels.Q
