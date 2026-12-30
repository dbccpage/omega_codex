import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

def multiIndexWeight (w : Fin (m + 1) → ℤ) (I : Fin (m + 1) →₀ ℕ) : ℤ := ∑ j, w j * (I j : ℤ)

theorem multiIndexWeight_add (w : Fin (m + 1) → ℤ) (I J : Fin (m + 1) →₀ ℕ) :
    multiIndexWeight w (I + J) = multiIndexWeight w I + multiIndexWeight w J := by
  simp [multiIndexWeight, mul_add, Finset.sum_add_distrib]

theorem dg_map_add (I J : Fin (m + 1) →₀ ℕ) : dg (I + J) = dg I + dg J := by
  simp [dg, Finset.sum_add_distrib]

theorem multiIndexWeight_single (w : Fin (m + 1) → ℤ) (j : Fin (m + 1)) (k : ℕ) :
    multiIndexWeight w (Finsupp.single j k) = w j * k := by
  rw [multiIndexWeight, Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [Finsupp.single_apply, Ne.symm hl, hl]
  · simp

theorem dg_add_single_zero (I : Fin (m + 1) →₀ ℕ) (k : ℕ) : dg (I + Finsupp.single 0 k) = dg I := by
  simp only [dg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Fin.succ_ne_zero j).symm, add_zero]

theorem wt_e0 (I : Fin (m + 1) →₀ ℕ) : multiIndexWeight (Pi.single 0 1 : Fin (m + 1) → ℤ) I = I 0 := by
  rw [multiIndexWeight, Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem coeff_X0pow_mul (k : ℕ) (g : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff (I + Finsupp.single 0 k) (MvPowerSeries.X 0 ^ k * g) = MvPowerSeries.coeff I g := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, if_pos le_add_self, add_tsub_cancel_right,
    one_mul]

theorem coeff_X0pow_mul' (k : ℕ) (g : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff I (MvPowerSeries.X 0 ^ k * g) =
      if k ≤ I 0 then MvPowerSeries.coeff (I - Finsupp.single 0 k) g else 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  simp only [Finsupp.single_le_iff]

theorem mul_s_pow_add_eq_X_pow_mul {x : LeafSeriesFractionField m CC} {B : ℕ} {g : PS m CC} (e : x * sK m CC ^ B = ik g) (c : ℕ) :
    x * sK m CC ^ (B + c) = ik (MvPowerSeries.X 0 ^ c * g) := by
  rw [pow_add, ← mul_assoc, e, map_mul, map_pow, ← fractionCoord_eq_algebraMap_X, mul_comm]

theorem weightVanishing_iff_coeff_eq_zero {w : Fin (m + 1) → ℤ} (hw : w 0 = 1) {x : LeafSeriesFractionField m CC} {n : ℤ} {i B : ℕ} {g : PS m CC}
    (e : x * sK m CC ^ B = ik g) : Van w x n i ↔
      ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → multiIndexWeight w I < B + n → MvPowerSeries.coeff I g = 0 := by
  constructor
  · rintro ⟨B', g', e', h'⟩ I hI hwI
    have h'' : ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → multiIndexWeight w I < B' + n → MvPowerSeries.coeff I g' = 0 := h'
    rcases le_total B B' with hB | hB
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hB
      have hg : g' = MvPowerSeries.X 0 ^ c * g := toFraction_injective₂ (e'.symm.trans (mul_s_pow_add_eq_X_pow_mul e c))
      rw [← coeff_X0pow_mul c g I, ← hg]
      refine h'' _ (by rw [dg_add_single_zero]; exact hI) ?_
      rw [multiIndexWeight_add, multiIndexWeight_single, hw]; push_cast; linarith
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hB
      have hg : g = MvPowerSeries.X 0 ^ c * g' := toFraction_injective₂ (e.symm.trans (mul_s_pow_add_eq_X_pow_mul e' c))
      rw [hg, coeff_X0pow_mul']
      split_ifs with hc
      · have hJ : I - Finsupp.single 0 c + Finsupp.single 0 c = I :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hc)
        refine h'' _ (by rw [← hJ, dg_add_single_zero] at hI; exact hI) ?_
        rw [← hJ, multiIndexWeight_add, multiIndexWeight_single, hw] at hwI; push_cast at hwI; linarith
      · rfl
  · intro h; exact ⟨B, g, e, h⟩

theorem Ord_iff_Van {x : LeafSeriesFractionField m CC} {a : ℤ} {i : ℕ} : Ord x a i ↔ Van (Pi.single 0 1) x a i := by
  constructor <;> rintro ⟨B, g, e, h⟩ <;> refine ⟨B, g, e, fun I hI h2 => h I hI ?_⟩
  · have := wt_e0 (m := m) I; unfold multiIndexWeight at this; rw [this] at h2; exact h2
  · have := wt_e0 (m := m) I; unfold multiIndexWeight at this; rw [this]; exact h2

theorem ord_iff_coeff_eq_zero {x : LeafSeriesFractionField m CC} {a : ℤ} {i B : ℕ} {g : PS m CC} (e : x * sK m CC ^ B = ik g) :
    Ord x a i ↔ ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → (I 0 : ℤ) < B + a → MvPowerSeries.coeff I g = 0 := by
  rw [Ord_iff_Van, weightVanishing_iff_coeff_eq_zero (Pi.single_eq_same _ _) e]
  simp only [wt_e0]

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
