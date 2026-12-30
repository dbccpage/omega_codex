import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.BoxCoordinates
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.DigitCount
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.PrescribedPlaces
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.ReadingIndices

noncomputable section

namespace PadicSections
namespace G
namespace ProportionAveraging

open Finset KummerReductionSourceData PadicSections.G.DigitBackgroundSet PadicSections.G.OverwriteAveraging PadicSections.G.PrescribedArcLengths PadicSections.G.WordCopyCriterion

variable {K : Type} [Field K]

def Phi (Q N t : ℕ) (W : Fin t → ℕ) (S : Finset (Fin N)) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t => range (Q ^ N)).filter
    (fun e => ∀ c : Fin N, c ∈ S → ¬ ∀ r, e r / Q ^ (c : ℕ) % Q = W r)

theorem phi_val (Q N t : ℕ) (hQ : 1 ≤ Q) (W : Fin t → ℕ) (hW : ∀ r, W r < Q) (S : Finset (Fin N)) :
    ((Phi Q N t W S).card : ℝ) * (((Q : ℝ) ^ N) ^ t)⁻¹ =
      ∏ c : Fin N, (if c ∈ S then 1 - ((Q : ℝ) ^ t)⁻¹ else 1) := by
  unfold Phi
  rw [count Q N t hQ W hW S]
  have hQt : (1 : ℝ) ≤ (Q : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast hQ)
  have hQt' : 1 ≤ Q ^ t := Nat.one_le_pow _ _ hQ
  have e1 : (((Q : ℝ) ^ N) ^ t) = ∏ _c : Fin N, (Q : ℝ) ^ t := by
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm]
  rw [e1, Nat.cast_prod, ← prod_inv_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro c _
  split_ifs
  · rw [Nat.cast_sub hQt']; push_cast; field_simp
  · push_cast; field_simp

theorem rho_inj (X : Src K) (L B n ta o l N : ℕ) (hn : 0 < n) (hP : PositionsAdmissible X L B n ta) (j : Fin X.J)
    (hoB : o + N * l ≤ B) (hI : PadicSections.G.CopyPositionConditions.RhoInj (K := K)) :
    Function.Injective (rho X n ta o l N hn j) := by
  rintro ⟨c1, ⟨x1, ⟨j1, h1⟩⟩⟩ ⟨c2, ⟨x2, ⟨j2, h2⟩⟩⟩ heq
  have := hI X L B n ta hn hP j o l N hoB c1 c2 x1 x2 j1 j2 h1 h2 (congrArg Fin.val heq)
  obtain ⟨rfl, rfl, rfl⟩ := this
  rfl

theorem tau_inj {q : ℕ} (X : Src K) (n ta o l N : ℕ) (hn : 0 < n) (j : Fin X.J) :
    Function.Injective (tauOf (q := q) X n ta o l N hn j) := by
  intro σ1 σ2 H
  funext ⟨y, hy⟩
  obtain ⟨k, _, rfl⟩ := mem_image.1 hy
  exact congrFun (congrFun H k.1) k.2

theorem card_R {q : ℕ} (X : Src K) (n ta o l N : ℕ) (hn : 0 < n) (j : Fin X.J)
    (hinj : Function.Injective (rho X n ta o l N hn j)) :
    Fintype.card ({a // a ∈ ReadPlaces X n ta o l N hn j} → ↥(backgroundLetters q)) =
      Fintype.card (Fin N → ReadPlaceIndex X l j → ↥(backgroundLetters q)) := by
  have hc : (ReadPlaces X n ta o l N hn j).card = N * Fintype.card (ReadPlaceIndex X l j) := by
    unfold ReadPlaces; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hc, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, ← pow_mul, mul_comm]

theorem tau_sum {q : ℕ} (X : Src K) (n ta o l N : ℕ) (hn : 0 < n) (j : Fin X.J)
    (hinj : Function.Injective (rho X n ta o l N hn j)) (F : (Fin N → ReadPlaceIndex X l j → ↥(backgroundLetters q)) → ℝ) :
    ∑ σ : {a // a ∈ ReadPlaces X n ta o l N hn j} → ↥(backgroundLetters q), F (tauOf X n ta o l N hn j σ) = ∑ τ, F τ := by
  have hbij : Function.Bijective (tauOf (q := q) X n ta o l N hn j) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨tau_inj X n ta o l N hn j, card_R X n ta o l N hn j hinj⟩
  exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)

theorem card_fun_Qt_backgroundLetters (X : Src K) (q l : ℕ) (hq : 2 ≤ q) (j : Fin X.J) :
    Fintype.card (ReadPlaceIndex X l j → ↥(backgroundLetters q)) = (3 * q) ^ (l * (X.J - 1)) := by
  rw [Fintype.card_fun, Fintype.card_coe, card_backgroundLetters q hq, Fintype.card_prod, Fintype.card_fin]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

open Classical in
theorem frac_avg (q i : ℕ) (hq : 1 ≤ q) (R : Finset (Fin i.factorial)) (P : FreeDigitWord q i → Prop) :
    frac (q := q) (i := i) P = ((Fintype.card ({a // a ∈ R} → ↥(backgroundLetters q)) : ℝ))⁻¹ *
      ∑ σ : {a // a ∈ R} → ↥(backgroundLetters q), frac (q := q) (i := i) (fun h => P (overwriteOn R h σ)) := by
  have key := avg R (fun h : FreeDigitWord q i => if P h then (1 : ℝ) else 0)
  have : Nonempty ↥(backgroundLetters q) := (PadicSections.G.DigitBoxMembership.backgroundLetters_nonempty q hq).to_subtype
  have hK : (0 : ℝ) < Fintype.card ({a // a ∈ R} → ↥(backgroundLetters q)) := by exact_mod_cast Fintype.card_pos
  unfold frac
  simp only [Finset.card_filter]
  push_cast
  rw [← Finset.sum_div, key]
  field_simp

end ProportionAveraging
end G
end PadicSections
