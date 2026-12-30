import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import Gln.AnabelianGeometry.Foundations.Analysis.Equidistribution.BoxMass
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.FractionalPartDigits

noncomputable section

namespace PadicSections
namespace G
namespace DigitBoxMembership

open Finset Filter Topology KummerReductionSourceData PadicSections.G.DigitBackgroundSet

variable {K : Type} [Field K]

def Y (X : Src K) (i : ℕ) (P : Finset ℕ) (g : ℕ → Fin 3 → ℕ) (ta : ℕ) (h : FreeDigitWord (qq X) i) (r : Fin X.t) : ℝ :=
  (qq X : ℝ) ^ ta * ((xa X i.factorial (aOf X i.factorial (dP P g h)) (Sum.inr r)).val : ℝ) /
    ((qq X : ℝ) ^ i.factorial - 1)

def InBox (q M t : ℕ) (bx : Fin t → ℕ) (y : Fin t → ℝ) : Prop :=
  ∀ r, (bx r : ℝ) / (q : ℝ) ^ M ≤ Int.fract (y r) ∧ Int.fract (y r) < ((bx r : ℝ) + 1) / (q : ℝ) ^ M

theorem backgroundLetters_nonempty (q : ℕ) (hq : 1 ≤ q) : (backgroundLetters q).Nonempty :=
  ⟨![0, 0, q - 1], by simp [backgroundLetters]; exact ⟨0, by omega, Or.inl rfl⟩⟩

theorem card_box_pos (q i : ℕ) (hq : 1 ≤ q) : 0 < Fintype.card (FreeDigitWord q i) := by
  have : Nonempty ↥(backgroundLetters q) := (backgroundLetters_nonempty q hq).to_subtype
  exact Fintype.card_pos

theorem digit_box_coordinates (p : ℕ) (X : Src K) (hS : SrcAx p X) (hq : 2 < qq X) (hI : Ind X) (hF : Four (K := K))
    (b M : ℕ) (bx : Fin X.t → ℕ) (hbx : ∀ r, bx r < qq X ^ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∀ P : Finset ℕ, P.card ≤ b → ∀ (g : ℕ → Fin 3 → ℕ) (ta : ℕ),
      |frac (q := qq X) (i := i) (fun h => InBox (qq X) M X.t bx (Y X i P g ta h)) -
        (((qq X : ℝ) ^ M) ^ X.t)⁻¹| ≤ ε := by
  by_contra hcon
  push Not at hcon
  choose I hI1 P hP g ta hbad using hcon
  have hq1 : 1 ≤ qq X := by omega
  have hD := PadicSections.G.TorusEquidistribution.d4i_holds X.t M (qq X) (by omega) (fun n => FreeDigitWord (qq X) (I n))
    (fun n _ => ((Fintype.card (FreeDigitWord (qq X) (I n)) : ℝ))⁻¹)
    (fun n o r => Y X (I n) (P n) (g n) (ta n) o r)
    (fun n o => by positivity)
    (fun n => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : (0 : ℝ) < Fintype.card (FreeDigitWord (qq X) (I n)) := by exact_mod_cast card_box_pos _ _ hq1
      field_simp)
    (fun k hk => by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨i0, hi0⟩ := hF p X hS hq hI b k hk (δ / 2) (by linarith)
      refine ⟨i0, fun n hn => ?_⟩
      have h4 := hi0 (I n) (le_trans hn (hI1 n)) (P n) (hP n) (g n) (ta n)
      rw [dist_zero_right, norm_norm]
      refine lt_of_le_of_lt (le_of_eq_of_le ?_ h4) (by linarith)
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      simp only [Y]
      push_cast
      rfl)
    bx hbx
  rw [Metric.tendsto_atTop] at hD
  obtain ⟨N, hN⟩ := hD ε hε
  have h1 := hN N le_rfl
  have h2 := hbad N
  rw [Real.dist_eq] at h1
  have heq : ∑ o ∈ Finset.univ.filter (fun o => ∀ r,
      (bx r : ℝ) / (qq X : ℝ) ^ M ≤ Int.fract (Y X (I N) (P N) (g N) (ta N) o r) ∧
        Int.fract (Y X (I N) (P N) (g N) (ta N) o r) < ((bx r : ℝ) + 1) / (qq X : ℝ) ^ M),
      ((Fintype.card (FreeDigitWord (qq X) (I N)) : ℝ))⁻¹ =
      frac (q := qq X) (i := I N) (fun h => InBox (qq X) M X.t bx (Y X (I N) (P N) (g N) (ta N) h)) := by
    rw [Finset.sum_const, nsmul_eq_mul, frac, div_eq_mul_inv]
    unfold InBox
    congr 2
    exact Finset.card_bij (fun a _ => a) (by intro a ha; simpa using ha) (by simp) (by intro b hb; exact ⟨b, by simpa using hb, rfl⟩)
  rw [heq] at h1
  linarith

end DigitBoxMembership
end G
end PadicSections

namespace PadicSections
namespace G
namespace DigitBoxMembership

open Finset Filter Topology KummerReductionSourceData PadicSections.G.DigitBackgroundSet

variable {K : Type} [Field K]

theorem frac_mem {q i : ℕ} {β : Type} (F : FreeDigitWord q i → β) (Φ : Finset β) :
    frac (q := q) (i := i) (fun h => F h ∈ Φ) = ∑ b ∈ Φ, frac (q := q) (i := i) (fun h => F h = b) := by
  classical
  unfold frac
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := Φ) (fun x hx => by simpa using hx)]
  push_cast
  apply Finset.sum_congr rfl
  intro b hb
  congr 2
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, h2⟩; exact h2
  · intro h2; exact ⟨h2 ▸ hb, h2⟩

def CoordinateDigitBlock (X : Src K) (i : ℕ) (P : Finset ℕ) (g : ℕ → Fin 3 → ℕ) (p0 M : ℕ) (h : FreeDigitWord (qq X) i)
    (r : Fin X.t) : ℕ :=
  (xa X i.factorial (aOf X i.factorial (dP P g h)) (Sum.inr r)).val / qq X ^ p0 % qq X ^ M

theorem coordinateDigitBlock_eq_iff_inBox (X : Src K) (hq : 2 < qq X) (i : ℕ) (P : Finset ℕ) (g : ℕ → Fin 3 → ℕ) (p0 M : ℕ)
    (hM : p0 + M ≤ i.factorial) (h : FreeDigitWord (qq X) i) (bx : Fin X.t → ℕ) :
    CoordinateDigitBlock X i P g p0 M h = bx ↔ InBox (qq X) M X.t bx (Y X i P g (i.factorial - p0 - M) h) := by
  rw [funext_iff]
  apply forall_congr'
  intro r
  have hpos : 2 ≤ qq X ^ i.factorial - 1 := by
    have : qq X ≤ qq X ^ i.factorial := Nat.le_self_pow (Nat.factorial_pos i).ne' _
    omega
  have : NeZero (qq X ^ i.factorial - 1) := ⟨by omega⟩
  exact DigitBoxExpansion.box_iff (qq X) i.factorial p0 M _ (bx r) (by omega) (ZMod.val_lt _) hM

end DigitBoxMembership
end G
end PadicSections

namespace PadicSections
namespace G
namespace DigitBoxMembership

open Finset Filter Topology KummerReductionSourceData PadicSections.G.DigitBackgroundSet

variable {K : Type} [Field K]

theorem u_digit (p : ℕ) (X : Src K) (hS : SrcAx p X) (hq : 2 < qq X) (hI : Ind X) (hF : Four (K := K))
    (b M : ℕ) (Φ : Finset (Fin X.t → ℕ)) (hΦ : ∀ bx ∈ Φ, ∀ r, bx r < qq X ^ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∀ P : Finset ℕ, P.card ≤ b → ∀ (g : ℕ → Fin 3 → ℕ) (p0 : ℕ),
      p0 + M ≤ i.factorial →
      |frac (q := qq X) (i := i) (fun h => CoordinateDigitBlock X i P g p0 M h ∈ Φ) -
        (Φ.card : ℝ) * (((qq X : ℝ) ^ M) ^ X.t)⁻¹| ≤ ε := by
  set ε' := ε / ((Φ.card : ℝ) + 1) with hε'
  have hε'p : 0 < ε' := by positivity
  have hev : ∀ bx ∈ Φ, ∀ᶠ i in atTop, ∀ P : Finset ℕ, P.card ≤ b → ∀ (g : ℕ → Fin 3 → ℕ) (ta : ℕ),
      |frac (q := qq X) (i := i) (fun h => InBox (qq X) M X.t bx (Y X i P g ta h)) -
        (((qq X : ℝ) ^ M) ^ X.t)⁻¹| ≤ ε' := by
    intro bx hbx
    obtain ⟨i0, hi0⟩ := digit_box_coordinates p X hS hq hI hF b M bx (hΦ bx hbx) ε' hε'p
    exact Filter.eventually_atTop.2 ⟨i0, hi0⟩
  rw [← Filter.eventually_all_finset] at hev
  obtain ⟨i0, hi0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨i0, fun i hi P hP g p0 hM => ?_⟩
  rw [frac_mem]
  have hc : ∀ bx ∈ Φ, frac (q := qq X) (i := i) (fun h => CoordinateDigitBlock X i P g p0 M h = bx) =
      frac (q := qq X) (i := i) (fun h => InBox (qq X) M X.t bx (Y X i P g (i.factorial - p0 - M) h)) := by
    intro bx _
    congr 1
    funext h
    exact propext (coordinateDigitBlock_eq_iff_inBox X hq i P g p0 M hM h bx)
  rw [Finset.sum_congr rfl hc]
  set c := (((qq X : ℝ) ^ M) ^ X.t)⁻¹
  calc |∑ bx ∈ Φ, frac (q := qq X) (i := i) (fun h => InBox (qq X) M X.t bx (Y X i P g (i.factorial - p0 - M) h)) - (Φ.card : ℝ) * c|
      = |∑ bx ∈ Φ, (frac (q := qq X) (i := i) (fun h => InBox (qq X) M X.t bx (Y X i P g (i.factorial - p0 - M) h)) - c)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ bx ∈ Φ, |frac (q := qq X) (i := i) (fun h => InBox (qq X) M X.t bx (Y X i P g (i.factorial - p0 - M) h)) - c| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ bx ∈ Φ, ε' := Finset.sum_le_sum (fun bx hbx => hi0 i hi bx hbx P hP g _)
    _ = (Φ.card : ℝ) * ε' := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ε := by
        rw [hε', mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith

end DigitBoxMembership
end G
end PadicSections
