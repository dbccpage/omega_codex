import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.FractionalPartDigits
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.BoxCoordinates
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.DigitCount
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.PrescribedPlaces
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.Statement

noncomputable section

namespace PadicSections
namespace G
namespace WordCopyCriterion

open Finset KummerReductionSourceData PadicSections.G.DigitBackgroundSet PadicSections.G.DigitBoxMembership PadicSections.G.OverwriteAveraging PadicSections.G.PrescribedArcLengths PadicSections.G.CopyPositionConditions

variable {K : Type} [Field K]

abbrev ReadPlaceIndex (X : Src K) (l : ℕ) (j : Fin X.J) : Type := Fin l × {j' : Fin X.J // j' ≠ j}

def rho (X : Src K) (n ta o l N : ℕ) (hn : 0 < n) (j : Fin X.J) (k : Fin N × ReadPlaceIndex X l j) : Fin n :=
  ⟨(ta + (X.la j n).val + o + (k.1 : ℕ) * l + (k.2.1 : ℕ) + n - (X.la k.2.2.1 n).val) % n, Nat.mod_lt _ hn⟩

def ReadPlaces (X : Src K) (n ta o l N : ℕ) (hn : 0 < n) (j : Fin X.J) : Finset (Fin n) :=
  univ.image (rho X n ta o l N hn j)

theorem rho_mem (X : Src K) (n ta o l N : ℕ) (hn : 0 < n) (j : Fin X.J) (k : Fin N × ReadPlaceIndex X l j) :
    rho X n ta o l N hn j k ∈ ReadPlaces X n ta o l N hn j := mem_image_of_mem _ (mem_univ _)

def tauOf {q : ℕ} (X : Src K) (n ta o l N : ℕ) (hn : 0 < n) (j : Fin X.J)
    (σ : {a // a ∈ ReadPlaces X n ta o l N hn j} → ↥(backgroundLetters q)) : Fin N → ReadPlaceIndex X l j → ↥(backgroundLetters q) :=
  fun c k => σ ⟨rho X n ta o l N hn j (c, k), rho_mem X n ta o l N hn j (c, k)⟩

def gS (n : ℕ) (R : Finset (Fin n)) {q : ℕ} (σ : {a // a ∈ R} → ↥(backgroundLetters q)) (g0 : ℕ → Fin 3 → ℕ) :
    ℕ → Fin 3 → ℕ := fun y =>
  if hh : ∃ hy : y < n, (⟨y, hy⟩ : Fin n) ∈ R then (σ ⟨⟨y, hh.1⟩, hh.2⟩).1 else g0 y

theorem update_prescribed_eq (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
    (R : Finset (Fin i.factorial))
    (hdis : ∀ y ∈ R, y.val ∉ PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta))
    (h : FreeDigitWord (qq X) i) (σ : {a // a ∈ R} → ↥(backgroundLetters (qq X))) :
    dW X wep blk i ta (overwriteOn R h σ) =
      dP (PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta) ∪ R.image Fin.val)
        (gS i.factorial R σ (fun y => (pv i.factorial (arcsOf X wep blk i.factorial ta) y).getD 0)) h := by
  rw [dW_eq_dP_prescribedPlaces]
  funext y
  have hlt : y % i.factorial < i.factorial := Nat.mod_lt _ (Nat.factorial_pos i)
  unfold dP overwriteOn gS
  by_cases hR : (⟨y % i.factorial, hlt⟩ : Fin i.factorial) ∈ R
  · have hP : y % i.factorial ∉ PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta) := hdis _ hR
    have hP2 : y % i.factorial ∈ PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta) ∪ R.image Fin.val :=
      mem_union_right _ (mem_image.2 ⟨_, hR, rfl⟩)
    rw [if_neg hP, if_pos hP2, dif_pos hR, dif_pos ⟨hlt, hR⟩]
  · have hP2 : y % i.factorial ∈ PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta) ∪ R.image Fin.val ↔
        y % i.factorial ∈ PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta) := by
      rw [mem_union, mem_image]
      constructor
      · rintro (h1 | ⟨z, hz, hz2⟩)
        · exact h1
        · exfalso; apply hR; have : z = ⟨y % i.factorial, hlt⟩ := Fin.ext hz2; rw [← this]; exact hz
      · intro h1; exact Or.inl h1
    have hex : ¬ ∃ hy : y % i.factorial < i.factorial, (⟨y % i.factorial, hy⟩ : Fin i.factorial) ∈ R :=
      fun ⟨_, h2⟩ => hR h2
    by_cases hP : y % i.factorial ∈ PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta)
    · rw [if_pos hP, if_pos (hP2.2 hP), dif_neg hex]
    · rw [if_neg hP, if_neg (fun h3 => hP (hP2.1 h3)), dif_neg hR]

end WordCopyCriterion
end G
end PadicSections

namespace PadicSections
namespace G
namespace WordCopyCriterion

open Finset KummerReductionSourceData PadicSections.G.DigitBackgroundSet PadicSections.G.DigitBoxMembership PadicSections.G.OverwriteAveraging PadicSections.G.PrescribedArcLengths PadicSections.G.CopyPositionConditions

variable {K : Type} [Field K]

def copyLetters (X : Src K) (w : List (Idx X.J X.t → ℕ)) (j : Fin X.J)
    (hb : ∀ k : ReadPlaceIndex X w.length j, prj k.2.1 (w.get k.1) ∈ backgroundLetters (qq X)) : ReadPlaceIndex X w.length j → ↥(backgroundLetters (qq X)) :=
  fun k => ⟨prj k.2.1 (w.get k.1), hb k⟩

def eW (X : Src K) (w : List (Idx X.J X.t → ℕ)) (r : Fin X.t) : ℕ → ℕ :=
  fun x => if hx : x < w.length then w.get ⟨x, hx⟩ (Sum.inr r) else 0

def WordDigitNumber (X : Src K) (w : List (Idx X.J X.t → ℕ)) (r : Fin X.t) : ℕ :=
  ∑ x ∈ range w.length, eW X w r x * qq X ^ x

theorem copy_iff (X : Src K) (hq : 2 < qq X) (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (j : Fin X.J)
    (hw : ∀ l ∈ wj j, ∀ idx, l idx < qq X)
    (off : Fin X.J → ℕ) (i ta N B : ℕ)
    (hB : (ta + (X.la j i.factorial).val) % i.factorial + B ≤ i.factorial)
    (hoB : off j + N * (wj j).length ≤ B)
    (hb : ∀ k : ReadPlaceIndex X (wj j).length j, prj k.2.1 ((wj j).get k.1) ∈ backgroundLetters (qq X))
    (σ : {a // a ∈ ReadPlaces X i.factorial ta (off j) (wj j).length N (Nat.factorial_pos i) j} → ↥(backgroundLetters (qq X)))
    (P : Finset ℕ) (g : ℕ → Fin 3 → ℕ)
    (hPR : ∀ k, (rho X i.factorial ta (off j) (wj j).length N (Nat.factorial_pos i) j k).val ∈ P)
    (hg : ∀ k, g (rho X i.factorial ta (off j) (wj j).length N (Nat.factorial_pos i) j k).val =
      (σ ⟨_, rho_mem X i.factorial ta (off j) (wj j).length N (Nat.factorial_pos i) j k⟩).1)
    (h : FreeDigitWord (qq X) i) (c : Fin N) :
    CopyOccurs X wj off i.factorial ta (dP P g h) j (c : ℕ) ↔
      tauOf X i.factorial ta (off j) (wj j).length N (Nat.factorial_pos i) j σ c = copyLetters X (wj j) j hb ∧
      ∀ r, CoordinateDigitBlock X i P g ((ta + (X.la j i.factorial).val) % i.factorial + off j) ((wj j).length * N) h r /
        (qq X ^ (wj j).length) ^ (c : ℕ) % qq X ^ (wj j).length = WordDigitNumber X (wj j) r := by
  have hn0 : 0 < i.factorial := Nat.factorial_pos i
  have hq1 : 1 ≤ qq X := by omega
  have hcl : (c : ℕ) * (wj j).length + (wj j).length ≤ N * (wj j).length := by
    have := Nat.mul_le_mul_right (wj j).length (c.2 : (c : ℕ) + 1 ≤ N); rwa [Nat.succ_mul] at this
  have hpos : ∀ x, x < (wj j).length → (ta + (X.la j i.factorial).val + off j + (c : ℕ) * (wj j).length + x) % i.factorial =
      (ta + (X.la j i.factorial).val) % i.factorial + off j + (c : ℕ) * (wj j).length + x := by
    intro x hx
    have e1 : ta + (X.la j i.factorial).val + off j + (c : ℕ) * (wj j).length + x = (ta + (X.la j i.factorial).val) + (off j + (c : ℕ) * (wj j).length + x) := by ring
    rw [e1, Nat.add_mod, Nat.mod_eq_of_lt (a := off j + (c : ℕ) * (wj j).length + x) (by omega), Nat.mod_eq_of_lt (by omega)]
    ring
  have hread : ∀ x (hx : x < (wj j).length) (j' : Fin X.J) (hj' : j' ≠ j),
      dP P g h ((ta + (X.la j i.factorial).val + off j + (c : ℕ) * (wj j).length + x + i.factorial - (X.la j' i.factorial).val) % i.factorial) =
        (tauOf X i.factorial ta (off j) (wj j).length N hn0 j σ c (⟨x, hx⟩, ⟨j', hj'⟩)).1 := by
    intro x hx j' hj'
    have hin := hPR (c, (⟨x, hx⟩, ⟨j', hj'⟩))
    unfold dP
    rw [if_pos (by rw [Nat.mod_mod]; exact hin), Nat.mod_mod]
    exact hg (c, (⟨x, hx⟩, ⟨j', hj'⟩))
  have hdig : ∀ r, (∀ x (hx : x < (wj j).length),
      uL X i.factorial (dP P g h) (ta + (X.la j i.factorial).val + off j + (c : ℕ) * (wj j).length + x) (Sum.inr r) =
        (wj j).get ⟨x, hx⟩ (Sum.inr r)) ↔
      CoordinateDigitBlock X i P g ((ta + (X.la j i.factorial).val) % i.factorial + off j) ((wj j).length * N) h r /
        (qq X ^ (wj j).length) ^ (c : ℕ) % qq X ^ (wj j).length = WordDigitNumber X (wj j) r := by
    intro r
    have heW : ∀ x, eW X (wj j) r x < qq X := by
      intro x; unfold eW; split_ifs
      · exact hw _ (List.get_mem _ _) _
      · omega
    have hD := DigitBoxExpansion.digits_iff (qq X) hq1
      (xa X i.factorial (aOf X i.factorial (dP P g h)) (Sum.inr r)).val
      ((ta + (X.la j i.factorial).val) % i.factorial + off j + (c : ℕ) * (wj j).length) (wj j).length
      (eW X (wj j) r) heW
    have hE : CoordinateDigitBlock X i P g ((ta + (X.la j i.factorial).val) % i.factorial + off j) ((wj j).length * N) h r /
        (qq X ^ (wj j).length) ^ (c : ℕ) % qq X ^ (wj j).length =
        (xa X i.factorial (aOf X i.factorial (dP P g h)) (Sum.inr r)).val /
          qq X ^ ((ta + (X.la j i.factorial).val) % i.factorial + off j + (c : ℕ) * (wj j).length) %
          qq X ^ (wj j).length := by
      unfold CoordinateDigitBlock
      rw [pow_mul, DigitBoxExpansion.div_pow_mod (qq X ^ (wj j).length) _ N c (Nat.one_le_pow _ _ hq1) c.2,
        Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, mul_comm (wj j).length]
    rw [hE, WordDigitNumber, ← hD]
    constructor
    · intro H x hx
      have := H x hx
      unfold uL at this
      rw [hpos x hx] at this
      rw [this]; simp [eW, hx]
    · intro H x hx
      unfold uL
      rw [hpos x hx, H x hx]; simp [eW, hx]
  unfold CopyOccurs
  constructor
  · intro H
    refine ⟨funext fun k => Subtype.ext ?_, fun r => (hdig r).1 (fun x hx => (H x hx).1 r)⟩
    obtain ⟨⟨x, hx⟩, ⟨j', hj'⟩⟩ := k
    rw [← hread x hx j' hj']
    exact (H x hx).2 j' hj'
  · rintro ⟨h1, h2⟩ x hx
    refine ⟨fun r => (hdig r).2 (h2 r) x hx, fun j' hj' => ?_⟩
    rw [hread x hx j' hj', h1]
    rfl

end WordCopyCriterion
end G
end PadicSections
