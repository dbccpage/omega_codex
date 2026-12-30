import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.Commutation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CongruenceLevelBound
open ArtinGalois.Fam
variable {B : Base} {D : Datum B}

def Bd (w : RamanujanSelberg.Pl D.K) (t : w.adicCompletion D.K) : Prop :=
  ∃ x ∈ D.nn, Valued.v t ≤ Valued.v (baseToCompletion w (x : D.F))

theorem bd_zero (w : RamanujanSelberg.Pl D.K) : Bd (D := D) w 0 := ⟨0, zero_mem _, by simp⟩

theorem bd_add {w : RamanujanSelberg.Pl D.K} {s t : w.adicCompletion D.K} (hs : Bd (D := D) w s) (ht : Bd (D := D) w t) :
    Bd (D := D) w (s + t) := by
  obtain ⟨x, hx, hxs⟩ := hs
  obtain ⟨y, hy, hyt⟩ := ht
  rcases le_total (Valued.v (baseToCompletion w (x : D.F))) (Valued.v (baseToCompletion w (y : D.F))) with h | h
  · exact ⟨y, hy, Valuation.map_add_le _ (hxs.trans h) hyt⟩
  · exact ⟨x, hx, Valuation.map_add_le _ hxs (hyt.trans h)⟩

theorem bd_mul {w : RamanujanSelberg.Pl D.K} {s t : w.adicCompletion D.K} (hs : Bd (D := D) w s)
    (ht : Valued.v t ≤ 1) : Bd (D := D) w (s * t) := by
  obtain ⟨x, hx, hxs⟩ := hs
  refine ⟨x, hx, ?_⟩
  rw [map_mul]
  exact (mul_le_mul' hxs ht).trans (by rw [mul_one])

theorem bd_neg {w : RamanujanSelberg.Pl D.K} {s : w.adicCompletion D.K} (hs : Bd (D := D) w s) :
    Bd (D := D) w (-s) := by
  obtain ⟨x, hx, hxs⟩ := hs
  exact ⟨x, hx, by rwa [Valuation.map_neg]⟩

theorem bd_sum {w : RamanujanSelberg.Pl D.K} {ι : Type} (s : Finset ι) (f : ι → w.adicCompletion D.K)
    (h : ∀ l ∈ s, Bd (D := D) w (f l)) : Bd (D := D) w (∑ l ∈ s, f l) :=
  Finset.sum_induction f (Bd (D := D) w) (fun _ _ => bd_add) (bd_zero w) h

theorem v_mul_entry {w : RamanujanSelberg.Pl D.K} {M N : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)}
    (hM : ∀ i j, Valued.v (M i j) ≤ 1) (hN : ∀ i j, Valued.v (N i j) ≤ 1) (i j : Fin D.N) :
    Valued.v ((M * N) i j) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  exact mul_le_one' (hM i l) (hN l j)

theorem one_mem_Ucg (w : RamanujanSelberg.Pl D.K) : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ Ucg (D := D) w := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · by_cases h : i = j <;> simp [h]
  · by_cases h : i = j <;> simp [h]
  · obtain ⟨x, hx, hv⟩ := bd_zero (D := D) w
    refine ⟨x, hx, ?_⟩
    simp [Matrix.one_apply]

theorem mul_mem_Ucg {w : RamanujanSelberg.Pl D.K} {a b : GL (Fin D.N) (w.adicCompletion D.K)}
    (ha : a ∈ Ucg (D := D) w) (hb : b ∈ Ucg (D := D) w) : a * b ∈ Ucg (D := D) w := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [Units.val_mul]
    exact v_mul_entry ha1 hb1 i j
  · rw [mul_inv_rev, Units.val_mul]
    exact v_mul_entry hb2 ha2 i j
  · have e : (a * b).val - 1 = (a.val - 1) * b.val + (b.val - 1) := by
      rw [Units.val_mul, sub_mul, one_mul]
      abel
    have e' := congrFun (congrFun e i) j
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at e'
    show Bd (D := D) w ((a * b).val i j - if i = j then 1 else 0)
    rw [e']
    refine bd_add (bd_sum _ _ fun l _ => bd_mul ?_ (hb1 l j)) (hb3 i j)
    rw [Matrix.sub_apply, Matrix.one_apply]
    exact ha3 i l

theorem inv_mem_Ucg {w : RamanujanSelberg.Pl D.K} {a : GL (Fin D.N) (w.adicCompletion D.K)}
    (ha : a ∈ Ucg (D := D) w) : a⁻¹ ∈ Ucg (D := D) w := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  refine ⟨ha2, fun i j => ?_, fun i j => ?_⟩
  · rw [inv_inv]
    exact ha1 i j
  · have e : a⁻¹.val - 1 = -((a.val - 1) * a⁻¹.val) := by
      rw [sub_mul, one_mul, Units.mul_inv, neg_sub]
    have e' := congrFun (congrFun e i) j
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.one_apply] at e'
    show Bd (D := D) w (a⁻¹.val i j - if i = j then 1 else 0)
    rw [e']
    refine bd_neg (bd_sum _ _ fun l _ => bd_mul ?_ (ha2 l j))
    rw [Matrix.sub_apply, Matrix.one_apply]
    exact ha3 i l

theorem localComponent_mem_congruenceSubgroup_of_level {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) {u : FiniteAdelicGL₁₁ D}
    (hu : u ∈ LevelSubgroup D n cc) : atW D w u ∈ Ucg (D := D) w := by
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact (hx w).1 hw
  | one => rw [map_one]; exact one_mem_Ucg w
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem_Ucg hx hy
  | inv x _ hx => rw [map_inv]; exact inv_mem_Ucg hx

end ArtinGaloisProofs.CongruenceLevelBound

namespace ArtinGalois.Fam

theorem levelHasTorsionFreeFactor_holds {B : Base} : LevelHasTorsionFreeFactor (B := B) := fun _ _ _ w hw htf =>
  ⟨w, fun _ hu k hk h => htf _ (ArtinGaloisProofs.CongruenceLevelBound.localComponent_mem_congruenceSubgroup_of_level hw hu) k hk h⟩

end ArtinGalois.Fam
