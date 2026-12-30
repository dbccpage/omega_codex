import Gln.AnabelianGeometry.Foundations.MagnusExpansion.TruncationKernel

namespace PadicSections
namespace MagnusFiltration

open TruncCoef

variable {X : Type}

theorem ExistFin.length_le (wt : X → ℕ) (hwt : ∀ i, 1 ≤ wt i) :
    ∀ l : List X, l.length ≤ (l.map wt).sum
  | [] => by simp
  | a :: l => by
    have := ExistFin.length_le wt hwt l
    have := hwt a
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem ExistFin.coef_sum {ι : Type} (T : Finset ι) (f : ι → FreeAlgebra ℤ X)
    (w : FreeMonoid X) : coef (∑ i ∈ T, f i) w = ∑ i ∈ T, coef (f i) w := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [coef_zero]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coef_add, ih]

theorem ExistFin.finite (p : ℕ) [Fact p.Prime] [Finite X] (wt : X → ℕ) (hwt : ∀ i, 1 ≤ wt i)
    (n : ℕ) : Finite (Trunc p wt n) := by
  classical
  let S := (List.finite_length_lt X n).toFinset
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let Φ : (S → ZMod (p ^ n)) → Trunc p wt n := fun c =>
    RingQuot.mkRingHom (TruncRel p wt n)
      (∑ s : S, ((c s).val : ℤ) • word ℤ (FreeMonoid.ofList s.1))
  refine Finite.of_surjective Φ ?_
  intro y
  obtain ⟨P, rfl⟩ := RingQuot.mkRingHom_surjective _ y
  refine ⟨fun s => (coef P (FreeMonoid.ofList s.1) : ZMod (p ^ n)), ?_⟩
  apply (trunc_thm p X wt n _ _).2
  intro w
  by_cases hw : n ≤ freeMonoidWordWeight wt w
  · rw [show n - freeMonoidWordWeight wt w = 0 by omega, pow_zero]; exact one_dvd _
  have hlen : w.toList.length < n := lt_of_le_of_lt (ExistFin.length_le wt hwt _) (by
    unfold freeMonoidWordWeight at hw; omega)
  have hs0 : w.toList ∈ S := by simp [S, hlen]
  rw [coef_sub, ExistFin.coef_sum]
  simp only [coef_smul, coef_word]
  rw [Finset.sum_eq_single (⟨w.toList, hs0⟩ : S)]
  · simp only [FreeMonoid.ofList_toList, if_true, mul_one]
    rw [ZMod.val_intCast, Int.emod_def, sub_sub_cancel_left, dvd_neg]
    exact dvd_trans (pow_dvd_pow _ (Nat.sub_le _ _)) (by push_cast; exact dvd_mul_right _ _)
  · intro s _ hne
    have : FreeMonoid.ofList s.1 ≠ w := by
      intro h; apply hne; apply Subtype.ext
      show s.1 = w.toList
      rw [← h]; rfl
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

end MagnusFiltration
end PadicSections
