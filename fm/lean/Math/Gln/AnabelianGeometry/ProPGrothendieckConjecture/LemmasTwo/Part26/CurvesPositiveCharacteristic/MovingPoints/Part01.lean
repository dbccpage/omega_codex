import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open PowerSeries Matrix
open scoped Classical
theorem contractionStatement_holds : ContractionStatement := by
  intro k I _ _ Φ A d h0 h
  have dv : ∀ (B : Matrix I I k⟦X⟧) (w : I → k⟦X⟧) (c : k⟦X⟧), (∀ i, c ∣ w i) → ∀ i, c ∣ (B *ᵥ w) i := fun B w c o i => Finset.dvd_sum fun j _ => (o j).mul_left _
  obtain ⟨v, v0, v1⟩ : ∃ v : ℕ → I → k⟦X⟧, v 0 = 0 ∧ ∀ n, v (n + 1) = v n + (-A⁻¹.map C) *ᵥ Φ (v n) := ⟨fun n => n.rec 0 fun _ u => u + (-A⁻¹.map C) *ᵥ Φ u, rfl, fun _ => rfl⟩
  have a : ∀ n i, X ∣ v n i ∧ X ^ (n + 1) ∣ Φ (v n) i := fun n => n.rec (fun i => by simpa [v0] using h0 i) fun n o i => by
    have b := dv (-A⁻¹.map C) _ _ fun i => (o i).2
    have c := h _ _ n (fun i => ⟨(o i).1, b i⟩) i
    rw [← v1, mulVec_mulVec, mul_neg, ← Matrix.map_mul, mul_nonsing_inv _ d.isUnit, Matrix.map_one _ (map_zero _) (map_one _), neg_mulVec, one_mulVec] at c
    exact ⟨v1 n ▸ (o i).1.add ((dvd_pow_self _ n.succ_ne_zero).trans (b i)), by simpa using c⟩
  have b : ∀ n i, X ^ (n + 1) ∣ (mk fun j => coeff j (v j i)) - v n i := fun n i => X_pow_dvd_iff.2 fun j l => by
    rw [map_sub, coeff_mk, sub_eq_zero]
    induction n, Nat.le_of_lt_succ l using Nat.le_induction with
    | base => rfl
    | succ n m o => rw [v1, Pi.add_apply, map_add, X_pow_dvd_iff.1 (dv _ _ _ (fun i => (a n i).2) i) j (by omega), add_zero, o (by omega)]
  refine ⟨fun i => mk fun j => coeff j (v j i), fun i => by simpa [v0] using b 0 i, funext fun i => ext fun n => ?_⟩
  have c := (((pow_dvd_pow _ (Nat.le_succ _)).trans (h _ _ n (fun i => ⟨(a n i).1, b n i⟩) i)).add (dv (A.map C) _ _ (b n) i)).add (a n i).2
  rw [sub_add_cancel, sub_add_cancel, show v n + _ = fun i => mk fun j => coeff j (v j i) from funext fun i => add_sub_cancel _ _] at c
  exact X_pow_dvd_iff.1 c n n.lt_succ_self
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
