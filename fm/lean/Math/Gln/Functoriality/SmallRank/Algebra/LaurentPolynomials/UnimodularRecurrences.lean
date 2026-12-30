import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
section
open Filter Topology
noncomputable section
namespace SchurFunctorLifts
namespace UnimodularRecurrenceVanishing
variable {n : ℕ}

theorem op_comm (r i r' j : Fin n) (b : W n → IntLaurentPolynomialRing n) :
    op r i (op r' j b) = op r' j (op r i b) := by
  funext M
  simp only [op]
  rw [add_right_comm M (er r) (er r')]
  ring

theorem foldr_op (r i r' : Fin n) (a : W n → IntLaurentPolynomialRing n) (l : List (Fin n)) :
    l.foldr (op r') (op r i a) = op r i (l.foldr (op r') a) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, List.foldr_cons, ih, op_comm]

theorem op_le {p : IntLaurentPolynomialRing n → ℝ} (hadd : ∀ f f', p (f + f') ≤ p f + p f') (hneg : ∀ f, p (-f) = p f)
    (hz : ∀ w f, p (laurentMonomial₃ w * f) = p f) (r i : Fin n) (b : W n → IntLaurentPolynomialRing n) (M : W n) :
    p (op r i b M) ≤ p (b (M + er r)) + p (b M) := by
  have h := hadd (b (M + er r)) (-(laurentMonomial₃ (er i) * b M))
  rw [hneg, hz, ← sub_eq_add_neg] at h
  exact h

theorem shift_eq {p : IntLaurentPolynomialRing n → ℝ} (hadd : ∀ f f', p (f + f') ≤ p f + p f') (hneg : ∀ f, p (-f) = p f)
    (hz : ∀ w f, p (laurentMonomial₃ w * f) = p f) (r i : Fin n) (a : W n → IntLaurentPolynomialRing n) (M : W n)
    (h : p (op r i a M) = 0) : p (a (M + er r)) = p (a M) := by
  have h' : p (a (M + er r) - laurentMonomial₃ (er i) * a M) = 0 := h
  have h1 := hadd (a (M + er r) - laurentMonomial₃ (er i) * a M) (laurentMonomial₃ (er i) * a M)
  have h2 := hadd (a (M + er r)) (-(a (M + er r) - laurentMonomial₃ (er i) * a M))
  have e : a (M + er r) + -(a (M + er r) - laurentMonomial₃ (er i) * a M) = laurentMonomial₃ (er i) * a M := by ring
  rw [sub_add_cancel, h', hz] at h1
  rw [hneg, h', e, hz] at h2
  linarith

theorem step {p : IntLaurentPolynomialRing n → ℝ} (hp0 : ∀ f, 0 ≤ p f) (hadd : ∀ f f', p (f + f') ≤ p f + p f')
    (hneg : ∀ f, p (-f) = p f) (hz : ∀ w f, p (laurentMonomial₃ w * f) = p f)
    (L : Fin n → List (Fin n)) (a : W n → IntLaurentPolynomialRing n) (hL : ∀ r M, p ((L r).foldr (op r) a M) = 0)
    (r i : Fin n) (rest : List (Fin n)) (hi : L r = i :: rest) (r' : Fin n) (M : W n) :
    p ((Function.update L r rest r').foldr (op r') (op r i a) M) = 0 := by
  by_cases e : r' = r
  · rw [e, Function.update_self, foldr_op]
    have h := hL r M
    rw [hi, List.foldr_cons] at h
    exact h
  · rw [Function.update_of_ne e, foldr_op]
    have h := op_le hadd hneg hz r i ((L r').foldr (op r') a) M
    rw [hL, hL] at h
    exact le_antisymm (by simpa using h) (hp0 _)

theorem lim_op {p : IntLaurentPolynomialRing n → ℝ} (hp0 : ∀ f, 0 ≤ p f) (hadd : ∀ f f', p (f + f') ≤ p f + p f')
    (hneg : ∀ f, p (-f) = p f) (hz : ∀ w f, p (laurentMonomial₃ w * f) = p f) (a : W n → IntLaurentPolynomialRing n)
    (hlim : Tendsto (fun M => p (a M)) (deep n) (𝓝 0)) (r i : Fin n) :
    Tendsto (fun M => p (op r i a M)) (deep n) (𝓝 0) := by
  have h1 : Tendsto (fun M => p (a (M + er r))) (deep n) (𝓝 0) := hlim.comp (deep_shift (er r))
  have h2 := h1.add hlim
  rw [add_zero] at h2
  exact squeeze_zero (fun _ => hp0 _) (fun M => op_le hadd hneg hz r i a M) h2

theorem const_of_shift {q : W n → ℝ} (h : ∀ r M, q (M + er r) = q M) (w M : W n) :
    q (M + w) = q M := by
  let H : AddSubgroup (W n) :=
    { carrier := {w | ∀ M, q (M + w) = q M}
      zero_mem' := fun M => by simp
      add_mem' := fun {x y} hx hy M => by
        rw [← add_assoc, hy, hx]
      neg_mem' := fun {x} hx M => by
        have := hx (M + -x)
        rw [neg_add_cancel_right] at this
        exact this.symm }
  have hw : w = ∑ r, w r • er r := by
    funext j
    simp [er, Finset.sum_apply, Pi.single_apply]
  have hm : w ∈ H := by
    rw [hw]
    exact sum_mem fun r _ => zsmul_mem (show er r ∈ H from h r) _
  exact hm M

theorem main {p : IntLaurentPolynomialRing n → ℝ} (hp0 : ∀ f, 0 ≤ p f) (hadd : ∀ f f', p (f + f') ≤ p f + p f')
    (hneg : ∀ f, p (-f) = p f) (hz : ∀ w f, p (laurentMonomial₃ w * f) = p f) (s : ℕ) :
    ∀ (L : Fin n → List (Fin n)) (a : W n → IntLaurentPolynomialRing n), ∑ r, (L r).length = s →
      (∀ r M, p ((L r).foldr (op r) a M) = 0) → Tendsto (fun M => p (a M)) (deep n) (𝓝 0) →
      ∀ M, p (a M) = 0 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro L a hs hL hlim
    by_cases h : ∃ r, L r = []
    · obtain ⟨r, hr⟩ := h
      intro M
      have := hL r M
      rwa [hr, List.foldr_nil] at this
    · replace h : ∀ r, L r ≠ [] := fun r hr => h ⟨r, hr⟩
      have inv : ∀ r M, p (a (M + er r)) = p (a M) := by
        intro r M
        obtain ⟨i, rest, hi⟩ := List.exists_cons_of_ne_nil (h r)
        have lt : ∑ r', (Function.update L r rest r').length < s := by
          rw [← hs]
          refine Finset.sum_lt_sum (fun r' _ => ?_) ⟨r, Finset.mem_univ _, ?_⟩
          · by_cases e : r' = r
            · rw [e, Function.update_self, hi]; simp
            · rw [Function.update_of_ne e]
          · rw [Function.update_self, hi]; simp
        exact shift_eq hadd hneg hz r i a M
          (ih _ lt (Function.update L r rest) (op r i a) rfl
            (step hp0 hadd hneg hz L a hL r i rest hi) (lim_op hp0 hadd hneg hz a hlim r i) M)
      intro M
      have hc : ∀ M', p (a M') = p (a M) := fun M' => by
        have := const_of_shift (q := fun M => p (a M)) inv (M' - M) M
        simpa using this
      have h0 : Tendsto (fun _ : W n => p (a M)) (deep n) (𝓝 0) := by
        simpa only [hc] using hlim
      exact tendsto_nhds_unique tendsto_const_nhds h0

end UnimodularRecurrenceVanishing
end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts

theorem unimodularRecurrenceVanishing_holds : UnimodularRecurrenceVanishing₂ := fun _ _ hp0 hadd hneg hz L a hL hlim =>
  UnimodularRecurrenceVanishing.main hp0 hadd hneg hz _ L a rfl hL hlim

end SchurFunctorLifts
end
