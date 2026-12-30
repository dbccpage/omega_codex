import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism.Derivatives

namespace ArtinSoluble.L.GaugeRigidity
open G Finset MvPolynomial

variable {K P B σ : Type} [Field K] [Fintype P] [DecidableEq P] [DecidableEq B] [Fintype σ] {q q' : B}

variable (q q') in
def Jet (F : (B → K) → K) (l : K × K × K) : Prop := ∃ f : MvPolynomial B K, (∀ s, eval s f = F s) ∧ constantCoeff f = 1 ∧
  constantCoeff (pderiv q f) = l.1 ∧ constantCoeff (pderiv q' f) = l.2.1 ∧
  (q ≠ q' → constantCoeff (pderiv q' (pderiv q f)) = l.1 * l.2.1 + l.2.2)

omit [DecidableEq B] in
theorem Jet.mul {F F' : (B → K) → K} {l l'} : Jet q q' F l → Jet q q' F' l' → Jet q q' (F * F') (l + l') := by
  rintro ⟨f, a1, a2, a3, a4, a5⟩ ⟨f', b1, b2, b3, b4, b5⟩
  exact ⟨f * f', by simp [a1, b1], by simp [a2, b2], by simp [a2, b2, a3, b3, add_comm], by simp [a2, b2, a4, b4, add_comm],
    fun n => by simp [a2, b2, a3, b3, a4, b4, a5 n, b5 n]; ring⟩

theorem jet_ev {a : Finset P → K} (h : a ∅ = 1) (π : P → B) : Jet q q' (fun s => ev a (s ∘ π))
    (∑ w with π w = q, a {w}, ∑ x with π x = q', a {x}, ∑ w with π w = q, ∑ x with π x = q', br a w x) := by
  let f : Finset P → MvPolynomial B K := shift (fun J => C (a J)) fun w => X (π w)
  have c (J) : constantCoeff (f J) = a J := by simp [f, shift, zero_pow_eq]
  have d (q J) (hJ : ∀ j ∈ J, π j ≠ q) : pderiv q (f J) = ∑ w with π w = q, f (insert w J) := by
    refine (Artin.der_shift _ (fun _ => pderiv_C) _ _).trans ?_
    simp only [pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, ← sum_filter]
    exact sum_congr (by ext j; simpa using fun e m => hJ j m e) fun _ _ => rfl
  refine ⟨f ∅, fun s => by simp [f, shift, ev], by rw [c, h], by simp [d, c], by simp [d, c], fun n => ?_⟩
  simp only [d q ∅ (by simp), map_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  rw [d _ _ (by simpa [(mem_filter.1 hw).2])]
  simp [c, br, pair_comm w]

theorem artin_jet [Fintype B] [Infinite K] {a' : Finset P → K} {a : Finset B → K} {b : σ → Finset B → K} {π : P → B} (ha : a ∅ = 1)
    (hb : ∀ i, b i ∅ = 1) (h : ∀ s, ev a' (s ∘ π) = ev a s * ∏ i, ev (b i) s) (q q') :
    ∑ w with π w = q, a' {w} = a {q} + ∑ i, b i {q} ∧
      (q ≠ q' → ∑ w with π w = q, ∑ x with π x = q', br a' w x = br a q q' + ∑ i, br (b i) q q') := by
  have one {a : Finset B → K} (h : a ∅ = 1) : Jet q q' (ev a) (a {q}, a {q'}, br a q q') := by
    simpa [sum_filter] using jet_ev (q := q) (q' := q') h id
  have all (T : Finset σ) : Jet q q' (∏ i ∈ T, ev (b i)) (∑ i ∈ T, (b i {q}, b i {q'}, br (b i) q q')) := by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, by simp⟩
    | cons i T _ ih => rw [prod_cons, sum_cons]; exact (one (hb i)).mul ih
  obtain ⟨f, a1, -, a3, a4, a5⟩ := jet_ev (q := q) (q' := q') (a := a') (by simpa [ev_at_zero, ha, hb] using h 0) π
  obtain ⟨f', b1, -, b3, b4, b5⟩ := (one ha).mul (all univ)
  obtain rfl : f = f' := MvPolynomial.funext fun s => by simp [a1, b1, h]
  refine ⟨by simpa [Prod.fst_sum] using a3.symm.trans b3, fun n => ?_⟩
  have := (a5 n).symm.trans (b5 n)
  rw [← a3, ← a4, ← b3, ← b4] at this
  simpa [Prod.snd_sum] using this

end ArtinSoluble.L.GaugeRigidity
