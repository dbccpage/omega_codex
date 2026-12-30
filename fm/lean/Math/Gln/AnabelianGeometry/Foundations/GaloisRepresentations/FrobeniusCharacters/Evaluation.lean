import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p : ℕ) (D : Datum K)

def EvaluationClauseAt (i : ℕ) (u : ValuationSubring (Cl K)) : Prop :=
  D.ev i u 1 = 1 ∧
    (∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y) ∧
    (∀ x ∈ D.R i, D.ev i u x ∈ kSet (K := K) p) ∧
    (∀ j, i ≤ j → ∀ x ∈ D.R i, D.ev j u x = D.ev i u x) ∧
    (∀ (g : GK K), ∀ x ∈ D.R i, D.ev i (act g u) (g • x) = g (D.ev i u x))

theorem almostAll_evaluationClauseAt (hE : EvAx p D) (i : ℕ) : AA D (EvaluationClauseAt p D i) := hE.2.2.2.2 i

variable {D}

theorem almostAll_and {P Q : ValuationSubring (Cl K) → Prop} (hP : AA D P) (hQ : AA D Q) :
    AA D (fun u => P u ∧ Q u) := by
  obtain ⟨S, hS, h⟩ := hP
  obtain ⟨T, hT, h'⟩ := hQ
  exact ⟨S ∪ T, hS.union hT, fun u hu hb =>
    ⟨h u hu (fun hm => hb (Or.inl hm)), h' u hu (fun hm => hb (Or.inr hm))⟩⟩

theorem exists_frobenius_mem_coset_open_normal (hD : Den p D) {P : ValuationSubring (Cl K) → Prop} (hP : AA D P)
    (N : Subgroup (GK K)) (hN : IsOpen (N : Set (GK K))) (hNn : N.Normal) (g : GK K) :
    ∃ u ∈ D.PL, P u ∧ ∃ (ph : GK K) (n : ℕ), DegIs p u n ∧ Fr p ph u n ∧ g⁻¹ * ph ∈ N := by
  obtain ⟨S, hS, h⟩ := hP
  obtain ⟨u, hu, hb, ph, n, h1, h2, h3⟩ := hD.2.2 N hN hNn g S hS
  exact ⟨u, hu, h u hu hb, ph, n, h1, h2, h3⟩

variable {p} {i : ℕ} {u : ValuationSubring (Cl K)}

theorem evaluationClauseAt_ev_zero (G : EvaluationClauseAt p D i u) : D.ev i u 0 = 0 := by
  have h := (G.2.1 0 (D.R i).zero_mem 0 (D.R i).zero_mem).1
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem evaluationClauseAt_ev_natCast (G : EvaluationClauseAt p D i u) : ∀ k : ℕ, D.ev i u (k : D.Om) = k
  | 0 => by simpa using evaluationClauseAt_ev_zero G
  | k + 1 => by
    rw [Nat.cast_succ, (G.2.1 _ (natCast_mem (D.R i) _) _ (D.R i).one_mem).1, evaluationClauseAt_ev_natCast G k, G.1,
      Nat.cast_succ]

theorem evaluationClauseAt_ev_pow (G : EvaluationClauseAt p D i u) {x : D.Om} (hx : x ∈ D.R i) :
    ∀ k : ℕ, D.ev i u (x ^ k) = D.ev i u x ^ k
  | 0 => by simpa using G.1
  | k + 1 => by
    rw [pow_succ, (G.2.1 _ ((D.R i).pow_mem hx k) _ hx).2, evaluationClauseAt_ev_pow G hx k, pow_succ]

theorem evaluationClauseAt_ev_sub (G : EvaluationClauseAt p D i u) {x y : D.Om} (hx : x ∈ D.R i) (hy : y ∈ D.R i) :
    D.ev i u (x - y) = D.ev i u x - D.ev i u y := by
  have h := (G.2.1 (x - y) ((D.R i).sub_mem hx hy) y hy).1
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem evaluationClauseAt_ev_ne_zero (G : EvaluationClauseAt p D i u) {x : D.Om} (hx : x ∈ D.R i) (hx' : x⁻¹ ∈ D.R i)
    (h0 : x ≠ 0) : D.ev i u x ≠ 0 := by
  intro h
  have := (G.2.1 x hx x⁻¹ hx').2
  rw [mul_inv_cancel₀ h0, G.1, h, zero_mul] at this
  exact one_ne_zero this

theorem evaluationClauseAt_ev_injOn (G : EvaluationClauseAt p D i u) (F : Subfield D.Om) (hF : ∀ x ∈ F, x ∈ D.R i) :
    Set.InjOn (D.ev i u) F := by
  intro a ha b hb hab
  by_contra hne
  have hs : a - b ∈ F := F.sub_mem ha hb
  have h0 : a - b ≠ 0 := sub_ne_zero.mpr hne
  have := evaluationClauseAt_ev_ne_zero G (hF _ hs) (hF _ (F.inv_mem hs)) h0
  rw [evaluationClauseAt_ev_sub G (hF _ ha) (hF _ hb), hab, sub_self] at this
  exact this rfl

theorem charP_of_evaluation (hp : p.Prime) [CharP (Cl K) p] (hD : Den p D) (hE : EvAx p D) :
    CharP D.Om p := by
  rw [CharP.charP_iff_prime_eq_zero hp]
  by_contra hne
  obtain ⟨j, hj⟩ := hE.2.1 ((p : D.Om)⁻¹)
  obtain ⟨u, -, G, -⟩ := exists_frobenius_mem_coset_open_normal p hD (almostAll_evaluationClauseAt p D hE j) ⊤ isOpen_univ inferInstance 1
  have := (G.2.1 (p : D.Om) (natCast_mem (D.R j) p) _ hj).2
  rw [mul_inv_cancel₀ hne, G.1, evaluationClauseAt_ev_natCast G, CharP.cast_eq_zero, zero_mul] at this
  exact one_ne_zero this

end HE
end G
end PadicSections
