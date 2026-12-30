import Mathlib

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {F σ : Type} [Field F] {r : ℕ} {I : Ideal (MvPolynomial σ F)} {t : Fin (r + 1) → MvPolynomial σ F}

theorem dep_any [hI : I.IsPrime] (hd : ∀ u : Fin (r + 2) → σ, ∃ Q : MvPolynomial (Fin (r + 2)) F, Q ≠ 0 ∧ rename u Q ∈ I)
    (y : Option (Fin (r + 1)) → MvPolynomial σ F) : ∃ Q : MvPolynomial _ F, Q ≠ 0 ∧ aeval y Q ∈ I := by
  by_contra hn
  let π := Ideal.Quotient.mkₐ F I
  have hπ : ∀ {τ : Type} (z : τ → MvPolynomial σ F) (Q : MvPolynomial τ F), aeval (fun i => π (z i)) Q = π (aeval z Q) :=
    fun z Q => by rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : AlgebraicIndependent F fun i => π (y i) := by
    refine algebraicIndependent_iff.2 fun Q hQ => ?_
    by_contra h0
    rw [hπ] at hQ
    exact hn ⟨Q, h0, Ideal.Quotient.eq_zero_iff_mem.1 hQ⟩
  let s : Set (MvPolynomial σ F ⧸ I) := Set.range fun i => π (X i)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin F s) (MvPolynomial σ F ⧸ I) := ⟨fun x => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective F I x
    have : π f ∈ Algebra.adjoin F s := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨f, (hπ X f).trans (by rw [aeval_X_left_apply])⟩
    exact isAlgebraic_algebraMap (⟨_, this⟩ : Algebra.adjoin F s)⟩
  haveI : FaithfulSMul F (MvPolynomial σ F ⧸ I) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap F (MvPolynomial σ F ⧸ I)).injective
  obtain ⟨b, hb, h2⟩ := exists_isTranscendenceBasis_subset (R := F) s
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (h1.cardinalMk_le_trdeg.trans h2.cardinalMk_eq_trdeg.ge)
  have h3 := h2.1.comp _ (e.injective.comp (_root_.finSuccEquiv (r + 1)).injective)
  choose u hu using fun k : Fin (r + 2) => hb (e (_root_.finSuccEquiv (r + 1) k)).2
  obtain ⟨Q, h0, hQ⟩ := hd u
  refine h0 (algebraicIndependent_iff.1 h3 Q ?_)
  have : (Subtype.val ∘ e ∘ _root_.finSuccEquiv (r + 1)) = fun k => π (X (u k)) := funext fun k => (hu k).symm
  rw [this, hπ]
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  rwa [rename_eq_aeval] at hQ

theorem alg_min [hI : I.IsPrime] (hd : ∀ u : Fin (r + 2) → σ, ∃ Q : MvPolynomial (Fin (r + 2)) F, Q ≠ 0 ∧ rename u Q ∈ I)
    (t : Fin (r + 1) → MvPolynomial σ F) (f : MvPolynomial σ F) : ∃ A : Polynomial (MvPolynomial (Fin (r + 1)) F), A ≠ 0 ∧
      A.eval₂ (aeval (R := F) t).toRingHom f ∈ I ∧ ∀ B : Polynomial _, B.degree < A.degree → B.eval₂ (aeval (R := F) t).toRingHom f ∈ I → B = 0 := by
  obtain ⟨Q, h0, hQ⟩ := dep_any hd fun o => o.elim f t
  have e : ∀ Q : MvPolynomial (Option (Fin (r + 1))) F,
      (optionEquivLeft F _ Q).eval₂ (aeval (R := F) t).toRingHom f = aeval (fun o => o.elim f t) Q := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [optionEquivLeft_C]
    | add p q a b => rw [map_add, map_add, Polynomial.eval₂_add, a, b]
    | mul_X p i a =>
      rw [map_mul, map_mul, Polynomial.eval₂_mul, a]
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  obtain ⟨A, ⟨h1, h2⟩, h3⟩ := Polynomial.degree_lt_wf.has_min {A : Polynomial (MvPolynomial (Fin (r + 1)) F) | A ≠ 0 ∧
    A.eval₂ (aeval (R := F) t).toRingHom f ∈ I} ⟨optionEquivLeft F _ Q, by simpa using h0, by rw [e]; exact hQ⟩
  refine ⟨A, h1, h2, fun B a b => ?_⟩
  by_contra h
  exact h3 B ⟨h, b⟩ a

theorem alg_dvd [hI : I.IsPrime] (hd : ∀ u : Fin (r + 2) → σ, ∃ Q : MvPolynomial (Fin (r + 2)) F, Q ≠ 0 ∧ rename u Q ∈ I)
    (t : Fin (r + 1) → MvPolynomial σ F) {f : MvPolynomial σ F} (hf : f ∉ I) :
    ∃ d : MvPolynomial (Fin (r + 1)) F, d ≠ 0 ∧ ∃ g, g * f + aeval t d ∈ I := by
  obtain ⟨A, h1, h2, h3⟩ := alg_min hd t f
  have e := A.divX_mul_X_add
  rw [← e, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at h2
  refine ⟨A.coeff 0, fun h => ?_, _, h2⟩
  rw [h, map_zero, add_zero] at h2 e
  rw [h3 _ (Polynomial.degree_divX_lt h1) ((hI.mem_or_mem h2).resolve_right hf), zero_mul] at e
  exact h1 e.symm

theorem alg_sep [CharZero F] [hI : I.IsPrime] (hd : ∀ u : Fin (r + 2) → σ, ∃ Q : MvPolynomial (Fin (r + 2)) F, Q ≠ 0 ∧ rename u Q ∈ I)
    (hi : ∀ Q : MvPolynomial (Fin (r + 1)) F, aeval t Q ∈ I → Q = 0) (f : MvPolynomial σ F) :
    ∃ A : Polynomial (MvPolynomial (Fin (r + 1)) F), A.eval₂ (aeval (R := F) t).toRingHom f ∈ I ∧
      A.derivative.eval₂ (aeval (R := F) t).toRingHom f ∉ I := by
  obtain ⟨A, h1, h2, h3⟩ := alg_min hd t f
  refine ⟨A, h2, fun h => ?_⟩
  have e := Polynomial.eq_C_of_derivative_eq_zero (h3 _ (Polynomial.degree_derivative_lt h1) h)
  rw [e, Polynomial.eval₂_C] at h2
  rw [hi _ h2, map_zero] at e
  exact h1 e

end MumfordTateTateForms.LG.LevelRing.E
