import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.FrobeniusGraphPlace
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Places

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem false_of_frobenius_eq_pow_on_base (hL : IsFunField k L) {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    (hph : twFrob Q ph) (hpow : ∀ b : L, ph (algebraMap L _ b) = algebraMap L _ (b ^ Q)) : False := by
  obtain ⟨t, ht, -⟩ := hL.2.1
  have hQ2 := two_le_frobenius_exponent hph
  have hiter : ∀ m : ℕ, (⇑ph)^[m] (algebraMap L _ t) = algebraMap L _ (t ^ (Q ^ m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, hpow, ← pow_mul, ← pow_succ]
  have hfin := hph.2.2.2.2.1 t
  have hmem : ∀ m : ℕ, (⇑ph)^[m] (algebraMap L (twT k L A l S) t) ∈
      {y | ∃ m, (⇑ph)^[m] (algebraMap L (twT k L A l S) t) = y} := fun m => ⟨m, rfl⟩
  obtain ⟨m, n, hmn, he⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  simp only [hiter] at he
  have he' : t ^ (Q ^ m) = t ^ (Q ^ n) := (algebraMap L (twT k L A l S)).injective he
  apply ht
  refine ⟨Polynomial.X ^ (Q ^ n) - Polynomial.X ^ (Q ^ m), fun h0 => ?_, ?_⟩
  · have h1 : (Polynomial.X ^ (Q ^ n) : Polynomial k) = Polynomial.X ^ (Q ^ m) := sub_eq_zero.1 h0
    have h2 := congrArg Polynomial.natDegree h1
    simp only [Polynomial.natDegree_X_pow] at h2
    have : Q ^ m < Q ^ n := Nat.pow_lt_pow_right (by omega) hmn
    omega
  · simp [he']

variable {F AA : Type} [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]

theorem not_twOverSet_generic_of_over_frobenius_graph (hL : IsFunField k L)
    {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {Q : ℕ} {ph : twT k L A l (∅ : Set (HPlace k L)) ≃+* twT k L A l (∅ : Set (HPlace k L))}
    (hph : twFrob Q ph) {Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (hW : ∀ y, Wx.1.valuation (io y - algebraMap F _ (algebraMap A F
      (((ph.symm y : twT k L A l (∅ : Set (HPlace k L))) : A) ^ Q))) < 1) :
    ¬ twOverSet A F (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) _ Wx.1 := by
  rintro ⟨P, hP, hPW⟩
  rcases hP with ⟨V, hV, -⟩ | hP
  · simp at hV
  have key : ∀ a : L, algebraMap L A a =
      ((ph.symm (algebraMap L _ a) : twT k L A l (∅ : Set (HPlace k L))) : A) ^ Q := by
    intro a
    by_contra hne
    have hb0 : algebraMap L A a -
        ((ph.symm (algebraMap L _ a) : twT k L A l (∅ : Set (HPlace k L))) : A) ^ Q ≠ 0 :=
      sub_ne_zero.2 hne
    set b := algebraMap L A a -
        ((ph.symm (algebraMap L _ a) : twT k L A l (∅ : Set (HPlace k L))) : A) ^ Q with hb
    have e1 : Wx.1.valuation (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
        (algebraMap L F a - algebraMap A F (algebraMap L A a))) < 1 := by
      have h := hP a
      rw [placeComapAut_lt] at h ⊢
      rw [← hPW] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨h1, fun ⟨hne, hinv⟩ => h2 ⟨fun h0 => hne (by rw [h0, map_zero]), ?_⟩⟩
      rw [ValuationSubring.mem_comap, map_inv₀]
      exact hinv
    have e2 := hW (algebraMap L _ a)
    rw [hio] at e2
    have e3 : Wx.1.valuation (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
        (algebraMap A F b)) < 1 := by
      have hx : algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) (algebraMap A F b) =
          (algebraMap F _ (algebraMap L F a) - algebraMap F _ (algebraMap A F
            (((ph.symm (algebraMap L _ a) : twT k L A l (∅ : Set (HPlace k L))) : A) ^ Q))) -
          algebraMap F _ (algebraMap L F a - algebraMap A F (algebraMap L A a)) := by
        simp only [hb, map_sub]; ring
      rw [hx]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt e2 e1)
    rw [placeComapAut_lt] at e3
    apply e3.2
    refine ⟨?_, ?_⟩
    · intro h0
      apply hb0
      have := (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))).injective
        (h0.trans (map_zero _).symm)
      exact (algebraMap A F).injective (this.trans (map_zero _).symm)
    · rw [← map_inv₀, ← map_inv₀]
      exact Wx.2.2 _
  apply false_of_frobenius_eq_pow_on_base hL hph
  intro b
  obtain ⟨y, hy⟩ := hph.2.1 b
  rw [hy]
  congr 1
  apply (algebraMap L A).injective
  rw [key y, ← hy, RingEquiv.symm_apply_apply, map_pow]
  rfl

end

end G
end PadicSections

end
