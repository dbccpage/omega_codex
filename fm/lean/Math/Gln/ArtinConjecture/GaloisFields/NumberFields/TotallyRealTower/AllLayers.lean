import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.DerivedSeries

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_b21

theorem all_layers (hB : LemmaB1_1) (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld) (hT : ∀ l ∈ T, l.Prime)
    (hFs : FiniteDimensional ℚ Fs) (F0 : Fld) (hF0 : FiniteDimensional ℚ F0) (hTR : TotReal F0)
    (Q0 : Finset ℕ) (hQ0 : ∀ q ∈ Q0, q.Prime) (hQT : ∀ q ∈ Q0, q ∉ T) (E : Fld) (hE : FiniteDimensional ℚ E)
    (hEF : Gal E ≤ Gal F0) (hEn : ∀ τ ∈ Gal F0, ∀ g ∈ Gal E, τ * g * τ⁻¹ ∈ Gal E) :
    ∀ j, ∃ m u, IsStepTower p T T' Fs F0 m u ∧ ∀ P : Ideal Zb, P.IsMaximal → (∃ q0 ∈ Q0, (q0 : Zb) ∈ P) →
      DecompositionGroupAt P ⊓ Gal (u m) ≤ Ser F0 E j := by
  intro j
  induction j with
  | zero => exact ⟨0, fun _ => F0, ⟨rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩, fun _ _ _ => inf_le_right⟩
  | succ j ih =>
    obtain ⟨m, u, hu, hle⟩ := ih
    obtain ⟨hfd, htr, htF⟩ := tw_facts hu hF0 hTR m le_rfl
    set A := Ser F0 E j
    set B := Ser F0 E (j + 1)
    have hEi : (Gal E).index ≠ 0 := by
      show E.fixingSubgroup.index ≠ 0
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
      exact Module.finrank_pos.ne'
    have hBi : B.index ≠ 0 := fun h0 => hEi (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le (ser_ge hEF (j + 1))))
    have : B.FiniteIndex := ⟨hBi⟩
    have hrel : ∀ K : Subgroup AbsGaloisRat, B.relIndex K ≠ 0 := fun K =>
      (Subgroup.isFiniteRelIndex_of_finiteIndex (K := K)).relIndex_ne_zero
    have hinv : Inv Q0 A B (u m) (B.relIndex A).factorial := fun P hP hQ =>
      ⟨hle P hP hQ, Nat.dvd_factorial (Nat.pos_of_ne_zero (hrel _))
        (Subgroup.relIndex_le_of_le_right (hle P hP hQ) (hrel _))⟩
    obtain ⟨m', u', hu', hfin⟩ := layer_iter hB p T T' Fs hT hFs F0 Q0 hQ0 hQT A B E hE (ser_ge hEF (j + 1))
      (fun a ha b hb => ser_comm hEF ha hb) (fun τ hτ g => ser_iff hEF hEn (j + 1) hτ g) _ (Nat.factorial_ne_zero _)
      (u m) hfd htr htF hinv
    obtain ⟨U, hU, htop⟩ := tw_concat hu hu'
    exact ⟨m + m', U, hU, fun P hP hQ => by
      rw [htop]
      exact Subgroup.relIndex_eq_one.1 (Nat.dvd_one.1 (hfin P hP hQ).2)⟩

lemma smul_max (σ : AbsGaloisRat) (P : Ideal Zb) [P.IsMaximal] : (σ • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

lemma totReal_iff' (F0 : Fld) [NumberField F0] (h : TotReal F0) : NumberField.IsTotallyReal F0 := by
  refine ⟨fun v => ?_⟩
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  obtain ⟨Φ, hΦ⟩ := CharactersWithLocalConditions.exists_ext F0 v.embedding
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj Φ
  have hcc : RegularReciprocity.St.IsComplexConjugationElement c := ⟨Φ, fun z => by rw [hc]; rfl⟩
  have := hc x
  rw [h c hcc x x.2, hΦ] at this
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact this.symm

end ArtinGaloisProofs.b1_b21
