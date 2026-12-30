import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.QuadraticRankTwo.Vanishing

set_option autoImplicit false

open scoped NumberField
open IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.b1_rank2

theorem finiteDimensional_sqrtField₂ (a : ℚ) : FiniteDimensional ℚ (ArtinGalois.Data.sqrtF a) := by
  unfold ArtinGalois.Data.sqrtF
  exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

theorem finrank_sqrtField_le_two₂ (a : ℚ) : Module.finrank ℚ (ArtinGalois.Data.sqrtF a) ≤ 2 := by
  have hi : IsIntegral ℚ (ArtinGalois.Data.sq a) := Algebra.IsIntegral.isIntegral _
  unfold ArtinGalois.Data.sqrtF
  rw [IntermediateField.adjoin.finrank hi]
  have hne : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℚ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero two_pos a
  have hroot : Polynomial.aeval (ArtinGalois.Data.sq a) (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℚ) = 0 := by
    have : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ _ a :=
      Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ DworkFamily.St.Qb a) two_pos)
    simp [this]
  have := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ hroot) hne
  rwa [Polynomial.natDegree_X_pow_sub_C] at this


theorem quadraticRankTwo_of_local_units (hoff : UnitsOff) (hat : UnitsAt) : ArtinGalois.BNodes21.Rank2 := by
  unfold ArtinGalois.BNodes21.Rank2
  intro p _ a _ _ l1 l2 l3 a1 c1 a2 c2 a3 c3
  have := finiteDimensional_sqrtField₂ a
  haveI : NumberField (ArtinGalois.Data.sqrtF a) := { to_finiteDimensional := inferInstance }
  obtain ⟨n, w, u, hn, hu1, hu⟩ := hat (ArtinGalois.Data.sqrtF a) p
  have gm : ∀ x, x ∈ DworkFamily.St.Gal (ArtinGalois.Data.sqrtF a) ↔ x ∈ CharactersWithLocalConditions.Gal (ArtinGalois.Data.sqrtF a) := fun x => Iff.rfl
  have gs : (DworkFamily.St.Gal (ArtinGalois.Data.sqrtF a) : Set CharactersWithLocalConditions.G) = (CharactersWithLocalConditions.Gal (ArtinGalois.Data.sqrtF a) : Set CharactersWithLocalConditions.G) := rfl
  let L : Fin 3 → CharactersWithLocalConditions.G → ℚ_[p] := ![l1, l2, l3]
  have La : ∀ i, ∀ x ∈ CharactersWithLocalConditions.Gal (ArtinGalois.Data.sqrtF a), ∀ y ∈ CharactersWithLocalConditions.Gal (ArtinGalois.Data.sqrtF a), L i (x * y) = L i x + L i y := by
    intro i; fin_cases i
    exacts [a1, a2, a3]
  have Lc : ∀ i, ContinuousOn (L i) (CharactersWithLocalConditions.Gal (ArtinGalois.Data.sqrtF a) : Set CharactersWithLocalConditions.G) := by
    intro i; fin_cases i
    exacts [c1, c2, c3]
  let X : Fin 3 → (Fin n → ℚ_[p]) := fun i j => psi (w j) (theta (L i) (La i)) (u j)
  have nli : ¬ LinearIndependent ℚ_[p] X := fun h => by
    have h3 := h.fintype_card_le_finrank
    have := finrank_sqrtField_le_two₂ a
    simp at h3
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 nli
  refine ⟨g 0, g 1, g 2, ?_, ?_⟩
  · fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  · let l : CharactersWithLocalConditions.G → ℚ_[p] := fun x => g 0 * l1 x + g 1 * l2 x + g 2 * l3 x
    have hadd : ∀ x ∈ CharactersWithLocalConditions.Gal (ArtinGalois.Data.sqrtF a), ∀ y ∈ CharactersWithLocalConditions.Gal (ArtinGalois.Data.sqrtF a), l (x * y) = l x + l y := by
      intro x hx y hy
      simp only [l, a1 x hx y hy, a2 x hx y hy, a3 x hx y hy]; ring
    have hc : ContinuousOn l (CharactersWithLocalConditions.Gal (ArtinGalois.Data.sqrtF a) : Set CharactersWithLocalConditions.G) :=
      ((continuousOn_const.mul c1).add (continuousOn_const.mul c2)).add (continuousOn_const.mul c3)
    have h0 : ∀ j, psi (w j) (theta l hadd) (u j) = 0 := by
      intro j
      obtain ⟨g', hg'⟩ := psi_eq (p := p) (w j) (u j) (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (hu1 j))
      have e := congrFun hg j
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, X] at e
      rw [hg' _ _ (Lc 0), hg' _ _ (Lc 1), hg' _ _ (Lc 2)] at e
      rw [hg' l hadd hc]
      simpa [l, L] using e
    intro h hh
    exact vanish hoff hu l hadd hc h0 h hh

end ArtinGaloisProofs.b1_rank2
