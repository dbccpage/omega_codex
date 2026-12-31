import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.SolubleInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.SolubleExtensions.NormalSubgroups

namespace GeneralLinearForms.Proofs₂.SolubleTowerLemma

theorem main : GeneralLinearForms.SolubleTowerLemmas.SolubleExtensionInduction := by
  intro F _ _ 𝒯 h1 hP
  have : ∀ (n : ℕ) (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra F k] [Algebra F K] [Algebra k K]
      [IsScalarTower F k K] [IsGalois k K],
      Module.finrank k K = n → n ≠ 1 → Group.IsSolvable Gal(K/k) → 𝒯 k → 𝒯 K := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro k K _ _ _ _ _ _ _ _ _ hn n1 hs hk
    have h : Nontrivial Gal(K/k) := by
      rcases subsingleton_or_nontrivial Gal(K/k) with h | h
      · exact absurd (by rw [← hn, ← IsGalois.card_aut_eq_finrank]; exact Nat.card_unique) n1
      · exact h
    obtain ⟨N, nN, pN⟩ := GeneralLinearForms.Proofs₂.SolubleNormalSubgroups.ex_norm Gal(K/k)
    let M := IntermediateField.fixedField N
    have : IsGalois k M := IsGalois.of_fixedField_normal_subgroup N
    have e1 := Module.finrank_mul_finrank k M K
    have p0 : 0 < Module.finrank M K := Module.finrank_pos
    have e2 : Module.finrank k M = N.index := Nat.eq_of_mul_eq_mul_right p0 (by
      rw [e1, IntermediateField.finrank_fixedField_eq_card, N.index_mul_card, IsGalois.card_aut_eq_finrank])
    have : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x => rfl
    by_cases c : Module.finrank M K = 1
    · refine hP k K ?_ hk
      rw [← e1, c, mul_one, e2]; exact pN
    refine ih _ ?_ M K rfl c ?_ (hP k M (e2 ▸ pN) hk)
    · have := pN.two_le
      nlinarith
    · exact Group.isSolvable_of_surjective (f := (IntermediateField.subgroupEquivAlgEquiv N).toMonoidHom)
        (IntermediateField.subgroupEquivAlgEquiv N).surjective
  intro K _ _ _ _ hs
  by_cases c : Module.finrank F K = 1
  · exact h1 K c
  · exact this _ F K rfl c hs (h1 F (Module.finrank_self F))

end GeneralLinearForms.Proofs₂.SolubleTowerLemma
