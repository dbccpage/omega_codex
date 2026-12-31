import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TowerLiftsInductions

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldFamilySolubleSteps
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.FieldsTogether GeneralLinearForms.FieldFamilies GeneralLinearForms.WeakTransferTowers

theorem sol (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (h : Module.finrank k K = 1 ∨ (Module.finrank k K).Prime) : Group.IsSolvable Gal(K/k) := by
  have hc : Nat.card Gal(K/k) = Module.finrank k K := IsGalois.card_aut_eq_finrank k K
  have : IsCyclic Gal(K/k) := by
    rcases h with h | h
    · have : Subsingleton Gal(K/k) := (Nat.card_eq_one_iff_unique.1 (hc.trans h)).1
      infer_instance
    · haveI : Fact (Module.finrank k K).Prime := ⟨h⟩
      exact isCyclic_of_prime_card hc
  exact Group.isSolvable_of_comm (fun a b => IsCyclic.isMulCommutative.is_comm.comm a b)

theorem main : SolubleTowerLemmas.SolubleExtensionInduction → WhittakerExponentBound.DegreeOneExtensionIsGalois → ProductsFromTransfers.St_tr → St_base → LiftsInductionsDegreeOne → LiftsInductionsSolubleGalois := by
  intro hT hg htr hb h1 k K _ _ _ _ _ _ hk hs
  obtain ⟨hup, -, hst⟩ := hb.2.1
  refine hT k (fun M _ _ _ => FieldClass.Reach M ∧ StF k M) ?_ ?_ K hs
  · intro M _ _ _ hM
    haveI := hg k M hM
    exact ⟨hup k M (sol k M (Or.inl hM)) hk, h1 k M hM⟩
  · intro M L _ _ _ _ _ _ _ _ _ hp ⟨hM, hS⟩
    exact ⟨hup M L (sol M L (Or.inr hp)) hM, htr k M L hS (hst M L hM hp)⟩

end GeneralLinearForms.Proofs₂.FieldFamilySolubleSteps
