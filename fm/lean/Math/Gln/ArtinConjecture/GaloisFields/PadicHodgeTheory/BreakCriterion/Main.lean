import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.UnramifiedQuotient
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
open DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.BMid

theorem componentBreakOfUnramifiedOnComponent_holds : ComponentBreakOfUnramifiedOnComponent := by
  intro hB14 hSR hSU hWD hWi hUC p b κ _ k P U U' hAt hκ hpU hpU' hsU hsU' hA j hj i
  obtain ⟨k', le, fd', ρ, ρ', lat, lat', con⟩ := hA
  obtain ⟨-, h, E, R, ρR, I, -, hS, hS', -⟩ := id con
  have cr : ∀ j', Ind j' P → IsCrystallineRep (localGaloisSubgroup j' k' P) (pullbackToLocalGalois j' (AutomorphyLiftingStatement.gen ρ)) := fun j' hj' => hS.2.2 j' hj'
  have cr' : IsCrystallineRep (localGaloisSubgroup j k' P) (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen ρ')) := hS'.2.2 j hj
  have K := fun j' (hj' : Ind j' P) =>
    ArtinGaloisProofs.BreakOnComponent.key hB14 hSR hSU hWD hWi hκ hAt.1 fd' le hpU.1 hsU lat hj' (cr j' hj')
  have K' := ArtinGaloisProofs.BreakOnComponent.key hB14 hSR hSU hWD hWi hκ hAt.1 fd' le hpU'.1 hsU' lat' hj cr'
  have st : ArtinGalois.BEnd.StepAt k' P b κ (AutomorphyLiftingStatement.gen ρ) := fun j' hj' => (K j' hj').1
  rw [(K j hj).2 i, K'.2 i]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, by rwa [← hUC p b κ i k' P ρ ρ' ⟨fd', hAt.2.1, hAt.2.2⟩ hκ h0 h1 con st j hj]⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, by rwa [hUC p b κ i k' P ρ ρ' ⟨fd', hAt.2.1, hAt.2.2⟩ hκ h0 h1 con st j hj]⟩

end ArtinGalois.AutomorphyLiftingGlobalData
