import Gln.AutomorphicForms.GeneralLinear.PlacesAndEmbeddings.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.UnramifiedFrobenius

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlacesFrobenius
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Hk GeneralLinearForms.PlacesAndEmbeddings GeneralLinearForms.Proofs₂.HeckeGaloisPlaces

theorem main : Hk.St_gal → RecurrencesAndSeparation.St_em1 → FrobeniusUnramifiedDecompositionGroupCyclic := by
  intro hg he k L _ _ _ _ _ _ N T hT P hP
  have he1 : ed k P = 1 := (he k L N T hT P hP P rfl).1
  have hcardI : Nat.card (P.asIdeal.inertia Gal(L/k)) = ed k P := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/k)) (P.asIdeal.under (𝓞 k)) P.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (P.asIdeal.under (𝓞 k)) P.asIdeal Gal(L/k)]
  have hi : P.asIdeal.inertia Gal(L/k) = ⊥ := by
    rw [← Subgroup.card_eq_one, hcardI, he1]
  obtain ⟨-, σ, hσ, ho⟩ := (hg k L).frob P hi
  refine ⟨σ, ?_, ho⟩
  have hst : σ ∈ MulAction.stabilizer Gal(L/k) P.asIdeal := hσ.mem_stabilizer
  have hcs := card_stab (k := k) P
  rw [he1, one_mul] at hcs
  have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(L/k) P.asIdeal := by
    rwa [Subgroup.zpowers_le]
  have heq : Subgroup.zpowers σ = MulAction.stabilizer Gal(L/k) P.asIdeal :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hcs, Nat.card_zpowers, ho])
  intro τ
  rw [heq, MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    exact congrArg HeightOneSpectrum.asIdeal h
  · intro h
    exact HeightOneSpectrum.ext h

end GeneralLinearForms.Proofs₂.PlacesFrobenius
