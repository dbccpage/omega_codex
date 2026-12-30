import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.NonemptyTowers
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicLocalResidues
open NumberField

set_option maxHeartbeats 2000000 in
theorem unr {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (h : AutomorphicTensorProduct.IsUnramifiedCMField k) : UnitaryLift.Unr k := by
  refine fun u _ => ?_
  by_contra hn
  push Not at hn
  let c : k ≃ₐ[maximalRealSubfield k] k := IsCMField.complexConj k
  have mem : ∀ b : 𝓞 k, IsCMField.ringOfIntegersComplexConj k b - b ∈ u.asIdeal := fun b => by
    by_contra nm
    exact hn b ((u.valuation_eq_one_iff_notMem (K := k)).2 nm)
  have : Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield k)) u.asIdeal := h u
  have : IsGalois (maximalRealSubfield k) k := inferInstance
  let q : Ideal (𝓞 (maximalRealSubfield k)) := u.asIdeal.under _
  have : u.asIdeal.LiesOver q := ⟨rfl⟩
  have q0 : q ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot _ u.ne_bot
  have e1 : q.ramificationIdxIn (𝓞 k) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx q u.asIdeal (Gal(k/(maximalRealSubfield k)))]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have card := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(k/(maximalRealSubfield k))) q u.asIdeal
  rw [e1, Nat.card_eq_one_iff_unique] at card
  have hc : c ∈ Ideal.inertia (Gal(k/(maximalRealSubfield k))) u.asIdeal := fun b => by
    show c • b - b ∈ u.asIdeal
    convert mem b using 2
    exact Subtype.ext rfl
  have := congrArg Subtype.val (card.1.elim ⟨c, hc⟩ 1)
  exact IsCMField.complexConj_ne_one k this

end ArtinAllFieldsProofs.CyclotomicLocalResidues
