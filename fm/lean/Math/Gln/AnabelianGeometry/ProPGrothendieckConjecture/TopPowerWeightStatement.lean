import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupStatement

noncomputable section
namespace ProPGrothendieck
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
  {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] (r : ℕ) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E)
def HasTopPowerWeightAtLeastRank (I : (Ω ≃ₐ[L] Ω) → Prop) : Prop := ∀ N : OpenSubgroup Q, ∃ (O : Subgroup Q) (w : ℕ) (U : OpenSubgroup (Ω ≃ₐ[L] Ω)),
  O ≤ N ∧ IsOpen (O : Set Q) ∧ (O.map j).Normal ∧ O.index * (r - 1) + 1 ≤ 2 * w ∧ ∀ s ∈ U, I s → ∀ c : Q → Q,
    (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) → ActsOnExteriorPowerBy p O (O.index * (r - 1) + 1) c ((cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) ^ w)
end
def PadicSubfieldTopPowerCriterion : Prop := ForallFreeProPExtension fun p _ _ _ _ _ _ _ _ _ _ _ _ r j φ => ∀ ι, Lc p ι → (Ce p j φ ↔ HasTopPowerWeightAtLeastRank p r j φ (IsInducedByPadicInertia₂ p ι))
def SubPadicTopPowerCriterion : Prop := ForallFreeProPExtension fun p _ K _ _ _ _ _ _ _ _ _ _ r j φ => IsSubPadic p K → HasTopPowerWeightAtLeastRank p r j φ (fun _ => True) → Ce p j φ
end ProPGrothendieck
