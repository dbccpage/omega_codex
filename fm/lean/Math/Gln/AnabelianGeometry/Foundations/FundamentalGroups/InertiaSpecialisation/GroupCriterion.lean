import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.Inclusion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Defs

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR MoebiusChainField ChainFixerTower

def TraceStableMemInertiaMulFixer : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a →
    ∀ (i : Fin n) (Wb : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)),
    Over l a (a i) Wb → ∀ (s : MarkedLineGaloisGroup l a) (z : AlgebraicClosure (RatFunc k)) (Sz : Set (Option k)),
    Chain l a z Sz → (∀ x : MarkedLineTower l a,
      (x : AlgebraicClosure (RatFunc k)) ∈ IntermediateField.adjoin (RatFunc k) {z} →
      (s x ∈ Wb.1 ↔ x ∈ Wb.1)) →
    ∃ y ∈ twStab Wb, ∃ h ∈ fx l a z, s = y * h

def InertiaClosedDisjointCommutator : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a →
    ∀ (i : Fin n) (Wb : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)),
    Over l a (a i) Wb → IsClosed (twStab Wb : Set (MarkedLineGaloisGroup l a)) ∧
      twStab Wb ⊓ (commutator (MarkedLineGaloisGroup l a)).topologicalClosure = ⊥

def InertiaTrivialCharacterDecomposition : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a →
    ∀ (i : Fin n) (Wb : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)),
    Over l a (a i) Wb →
    ∀ (j : ChainIndex₂ l a) (b : ℕ) (ch : ChainFixer l a j →* Multiplicative (ZMod (l ^ b))), Continuous ch →
      (∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) ∈ twStab Wb → ch x = 1) →
      ∃ (t : Finset (ChainIndex₂ l a)) (cf : ChainIndex₂ l a → ZMod (l ^ b))
        (chc : ChainIndex₂ l a → (ChainFixer l a j →* Multiplicative (ZMod (l ^ b)))),
        (∀ c ∈ t, ChainFixer l a c ≤ ChainFixer l a j ∧ (∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) ∈ ChainFixer l a c → chc c x = 1) ∧
          ∀ x : ChainFixer l a j, (x : MarkedLineGaloisGroup l a) ∈ twStab Wb → chc c x = 1) ∧
        ∀ x : ChainFixer l a j, Multiplicative.toAdd (ch x) = ∑ c ∈ t, cf c * Multiplicative.toAdd (chc c x)

namespace ChainFixersTrivialIntersection

theorem iInf_eq_bot {k : Type} [Field k] {p l n : ℕ} {a : Fin n → Option k} (hy : NormalisedPointsHypotheses k p l n a)
    (hAI : TowerLeChainFieldNormalised) (hCi : ChainMemTower) : (⨅ j, ChainFixer l a j) = ⊥ := by
  obtain ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩ := hy
  refine le_antisymm (fun σ hσ => ?_) bot_le
  rw [Subgroup.mem_bot]
  have hfix : ∀ z S, Chain l a z S → ∀ hz : z ∈ (MarkedLineTower l a : IntermediateField _ _),
      σ ⟨z, hz⟩ = ⟨z, hz⟩ := fun z S hc hz =>
    (Subgroup.mem_iInf.1 hσ) ⟨(z, S), hc⟩ hz
  let L := (IntermediateField.fixedField (Subgroup.zpowers σ)).map (MarkedLineTower l a).val
  have hle : chF l a ≤ L := by
    unfold chF
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨S, hz⟩
    have hzM := hCi k p l n a ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩ z S hz
    refine ⟨⟨z, hzM⟩, ?_, rfl⟩
    show (⟨z, hzM⟩ : MarkedLineTower l a) ∈ IntermediateField.fixedField (Subgroup.zpowers σ)
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have hst : Subgroup.zpowers σ ≤ MulAction.stabilizer (MarkedLineGaloisGroup l a) (⟨z, hzM⟩ : MarkedLineTower l a) :=
      Subgroup.zpowers_le.mpr (hfix z S hz hzM)
    exact hst hτ
  ext x
  have hx := hle (hAI k p l n a hk hp hch hfin hl hpl hn ha x.2)
  obtain ⟨y, hy, hyx⟩ := hx
  have hyx' : y = x := Subtype.ext hyx
  subst hyx'
  exact congrArg Subtype.val ((IntermediateField.mem_fixedField_iff _ _).1 hy σ (Subgroup.mem_zpowers σ))

end ChainFixersTrivialIntersection

open ChainFixersTrivialIntersection in
theorem chainTraceStableMemInertia_of (hAI : TowerLeChainFieldNormalised) (hCi : ChainMemTower) (hPl : DeckIsProL) (hFz : ChainFixerFreeProL)
    (hG : ProLClosedSubgroupMembership) (hTr : TraceStableMemInertiaMulFixer) (hZc : InertiaClosedDisjointCommutator) (hKz : InertiaTrivialCharacterDecomposition) : ChainTraceStableMemInertia := by
  intro k _ p l n a hk hp hch hfin hl hpl hn ha i Wb hWb s hs
  have hy : NormalisedPointsHypotheses k p l n a := ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩
  have := isGalois_proLTower k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)
  have := (compact_totallyDisconnected_towerGroup k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)).1
  have := (compact_totallyDisconnected_towerGroup k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)).2
  obtain ⟨hZcl, hZcomm⟩ := hZc k p l n a hy i Wb hWb
  have hinv := hG l hl (MarkedLineGaloisGroup l a) (hPl k p l n a hy) (twStab Wb) hZcl hZcomm (ChainIndex₂ l a) (ChainFixer l a)
    (fun j => (hFz k p l n a hy j).1) (iInf_eq_bot hy hAI hCi) s⁻¹
    (fun j => by
      obtain ⟨y, hyZ, h, hh, rfl⟩ := hTr k p l n a hy i Wb hWb s j.1.1 j.1.2 j.2 (hs j.1.1 j.1.2 j.2)
      exact ⟨h⁻¹, (ChainFixer l a j).inv_mem hh, y⁻¹, (twStab Wb).inv_mem hyZ, by rw [mul_inv_rev]⟩)
    (fun j b ch hc hker => hKz k p l n a hy i Wb hWb j b ch hc hker)
  simpa using (twStab Wb).inv_mem hinv

end G
end PadicSections
