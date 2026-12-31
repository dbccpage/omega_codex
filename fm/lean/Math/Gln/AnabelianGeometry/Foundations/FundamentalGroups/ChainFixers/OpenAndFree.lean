import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerTowerIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.ProLTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower

noncomputable section

namespace PadicSections
namespace G

open B HR MoebiusChainField ChainFixerTower

def ChainFixerLayerHyp : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a → ∀ i : ChainIndex₂ l a,
    letI := layerConstantAlgebra (ChainFixer l a i)
    twHypS (layerPlaces₂ (ChainFixer l a i)) ∧ (layerPlaces₂ (ChainFixer l a i)).Nonempty

def ChainFixerRankTwoLe : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a → ∀ (i : ChainIndex₂ l a) (d : ℕ)
    (x : Fin d → ChainFixer l a i), CgFreeOn l x → 2 ≤ d

namespace ChainFixerOpen

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

theorem hc_open {k : Type} [Field k] {l n : ℕ} (a : Fin n → Option k) (i : ChainIndex₂ l a) :
    IsOpen (ChainFixer l a i : Set (MarkedLineGaloisGroup l a)) := by
  by_cases hz : i.1.1 ∈ (MarkedLineTower l a : IntermediateField _ _)
  · let E : IntermediateField (RatFunc k) (MarkedLineTower l a) := IntermediateField.adjoin (RatFunc k) {⟨i.1.1, hz⟩}
    have hint : IsIntegral (RatFunc k) (⟨i.1.1, hz⟩ : MarkedLineTower l a) :=
      IntermediateField.isIntegral_iff.2 (Algebra.IsIntegral.isIntegral _)
    have : FiniteDimensional (RatFunc k) E := IntermediateField.adjoin.finiteDimensional hint
    refine Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) ?_ (IntermediateField.fixingSubgroup_isOpen E)
    intro σ hσ hz'
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      (IntermediateField.mem_adjoin_simple_self _ _)
  · have : ChainFixer l a i = ⊤ := by
      ext σ
      simp only [Subgroup.mem_top, iff_true]
      intro hz'
      exact absurd hz' hz
    rw [this]
    exact isOpen_univ

theorem ci {k : Type} [Field k] (p : ℕ) (hp : p.Prime) (hfin : ∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) :
    PadicSections.V.IsAlgebraicOverFiniteField k := by
  intro x
  obtain ⟨m, hm1, hm⟩ := hfin x
  have h1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  refine ⟨Polynomial.X ^ (p ^ m) - Polynomial.X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]; exact_mod_cast h1
  · simp [hm]

end ChainFixerOpen

open ChainFixerOpen in
theorem chainFixerFreeProL_of (hS : ChainFixerLayerHyp) (hD : ChainFixerRankTwoLe) : ChainFixerFreeProL := by
  intro k _ p l n a hy i
  obtain ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩ := hy
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have : Fact l.Prime := ⟨hl⟩
  have hO := hc_open a i
  refine ⟨hO, ?_⟩
  letI := layerConstantAlgebra (ChainFixer l a i)
  letI := layerAmbientAlgebra (ChainFixer l a i)
  have hB : twBase k (RatFunc k) (AlgebraicClosure (RatFunc k)) l := towerBase_ratFunc l hl hl0
  have hL : layerTowerEq (ChainFixer l a i) := fun y =>
    twLayer k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a) hB (ChainFixer l a i) hO y
  let e := LayerTowerGroupIso.layerTowerGroupEquiv (ChainFixer l a i) hB hO hL
  have hB' := twBase_towerLayerField hB (ChainFixer l a i) hO
  obtain ⟨hyp, hne⟩ := hS k p l n a ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩ i
  obtain ⟨-, d, x, hx⟩ := TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds k (towerLayerField (ChainFixer l a i)) (AlgebraicClosure (RatFunc k)) l
    (layerPlaces₂ (ChainFixer l a i)) hk (ci p hp hfin) hB'.2.1 hB'.2.2.1 hB'.2.2.2.1 hl0 hyp hne
  have hfree := FreeProLTransport.freeOn_transp e.symm hx
  exact ⟨d, hD k p l n a ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩ i d _ hfree, _, hfree⟩

end G
end PadicSections
