import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.ResidueMatching
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.TowerIsomorphism

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR

def ReductionsMatchUniformly : Prop :=
  ExistsSpecialisationIsomorphism →
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K]
    (a a' : Fin n → Option (HE.Cl K)), PtNorm a → PtNorm a' → GenusZeroSpecialisation.Fixed a → GenusZeroSpecialisation.Fixed a' →
    ∀ Ps : TowerAutPairGroup l a ≃* TowerAutPairGroup l a', Continuous Ps → Continuous Ps.symm →
    (∀ e, towerPairProj l a' (Ps e) = towerPairProj l a e) →
    (∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
      GenusZeroSpecialisation.Over l a (a i) W →
      ∃ (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a'))
        (f : TowerAutPairGroup l a'), GenusZeroSpecialisation.Over l a' (a' i) W' ∧ towerPairProj l a' f = 1 ∧
        Ps '' GenusZeroSpecialisation.ExtensionInertiaGroup l a W = (fun x => f * x * f⁻¹) '' GenusZeroSpecialisation.ExtensionInertiaGroup l a' W') →
    ∀ (p : ℕ) (u : ValuationSubring (HE.Cl K)), Good p l u a → Good p l u a' →
    ∃ σ : ClosureResidueField u ≃+* ClosureResidueField u, ∀ i, abar u a' i = Option.map σ (abar u a i)

def FrobeniusAtResidueChar : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (u : ValuationSubring (HE.Cl K)),
    u ≠ ⊤ → p.Prime → CharP (ClosureResidueField u) p → ∃ (g : HE.GK K) (N : ℕ), HE.Fr p g u N

def ReducedTowersFrobeniusMatch : Prop :=
  ExistsSpecialisationIsomorphism →
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K]
    (a a' : Fin n → Option (HE.Cl K)), PtNorm a → PtNorm a' → GenusZeroSpecialisation.Fixed a → GenusZeroSpecialisation.Fixed a' →
    ∀ Ps : TowerAutPairGroup l a ≃* TowerAutPairGroup l a', Continuous Ps → Continuous Ps.symm →
    (∀ e, towerPairProj l a' (Ps e) = towerPairProj l a e) →
    (∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
      GenusZeroSpecialisation.Over l a (a i) W →
      ∃ (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a'))
        (f : TowerAutPairGroup l a'), GenusZeroSpecialisation.Over l a' (a' i) W' ∧ towerPairProj l a' f = 1 ∧
        Ps '' GenusZeroSpecialisation.ExtensionInertiaGroup l a W = (fun x => f * x * f⁻¹) '' GenusZeroSpecialisation.ExtensionInertiaGroup l a' W') →
    ∀ (p : ℕ) (u : ValuationSubring (HE.Cl K)), Good p l u a → Good p l u a' →
    ∃ (Q : ℕ) (ph : MarkedLineTower l (abar u a) ≃+* MarkedLineTower l (abar u a)) (ps : MarkedLineTower l (abar u a') ≃+* MarkedLineTower l (abar u a'))
      (al : MarkedLineGaloisGroup l (abar u a) ≃ₜ* MarkedLineGaloisGroup l (abar u a')),
      twMatch (ptS (abar u a)) (ptS (abar u a')) Q ph ps al ∧
      ∀ i : Fin n, ∃ (W : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)))
        (W' : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a'))),
        Over l (abar u a) (abar u a i) W ∧ Over l (abar u a') (abar u a' i) W' ∧
        (twStab W).map al.toMulEquiv.toMonoidHom = twStab W'

def RatFuncAutMovesPoints : Prop :=
  ∀ (k : Type) [Field k] (n : ℕ) (b b' : Fin n → Option k), 3 ≤ n → PtNorm b → PtNorm b' →
    ∀ th : RatFunc k ≃+* RatFunc k,
    (∀ c : k, ∃ c' : k, th (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c') →
    (∀ c' : k, ∃ c : k, th (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c') →
    (∀ i, ∃ V V' : HPlace k (RatFunc k), OverPt (b i) V ∧ OverPt (b' i) V' ∧
      V'.1 = V.1.comap th.symm.toRingHom) →
    ∃ σ : k ≃+* k, ∀ i, b' i = Option.map σ (b i)

namespace ReducedTowerMatch

variable {K : Type} [Field K]

theorem ptNorm_reduction_of_good {p l n : ℕ} (u : ValuationSubring (HE.Cl K)) (a : Fin n → Option (HE.Cl K))
    (ha : PtNorm a) (hg : Good p l u a) : PtNorm (abar u a) := by
  refine ⟨hg.2.2.2.2.2, fun i => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · simp only [abar, (ha.2 i).1 h]
    rw [RationalPointsReduction.redPt_some u 0 u.zero_mem]
    show some (IsLocalRing.residue u 0) = some 0
    rw [map_zero]
  · simp only [abar, (ha.2 i).2.1 h]
    rw [RationalPointsReduction.redPt_some u 1 u.one_mem]
    show some (IsLocalRing.residue u 1) = some 1
    rw [map_one]
  · simp only [abar, (ha.2 i).2.2 h]
    rfl

end ReducedTowerMatch

theorem reductionsMatchAtGoodPlaces_of_S (h : ReductionsMatchUniformly) : ReductionsMatchAtGoodPlaces := by
  intro hS l n hl hn K _ _ a a' ha ha' hf hf' Ps hc hc' hpi hI p u hg hg'
  obtain ⟨σ, hσ⟩ := h hS l n hl hn K a a' ha ha' hf hf' Ps hc hc' hpi hI p u hg hg'
  exact fun i => ⟨σ, hσ i⟩

theorem reductionsMatchUniformly_of (h2 : CurveSolutionUniqueness.InnerFormTowerIsomorphism) (hT : ReducedTowersFrobeniusMatch) (hH : RatFuncAutMovesPoints) : ReductionsMatchUniformly := by
  intro hS l n hl hn K _ _ a a' ha ha' hf hf' Ps hc hc' hpi hI p u hg hg'
  obtain ⟨Q, ph, ps, al, hm, hin⟩ := hT hS l n hl hn K a a' ha ha' hf hf' Ps hc hc' hpi hI p u hg hg'
  have hb := ReducedTowerMatch.ptNorm_reduction_of_good u a ha hg
  have hb' := ReducedTowerMatch.ptNorm_reduction_of_good u a' ha' hg'
  obtain ⟨-, hp, hpl, hch, -, -⟩ := hg
  obtain ⟨Th, th, -, hk1, hk2, -, hpl3⟩ := h2 p l (ClosureResidueField u) (RatFunc (ClosureResidueField u))
    (AlgebraicClosure (RatFunc (ClosureResidueField u))) (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))
    (ptS (abar u a)) (ptS (abar u a')) Q ph ps al hp (Ne.symm hpl) hch hch hm
  refine hH (ClosureResidueField u) n (abar u a) (abar u a') hn hb hb' th hk1 hk2 ?_
  intro i
  obtain ⟨W, W', hW, hW', hst⟩ := hin i
  obtain ⟨V, hV, hWV⟩ := hW
  obtain ⟨V', hV', hWV'⟩ := hW'
  have h3 := hpl3 W W' ⟨V, ⟨i, hV⟩, hWV⟩ hst
  refine ⟨V, V', hV, hV', ?_⟩
  rw [← hWV', h3, hWV]

end G
end PadicSections
