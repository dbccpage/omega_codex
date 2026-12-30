import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.OnlyIfStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.TowerIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.RootsOfUnityStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.ReducedTowerLemmas

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def GenusZeroTowersMatchAtPlace : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n), ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* HE.GK K) (π' : E' →* HE.GK K), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker), GenusZeroNumberField.Keeps π c → GenusZeroNumberField.Keeps π' c' →
  ∀ (ze : ℕ → HE.Cl K), IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), S.Finite → InertiaInnerOutside π S → InertiaInnerOutside π' S →
  GenusZeroFrobeniusCriterion.Out hn π π' c c' →
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ((l : ClosureResidueField u) ≠ 0) →
  ∀ b b' : Fin n → Option (ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l hn π c ze u b → GenusZeroFrobeniusCriterion.FrO l hn π' c' ze u b' →
  ∃ (al : MarkedLineGaloisGroup l b ≃ₜ* π.ker) (al' : MarkedLineGaloisGroup l b' ≃ₜ* π'.ker)
    (Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS b))
    (Wb' : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS b')),
    Over l b (b ⟨0, by omega⟩) Wb ∧ (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (resOr u (ze m)) Wb (al.symm (c ⟨0, by omega⟩))) ∧
    Over l b' (b' ⟨0, by omega⟩) Wb' ∧
    (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (resOr u (ze m)) Wb' (al'.symm (c' ⟨0, by omega⟩))) ∧
    ∃ (p Q : ℕ) (ph : MarkedLineTower l b ≃+* MarkedLineTower l b) (ps : MarkedLineTower l b' ≃+* MarkedLineTower l b') (be : MarkedLineGaloisGroup l b ≃ₜ* MarkedLineGaloisGroup l b'),
      p.Prime ∧ l ≠ p ∧ CharP (ClosureResidueField u) p ∧
      twMatch (ptS b) (ptS b') Q ph ps be ∧
      (∀ i : Fin n, ∃ (W : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS b))
        (W' : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS b')),
        Over l b (b i) W ∧ Over l b' (b' i) W' ∧ (twStab W).map be.toMulEquiv.toMonoidHom = twStab W') ∧
      ∃ d : MarkedLineGaloisGroup l b', be (al.symm (c ⟨0, by omega⟩)) = d * al'.symm (c' ⟨0, by omega⟩) * d⁻¹

def RatFuncAutMatchingMarkedPlaces : Prop :=
  ∀ (k : Type) [Field k] (n : ℕ) (b b' : Fin n → Option k), 3 ≤ n → PtNorm b → PtNorm b' →
    ∀ th : RatFunc k ≃+* RatFunc k,
    (∀ c : k, ∃ c' : k, th (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c') →
    (∀ c' : k, ∃ c : k, th (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c') →
    (∀ i, ∃ V V' : HPlace k (RatFunc k), OverPt (b i) V ∧ OverPt (b' i) V' ∧
      V'.1 = V.1.comap th.symm.toRingHom) →
    ∃ σ : k ≃+* k, th RatFunc.X = RatFunc.X ∧
      (∀ c : k, th (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (σ c)) ∧
      ∀ i, b' i = Option.map σ (b i)

def KummerCanonicalGeneratorConj : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (l n : ℕ), l.Prime → (l : k) ≠ 0 → ∀ (hn : 3 ≤ n)
    (b b' : Fin n → Option k), PtNorm b → PtNorm b' →
  ∀ (Th : MarkedLineTower l b ≃+* MarkedLineTower l b') (th : RatFunc k ≃+* RatFunc k) (σ : k ≃+* k),
    (∀ y : RatFunc k, Th (algebraMap (RatFunc k) _ y) = algebraMap (RatFunc k) _ (th y)) →
    th RatFunc.X = RatFunc.X → (∀ c : k, th (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (σ c)) →
  ∀ z : ℕ → k, twRoots k l z →
  ∀ (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b))
    (W' : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b')) (s : MarkedLineGaloisGroup l b) (s' d : MarkedLineGaloisGroup l b'),
    Over l b (b ⟨0, by omega⟩) W → Over l b' (b' ⟨0, by omega⟩) W' →
    (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m) W s) → (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m) W' s') →
    (∀ x, d (s' (d⁻¹ x)) = Th (s (Th.symm x))) → ∀ m, σ (z m) = z m

end G
end PadicSections

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

theorem fr0OnlyIf_of_cut (hM : GenusZeroTowersMatchAtPlace) (h2 : CurveSolutionUniqueness.InnerFormTowerIsomorphism) (hH : RatFuncAutMatchingMarkedPlaces) (hK : KummerCanonicalGeneratorConj)
    (hR : ResiduesCompatibleRoots) : Fr0OnlyIf := by
  intro l n hl hn K _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' hπ hπs hπ' hπ's c c' hk hk' ze hze S hS hI hI'
    hO u hu huS hl0 b b' hb hb'
  obtain ⟨al, al', Wb, Wb', hWb, hCb, hWb', hCb', p, Q, ph, ps, be, hp, hlp, hch, hm, hin, d, hd⟩ :=
    hM l n hl hn K E E' π π' hπ hπs hπ' hπ's c c' hk hk' ze hze S hS hI hI' hO u hu huS hl0 b b' hb hb'
  obtain ⟨Th, th, hTh, hk1, hk2, hal, hpl3⟩ := h2 p l (ClosureResidueField u) (RatFunc (ClosureResidueField u))
    (AlgebraicClosure (RatFunc (ClosureResidueField u))) (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))
    (ptS b) (ptS b') Q ph ps be hp hlp hch hch hm
  obtain ⟨σ, hX, hc, hbb⟩ := hH (ClosureResidueField u) n b b' hn hb.1 hb'.1 th hk1 hk2 (fun i => by
    obtain ⟨W, W', hW, hW', hst⟩ := hin i
    obtain ⟨V, hV, hWV⟩ := hW
    obtain ⟨V', hV', hWV'⟩ := hW'
    have h3 := hpl3 W W' ⟨V, ⟨i, hV⟩, hWV⟩ hst
    exact ⟨V, V', hV, hV', by rw [← hWV', h3, hWV]⟩)
  have : IsAlgClosed (ClosureResidueField u) := isAlgClosed_residueField_valuationSubring₄ u
  refine ⟨σ, fun m => ?_, hbb⟩
  refine hK (ClosureResidueField u) l n hl hl0 hn b b' hb.1 hb'.1 Th th σ hTh hX hc (fun m => resOr u (ze m))
    (hR K l ze u hl hze hl0) Wb Wb' _ _ d hWb hWb' hCb hCb' (fun x => ?_) m
  rw [← hal, hd]
  rfl

end G
end PadicSections
