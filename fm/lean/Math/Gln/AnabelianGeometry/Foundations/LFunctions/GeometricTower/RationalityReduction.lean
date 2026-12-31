import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.TraceFormulaReduction

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPowerCocycle

open B CurveTraceFormula

def IsEigenvalueOnDualInvariants {O F : Type} [CommRing O] [Field F] (ι : O →+* F) {G : Type} [Group G] {n : ℕ}
    (ρ : Representation O G (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O)) (γ : F) : Prop :=
  ∃ v : Fin n → F, v ≠ 0 ∧
    (∀ σ : G, ((LinearMap.toMatrix (Pi.basisFun O (Fin n)).dualBasis (Pi.basisFun O (Fin n)).dualBasis
        (ρ σ⁻¹).dualMap).map ι).mulVec v = v) ∧
    ((LinearMap.toMatrix (Pi.basisFun O (Fin n)).dualBasis (Pi.basisFun O (Fin n)).dualBasis
        (Φ.symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap).map ι).mulVec v = γ • v

def CocycleOperatorEigenvalues : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime]
    (S : Set (HPlace k L)) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (n Q : ℕ) (ph : RingAut (twT k L A l S))
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O))
    (F : Type) [Field F] (ι : O →+* F), Function.Injective ι →
    twFrob Q ph →
    (∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ U, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin n → O))) →
    (∀ g g', twIsConj ph g g' → ∀ v, Φ (ρ g v) = ρ g' (Φ v)) →
    Module.Free O (Z1 ρ) → Module.Finite O (Z1 ρ) →
    ∀ T : Z1 ρ →ₗ[O] Z1 ρ, (∀ z g g', twIsConj ph g g' →
      (T z).1 g' = (Φ.symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap (z.1 g)) →
    ∃ A₁ A₂ : Multiset (AlgebraicClosure F),
      (∀ j : ℕ, 1 ≤ j →
        (A₂.map (· ^ j)).sum - (A₁.map (· ^ j)).sum =
          ((algebraMap F (AlgebraicClosure F)).comp ι)
            ((Q : O) ^ j * (LinearMap.trace O _ ((Φ ^ j).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap
              - LinearMap.trace O _ (T ^ j)))) ∧
      ∀ β ∈ A₂, ∃ γ : AlgebraicClosure F, β = (Q : AlgebraicClosure F) * γ ∧
        IsEigenvalueOnDualInvariants ((algebraMap F (AlgebraicClosure F)).comp ι) ρ Φ γ

def FrobeniusPowersCompatible : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (O : Type) [CommRing O] (n Q : ℕ) (ph : RingAut (twT k L A l S))
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O)),
    twFrob Q ph →
    (∀ g g', twIsConj ph g g' → ∀ v, Φ (ρ g v) = ρ g' (Φ v)) →
    ∀ j : ℕ, 1 ≤ j →
      twFrob (Q ^ j) (ph ^ j) ∧
      (∀ g g', twIsConj (ph ^ j) g g' → ∀ v, (Φ ^ j) (ρ g v) = ρ g' ((Φ ^ j) v)) ∧
      ∀ T : Z1 ρ →ₗ[O] Z1 ρ, (∀ z g g', twIsConj ph g g' →
        (T z).1 g' = (Φ.symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap (z.1 g)) →
        ∀ z g g', twIsConj (ph ^ j) g g' →
          ((T ^ j) z).1 g' = ((Φ ^ j).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap (z.1 g)

open EigenvalueRatioUnit in
def GeometricTowerSemidirectMap : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∃ (k L A : Type) (_ : Field k) (_ : Field L) (_ : Algebra k L) (_ : Field A) (_ : Algebra L A)
    (SL : Set (HPlace k L)) (O : Type) (_ : CommRing O) (_ : IsDomain O)
    (_ : IsDiscreteValuationRing O) (_ : Algebra ℤ_[l] O) (_ : Module.Finite ℤ_[l] O)
    (ι : O →+* E) (ph : RingAut (twT k L A l SL))
    (ρ : Representation O (towerGaloisGroup₂ k L A l SL) (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O))
    (π : HPlace k L → ValuationSubring K),
    Function.Injective ι ∧
    IsAlgClosed k ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
    (l : k) ≠ 0 ∧ twHypS SL ∧ SL.Nonempty ∧ twFrob (Nat.card ka) ph ∧
    (∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ k L A l SL), IsOpen (U : Set (towerGaloisGroup₂ k L A l SL)) ∧
      ∀ u ∈ U, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin n → O))) ∧
    (∀ g g', twIsConj ph g g' → ∀ v, Φ (ρ g v) = ρ g' (Φ v)) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ (W : towerPlace k L A l SL) (g : towerGaloisGroup₂ k L A l SL) (x : HPlace k L),
      x ∉ SL → phFix (ph ^ j) x → lies W x → keeps (ph ^ j) g W →
      ι (LinearMap.trace O _ (dualRep ρ g ∘ₗ ((Φ ^ j).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap)) =
        trF R (π x) (j / placeDegreeLog (Nat.card ka) (π x))) ∧
    (∀ j : ℕ, 1 ≤ j → {x : HPlace k L | x ∉ SL ∧ phFix (ph ^ j) x}.Finite →
      {s : ValuationSubring K | s ≠ ⊤ ∧ s ∉ S ∧ placeDegreeLog (Nat.card ka) s ∣ j}.Finite ∧
      ∀ f : ValuationSubring K → E,
        ∑ᶠ x ∈ {x : HPlace k L | x ∉ SL ∧ phFix (ph ^ j) x}, f (π x) =
          ∑ᶠ (s : ValuationSubring K) (_ : s ≠ ⊤ ∧ s ∉ S ∧ placeDegreeLog (Nat.card ka) s ∣ j),
            (placeDegreeLog (Nat.card ka) s : E) * f s) ∧
    ∀ γ : AlgebraicClosure E, IsEigenvalueOnDualInvariants ((algebraMap E (AlgebraicClosure E)).comp ι) ρ Φ γ →
      ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ S → ∀ g, HE.FrobAt g w →
        Polynomial.eval (γ ^ placeDegreeLog (Nat.card ka) (HE.below w))
          ((Matrix.charpoly (R g⁻¹ : Matrix (Fin n) (Fin n) E)).map (algebraMap E (AlgebraicClosure E))) = 0

open EigenvalueRatioUnit in
theorem lFunctionRationalOfTraceFormula_of_powers (hBr : GeometricTowerSemidirectMap) (hLA : CocycleOperatorEigenvalues) (hPow : FrobeniusPowersCompatible) : LFunctionRationalOfTraceFormula := by
  intro hLef _ _ l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hF n R hc hi hl2 S hSf htop h3 hur
  obtain ⟨k, L, A, _, _, _, _, _, SL, O, _, _, _, _, _, ι, ph, ρ, Φ, π, hι, hk, hCI, hFL, hA,
    hAlg, hl, hHyp, hNe, hFr, hker, hcomp, hTr, hCnt, hH0⟩ :=
    hBr l p hp hlp E ka K hF n R hc hi hl2 S hSf htop h3 hur
  have hL1 := hLef k L A l SL O (Fin n → O) (Nat.card ka) ph ρ Φ hk hCI hFL hA hAlg hl hHyp hNe
    hFr hker hcomp
  obtain ⟨T, hT⟩ := hL1.2.2.1
  obtain ⟨A₁, A₂, hps, hA2⟩ := hLA k L A l SL O n (Nat.card ka) ph ρ Φ E ι hι hFr hker hcomp hL1.2.1.1 hL1.2.1.2 T hT
  refine ⟨A₁, A₂, fun j hj => ?_, fun β hβ => ?_⟩
  · obtain ⟨hFrj, hcompj, hTj⟩ := hPow k L A l SL O n _ ph ρ Φ hFr hcomp j hj
    obtain ⟨hfin, -, -, ⟨W, gx, hWg⟩, hsum⟩ := hLef k L A l SL O (Fin n → O) (Nat.card ka ^ j)
      (ph ^ j) ρ (Φ ^ j) hk hCI hFL hA hAlg hl hHyp hNe hFrj hker hcompj
    have hs := hsum (T ^ j) (hTj T hT) W gx hWg
    obtain ⟨hsfin, hcnt⟩ := hCnt j hj hfin
    refine ⟨hsfin, ?_⟩
    have hc2 := hcnt (fun s => trF R s (j / placeDegreeLog (Nat.card ka) s))
    beta_reduce at hc2
    rw [hps j hj, RingHom.comp_apply]
    congr 1
    rw [← hc2, ← Nat.cast_pow, ← hs, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    exact hTr j hj (W x) (gx x) x hx.1 hx.2 (hWg x hx.1 hx.2).1 (hWg x hx.1 hx.2).2
  · obtain ⟨γ, rfl, hγ⟩ := hA2 β hβ
    exact ⟨γ, rfl, fun w hw hb g hg => hH0 γ hγ w hw hb g hg⟩

end FrobeniusPowerCocycle
end G
end PadicSections
