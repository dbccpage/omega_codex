import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.Transport
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.PlacesAndStabilisers
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def ModelTowerIso : Prop :=
  ∀ (p l n g : ℕ) (Si : Set ℕ), p.Prime → l.Prime → p ≠ l → (∀ q ∈ Si, q.Prime) → l ∈ Si → p ∉ Si → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π → IsTopologicallyFinitelyGenerated π.ker →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → InertiaInnerOutside π S₀ →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → IsDensePlaceSet p PL →
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L A)
      (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A g S ∧
    ∃ al : sigmaGaloisGroup (kF (K := K) p) L A Si (Set.range S) ≃ₜ* π.ker, IsSigmaMarking π.ker c Si S al ∧
    ∃ ph : sgT (kF (K := K) p) L A Si (Set.range S) ≃+* sgT (kF (K := K) p) L A Si (Set.range S),
      isSigmaFrobenius (p ^ d) ph ∧ ∃ e : E, HE.Fr p (π e) u d ∧ SigmaMarkingIntertwines π.ker Si S ph al e) →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S → ∀ mA : HE.GK K → L ≃+* L, IsBaseCurveSolution (A := A) l π c S mA → CurveSolutionUniqueness.HasModel p L S →
    (∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S)) m) ≤ Cardinal.mk (OpIdx π.ker m)) →
  ∀ (LN AN : Type) [Field LN] [Field AN] [Algebra (HE.Cl K) LN] [Algebra LN AN] (SN : Fin n → HPlace (HE.Cl K) LN),
    IsHyperbolicCurveData (HE.Cl K) LN AN g SN → ∀ mAN : HE.GK K → LN ≃+* LN, IsBaseCurveSolution (A := AN) l π c SN mAN → CurveSolutionUniqueness.HasModel p LN SN →
    (∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) LN AN Si (Set.range SN)) m) ≤ Cardinal.mk (OpIdx π.ker m)) →
  ∃ thL : L ≃+* LN, PreservesConstants (K := K) thL ∧ (∀ i, (SN i).1 = (S i).1.comap thL.symm.toRingHom) ∧
  ∃ Th : sgT (HE.Cl K) L A Si (Set.range S) ≃+* sgT (HE.Cl K) LN AN Si (Set.range SN),
    (∀ y : L, Th (algebraMap L _ y) = algebraMap LN _ (thL y)) ∧
    ∀ (g₁ : HE.GK K) (gh : sgT (HE.Cl K) L A Si (Set.range S) ≃+* sgT (HE.Cl K) L A Si (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ v : sgT (HE.Cl K) LN AN Si (Set.range SN) ≃+* sgT (HE.Cl K) LN AN Si (Set.range SN),
        (∀ (τ : sigmaGaloisGroup (HE.Cl K) LN AN Si (Set.range SN)) x, v (τ x) = τ (v x)) ∧
        ∀ x : LN, v.symm (Th (gh (Th.symm (algebraMap LN _ x)))) = algebraMap LN _ (mAN g₁ x)

theorem exists_sigmaTowerPlace_over {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    {n : ℕ} (Si : Set ℕ) (S : Fin n → HPlace (HE.Cl K) L) (i : Fin n) :
    ∃ W : sigmaTowerPlace (HE.Cl K) L A Si (Set.range S), twOverSet (HE.Cl K) L {S i} _ W.1 := by
  let _ : Algebra (HE.Cl K) (sgT (HE.Cl K) L A Si (Set.range S)) :=
    ((algebraMap L (sgT (HE.Cl K) L A Si (Set.range S))).comp (algebraMap (HE.Cl K) L)).toAlgebra
  have : IsScalarTower (HE.Cl K) L (sgT (HE.Cl K) L A Si (Set.range S)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨P, hP⟩ := exists_place_comap_eq₅ (K := HE.Cl K) (F := L) (F' := sgT (HE.Cl K) L A Si (Set.range S)) (S i)
  exact ⟨⟨P.1, P.2.2, fun c => P.2.1 c⟩, S i, rfl, hP⟩

theorem modelDeckSurjection_of_towerIso (h : ModelTowerIso) : ModelDeckSurjection := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    L A _ _ _ _ S hCv mA hBa hm hcnt LN AN _ _ _ _ SN hCN mAN hBN hmN hcN
  obtain ⟨thL, hk, hS, Th, hTh, hG⟩ := h p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat L A S hCv mA hBa hm hcnt LN AN SN hCN mAN hBN hmN hcN
  have hkS : ∀ x : HE.Cl K, ∃ y : HE.Cl K, thL.symm (algebraMap _ LN x) = algebraMap _ L y := by
    intro x
    obtain ⟨z, hz⟩ := hk.2 x
    exact ⟨z, by rw [← hz, RingEquiv.symm_apply_apply]⟩
  have hTs := galConjMulEquiv_symm thL Th hTh
  refine ⟨(galConjMulEquiv thL Th hTh).toMonoidHom, continuous_galConjMulEquiv thL Th hTh, (galConjMulEquiv thL Th hTh).surjective,
    fun i => exists_sigmaTowerPlace_over Si S i, ?_, ?_⟩
  · intro i W hW
    obtain ⟨h1, h2⟩ := comap_ne_top_and_constants_mem thL.symm Th.symm hTs hkS W.1 W.2.1 W.2.2
    let W' : sigmaTowerPlace (HE.Cl K) LN AN Si (Set.range SN) := ⟨W.1.comap Th.symm.toRingHom, h1, h2⟩
    have hW' : twOverSet (HE.Cl K) LN {SN i} _ W'.1 := by
      obtain ⟨V, hV, hVe⟩ := hW
      rw [Set.mem_singleton_iff] at hV
      subst hV
      refine ⟨SN i, rfl, ?_⟩
      change (W.1.comap Th.symm.toRingHom).comap (algebraMap LN _) = _
      rw [comap_comap_algebraMap_of_semilinear thL.symm Th.symm hTs, hVe, hS i]
    exact ⟨W', hW', map_sigmaPlaceStabilizer_galConjMulEquiv thL Th hTh W W' rfl⟩
  · intro g₁ gh hgh
    obtain ⟨v, hv, hvx⟩ := hG g₁ gh hgh
    let gh' := Th.symm.trans (gh.trans (Th.trans v.symm))
    refine ⟨gh', fun x => hvx x, fun σ σ' hs b => ?_⟩
    have hc := hv (galConjMulEquiv thL Th hTh σ') b
    rw [galConjMulEquiv_apply, galConjMulEquiv_apply] at hc
    simp only [MulEquiv.coe_toMonoidHom, galConjMulEquiv_apply, gh', RingEquiv.trans_apply, RingEquiv.symm_trans_apply,
      RingEquiv.symm_apply_apply, RingEquiv.symm_symm]
    rw [← hs (Th.symm (v b)), ← hc, RingEquiv.symm_apply_apply]

end ProSigmaTower
end G
end PadicSections
