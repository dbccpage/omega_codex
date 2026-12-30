import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ConjugateStabilizers
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ResidueCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ConjugationCompatibility
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ActionOnConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate

noncomputable section

namespace PadicSections
namespace G
namespace ActionPreservesCusps

open B

variable {p l n : ℕ} {K L A L' A' : Type} [Field K] [Field L] [Field A] [Algebra (HE.Cl K) L]
  [Algebra L A] [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
  {S : Fin n → HPlace (HE.Cl K) L} {S' : Fin n → HPlace (HR.kF (K := K) p) L'}
  {W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S))}
  (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
  (hr : Function.Surjective r) (hk : ∀ a : W, r a = 0 ↔ W.valuation (a : twT (HE.Cl K) L A l (Set.range S)) < 1)
  (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))
  (hW : W.comap gh.toRingHom = W) (σL : L ≃+* L)

variable (hgh : ∀ y : L, gh (algebraMap L _ y) = algebraMap L _ (σL y))
  (hon : ∀ (x : L) (h : algebraMap L _ x ∈ W), ∃ y : L', r ⟨_, h⟩ = algebraMap L' _ y)
  (honto : ∀ y : L', ∃ (x : L) (h : algebraMap L _ x ∈ W), r ⟨_, h⟩ = algebraMap L' _ y)

include hgh hon honto in
theorem keepsS (hTow : twTowHyp (HR.kF (K := K) p) L' A' l (Set.range S'))
    (hp : p.Prime) (hc : CharP (HE.Cl K) p) (u : ValuationSubring (HE.Cl K))
    (g₁ : HE.GK K) (hσ : ∀ c : HE.Cl K, σL (algebraMap _ L c) = algebraMap _ L (g₁ c))
    (hSi : ∀ i, (S i).1.comap σL.symm.toRingHom = (S i).1)
    (hG1 : ∀ c : HE.Cl K, algebraMap (HE.Cl K) L c ∈ W.comap (algebraMap L _) ↔ c ∈ u)
    (hconst : ∀ (c : HR.kF (K := K) p) (h : algebraMap L _ (algebraMap (HE.Cl K) L c) ∈ W),
      r ⟨_, h⟩ = algebraMap L' _ (algebraMap _ L' c))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S'))
    (hDe : ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (a : twT (HE.Cl K) L A l (Set.range S)),
      σ a ∈ W ↔ a ∈ W)
    (hbe : ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a))
    (hcusp : ∀ (i : Fin n) (Wp : towerPlace (HE.Cl K) L A l (Set.range S)), twOverSet (HE.Cl K) L {S i} _ Wp.1 →
      ∃ Wq : towerPlace (HR.kF (K := K) p) L' A' l (Set.range S'),
        twOverSet (HR.kF (K := K) p) L' {S' i} _ Wq.1 ∧
        (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq) :
    HR.KeepsS l S' (ReducedAutomorphismAction.phb r hr hk gh hW) := by
  have hs := ReducedAutomorphismInvariance.ph_symm_keep r hr hk gh hW σL hgh hon honto
  refine PlaceStabilizerConjugation.keepsS_of S' hTow _
    (fun c => ⟨_, ReducedAutomorphismInvariance.reduced_action_on_constants r hr hk gh hW σL hgh hp hc u g₁ hσ hG1 hconst c⟩)
    (ReducedAutomorphismInvariance.ph_keep r hr hk gh hW σL hgh hon honto) hs (fun i => ?_)
  have hkgh : ∀ c : HE.Cl K, ∃ c' : HE.Cl K, gh (algebraMap L _ (algebraMap (HE.Cl K) L c)) =
      algebraMap L _ (algebraMap (HE.Cl K) L c') := fun c => ⟨g₁ c, by rw [hgh, hσ]⟩
  have hsgh : ∀ x : L, ∃ y : L, gh.symm (algebraMap L _ x) = algebraMap L _ y :=
    fun x => ⟨σL.symm x, ReducedActionConjugation.gh_symm_alg gh σL hgh x⟩
  obtain ⟨Wp, hWp⟩ := exists_towerPlace_comap_eq (A := A) (l := l) (Set.range S) (S i)
  have hx : ∀ x : L, σL x ∈ (S i).1 ↔ x ∈ (S i).1 := by
    intro x
    have := congrArg (fun V : ValuationSubring L => σL x ∈ V) (hSi i)
    simpa [ValuationSubring.mem_comap] using this.symm
  have hWp2 : ((PlaceStabilizerConjugation.comapTowerPlace gh hkgh Wp).1).comap (algebraMap L _) = (S i).1 := by
    ext x
    show gh (algebraMap L _ x) ∈ Wp.1 ↔ _
    rw [hgh, ← hx]
    show σL x ∈ Wp.1.comap (algebraMap L _) ↔ _
    rw [hWp]
  obtain ⟨Wq, hq, hmq⟩ := hcusp i Wp ((PlaceStabilizerConjugation.over_iff _ _).mpr hWp)
  obtain ⟨Wq2, hq2, hmq2⟩ := hcusp i _ ((PlaceStabilizerConjugation.over_iff _ _).mpr hWp2)
  refine ⟨Wq, Wq2, hq, hq2, fun τ => ?_⟩
  have key : be.symm (PlaceStabilizerConjugation.cj _ hs τ) = PlaceStabilizerConjugation.cj gh hsgh (be.symm τ) := by
    rw [ContinuousMulEquiv.symm_apply_eq]
    apply AlgEquiv.ext
    intro x
    have := ReducedActionConjugation.conj_compatible_continuousMulEquiv r hr hk gh hW be hDe hbe (be.symm τ) (PlaceStabilizerConjugation.cj gh hsgh (be.symm τ))
      (fun y => rfl) x
    rw [this, PlaceStabilizerConjugation.towerGaloisConj_apply, ContinuousMulEquiv.apply_symm_apply]
  rw [← hmq2, ← hmq, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
  show be.symm τ ∈ _ ↔ be.symm (PlaceStabilizerConjugation.cj _ hs τ) ∈ _
  rw [key, PlaceStabilizerConjugation.mem_twStab_plc_iff gh hkgh hsgh]

end ActionPreservesCusps
end G
end PadicSections
