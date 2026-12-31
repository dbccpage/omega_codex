import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ConjugateStabilizers
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ResidueCharacteristic

noncomputable section

namespace PadicSections
namespace G
namespace ReducedActionConjugation

open B

variable {p l n : ℕ} {K L A L' A' : Type} [Field K] [Field L] [Field A] [Algebra (HE.Cl K) L]
  [Algebra L A] [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
  {S : Fin n → HPlace (HE.Cl K) L} {S' : Fin n → HPlace (HR.kF (K := K) p) L'}
  {W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S))}
  (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
  (hr : Function.Surjective r) (hk : ∀ a : W, r a = 0 ↔ W.valuation (a : twT (HE.Cl K) L A l (Set.range S)) < 1)
  (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))
  (hW : W.comap gh.toRingHom = W) (σL : L ≃+* L)

include hW in
theorem mem_gh (a : twT (HE.Cl K) L A l (Set.range S)) : gh a ∈ W ↔ a ∈ W := by
  have : a ∈ W.comap gh.toRingHom ↔ a ∈ W := by rw [hW]
  exact this

include hW in
theorem mem_gh_symm (a : twT (HE.Cl K) L A l (Set.range S)) : gh.symm a ∈ W ↔ a ∈ W := by
  rw [← mem_gh gh hW, RingEquiv.apply_symm_apply]

theorem ph_apply (a : W) (h : gh a ∈ W) :
    ReducedAutomorphismAction.phb r hr hk gh hW (r a) = r ⟨gh a, h⟩ := by
  rw [ReducedAutomorphismAction.phb_apply]; rfl

theorem ph_symm_apply (a : W) (h : gh.symm a ∈ W) :
    (ReducedAutomorphismAction.phb r hr hk gh hW).symm (r a) = r ⟨gh.symm a, h⟩ := by
  rw [ReducedAutomorphismAction.phb_symm_apply]; rfl

variable (hgh : ∀ y : L, gh (algebraMap L _ y) = algebraMap L _ (σL y))

include hgh in
theorem gh_symm_alg (y : L) : gh.symm (algebraMap L _ y) = algebraMap L _ (σL.symm y) := by
  rw [RingEquiv.symm_apply_eq, hgh, RingEquiv.apply_symm_apply]

include hgh in
theorem ph_alg (x : L) (h : algebraMap L _ x ∈ W) :
    ∃ h' : algebraMap L _ (σL x) ∈ W, ReducedAutomorphismAction.phb r hr hk gh hW (r ⟨_, h⟩) = r ⟨_, h'⟩ := by
  have h' : algebraMap L _ (σL x) ∈ W := by rw [← hgh, mem_gh gh hW]; exact h
  refine ⟨h', ?_⟩
  rw [ph_apply r hr hk gh hW _ ((mem_gh gh hW _).mpr h)]
  exact congrArg r (Subtype.ext (hgh x))

include hgh in
theorem ph_symm_alg (x : L) (h : algebraMap L _ x ∈ W) :
    ∃ h' : algebraMap L _ (σL.symm x) ∈ W,
      (ReducedAutomorphismAction.phb r hr hk gh hW).symm (r ⟨_, h⟩) = r ⟨_, h'⟩ := by
  have h' : algebraMap L _ (σL.symm x) ∈ W := by
    rw [← gh_symm_alg gh σL hgh, mem_gh_symm gh hW]; exact h
  refine ⟨h', ?_⟩
  rw [ph_symm_apply r hr hk gh hW _ ((mem_gh_symm gh hW _).mpr h)]
  exact congrArg r (Subtype.ext (gh_symm_alg gh σL hgh x))

theorem conj_compatible_continuousMulEquiv
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S'))
    (hDe : ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (a : twT (HE.Cl K) L A l (Set.range S)),
      σ a ∈ W ↔ a ∈ W)
    (hbe : ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a))
    (σ σ' : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (hc : twIsConj gh σ σ') :
    twIsConj (ReducedAutomorphismAction.phb r hr hk gh hW) (be σ) (be σ') := by
  intro z
  obtain ⟨a, rfl⟩ := hr z
  have hb : gh.symm a ∈ W := (mem_gh_symm gh hW _).mpr a.2
  rw [ph_symm_apply r hr hk gh hW a hb]
  have hσb : σ (gh.symm a) ∈ W := (hDe σ _).mpr hb
  rw [← hbe σ ⟨_, hb⟩ hσb]
  have hgσ : gh (σ (gh.symm a)) ∈ W := (mem_gh gh hW _).mpr hσb
  rw [ph_apply r hr hk gh hW ⟨_, hσb⟩ hgσ]
  rw [← hbe σ' a ((hDe σ' a).mpr a.2)]
  exact congrArg r (Subtype.ext (hc a))

end ReducedActionConjugation
end G
end PadicSections
