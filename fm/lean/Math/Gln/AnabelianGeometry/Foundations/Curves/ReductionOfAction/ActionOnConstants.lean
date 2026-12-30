import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ConjugateStabilizers
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ResidueCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.ConjugationCompatibility

noncomputable section

namespace PadicSections
namespace G
namespace ReducedAutomorphismInvariance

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
theorem ph_keep (y : L') : ∃ y' : L', ReducedAutomorphismAction.phb r hr hk gh hW (algebraMap L' _ y) = algebraMap L' _ y' := by
  obtain ⟨x, h, hx⟩ := honto y
  obtain ⟨h', e⟩ := ReducedActionConjugation.ph_alg r hr hk gh hW σL hgh x h
  obtain ⟨y', hy'⟩ := hon _ h'
  exact ⟨y', by rw [← hx, e, hy']⟩

include hgh hon honto in
theorem ph_symm_keep (y : L') :
    ∃ y' : L', (ReducedAutomorphismAction.phb r hr hk gh hW).symm (algebraMap L' _ y) = algebraMap L' _ y' := by
  obtain ⟨x, h, hx⟩ := honto y
  obtain ⟨h', e⟩ := ReducedActionConjugation.ph_symm_alg r hr hk gh hW σL hgh x h
  obtain ⟨y', hy'⟩ := hon _ h'
  exact ⟨y', by rw [← hx, e, hy']⟩

include hgh in
theorem reduced_action_on_constants (hp : p.Prime) (hc : CharP (HE.Cl K) p) (u : ValuationSubring (HE.Cl K))
    (g₁ : HE.GK K) (hσ : ∀ c : HE.Cl K, σL (algebraMap _ L c) = algebraMap _ L (g₁ c))
    (hG1 : ∀ c : HE.Cl K, algebraMap (HE.Cl K) L c ∈ W.comap (algebraMap L _) ↔ c ∈ u)
    (hconst : ∀ (c : HR.kF (K := K) p) (h : algebraMap L _ (algebraMap (HE.Cl K) L c) ∈ W),
      r ⟨_, h⟩ = algebraMap L' _ (algebraMap _ L' c)) (c : HR.kF (K := K) p) :
    ReducedAutomorphismAction.phb r hr hk gh hW (algebraMap L' _ (algebraMap _ L' c)) =
      algebraMap L' _ (algebraMap _ L' (⟨g₁ c, ConstantFieldCharacteristic.galois_apply_mem_constantField₂ g₁ hp hc c⟩ : HR.kF (K := K) p)) := by
  have h : algebraMap L _ (algebraMap (HE.Cl K) L c) ∈ W :=
    (hG1 c).mpr (ConstantFieldCharacteristic.constantField_mem_valuationSubring₂ hp hc u c)
  rw [← hconst c h]
  obtain ⟨h', e⟩ := ReducedActionConjugation.ph_alg r hr hk gh hW σL hgh _ h
  rw [e]
  have h'' : algebraMap L _ (algebraMap (HE.Cl K) L
      ((⟨g₁ c, ConstantFieldCharacteristic.galois_apply_mem_constantField₂ g₁ hp hc c⟩ : HR.kF (K := K) p) : HE.Cl K)) ∈ W := by
    rw [← hσ]; exact h'
  rw [← hconst _ h'']
  exact congrArg r (Subtype.ext (by simp only [hσ]))

end ReducedAutomorphismInvariance
end G
end PadicSections
