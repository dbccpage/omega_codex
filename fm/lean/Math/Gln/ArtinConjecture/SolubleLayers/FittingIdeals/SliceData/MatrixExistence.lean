import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BaseChange.Matrices
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BaseChange.Transpose

namespace ArtinSoluble.R
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D}

theorem Slice.Imports.exists_matrices (hX : X.Imports) {S : Set (Place p)} (hS : D.IsGoodModulus S) :
    ∃ S₀, S ⊆ S₀ ∧ D.IsGoodModulus S₀ ∧ D.CStable S₀ ∧
      ∀ (𝔬 : Type) [CommRing 𝔬] [IsDomain 𝔬] [IsLocalRing 𝔬] [IsAdicComplete (maximalIdeal 𝔬) 𝔬]
        (e : Iwasawa X.Λ (D.T S₀) →+* 𝔬), (p : 𝔬) ≠ 0 →
        (∀ a, IsUnit (e a) ↔ Iwasawa.mapCoeff _ (Ideal.Quotient.mk X.𝔓) a ≠ 0) →
        ∃ M : Matrices X S₀ e, M.lam ≠ -1 := by
  obtain ⟨S₀, _, h1, h2, h3, ⟨M⟩⟩ := hX.matrices S hS
  refine ⟨S₀, h1, h2, h3, fun 𝔬 _ _ _ _ e hp he => ?_⟩
  obtain ⟨F, -, hF, h⟩ := X.exists_𝔬_lift (D.T S₀) hp e he
  exact ((Slice.Ext.refl X).matrices (e' := e) M h2.toIsLevel F hF fun a => by
    rw [h]; exact congrArg e (Iwasawa.mapCoeff_id a)).exists_lam_ne

end ArtinSoluble.R
