import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
namespace AmalgamFibre
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  (lev : IsLev p S) (ch : (p : R) = 0) {u : Fin (r + 1) → Kˣ} {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} (hτ : IsBasis S u σ τ ψ)
include lev ch hτ

theorem residue (pos : n ≠ 0) {κ : X.KroneckerData R} {κ' : X.KroneckerData (Cyc R q)} (up : IsUp κ κ') : ∃ c : Rˣ, ∀ (a : GA K n × GA K 1)
    (x w : (cover X S (univ R (τ σ)) a .univ).Ch) (y : ∀ b, (cover X S (univ R (τ σ)) a {endPos n b}).Ch), (∀ b, d (y b) = 0) →
    inc _ _ (y true) - inc _ _ (y false) = per R q 1 • x + d w → toUnits S _ a _ κ' x = 0 → ∀ η, CyclicPatchedModules.deg η = r → ∀ a₁, SubLat S a₁ a.1 →
      num S a σ τ κ η a₁ (red R X S a _ _ x) = c * top X S σ τ (toUnits S _ a _ κ' (y false)) *
        ∑ i, (CyclicPatchedModules.alt (some i :: η) : R) * (ψ i (X.cls (part Sᶜ (a₁ / a.1)))).toAdd.val :=
  have : NeZero q := by obtain ⟨e, rfl⟩ := hτ.pow; infer_instance
  ResidueFormula.main lev ch pos κ' hτ up

end ArtinAllFields.Zeta.AmalgamFibre
