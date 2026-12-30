import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
open AmalgamFibre
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S}

theorem theta_sweep (κ : X.KroneckerData R) (h : H.Ok 1) : ∃ u : ℤˣ, ∀ a Γ ζ, IsCycles (R := R) X S 1 a Γ (deg K * n : ℕ) ζ → ∀ la : (Af K)ˣ → R, IsClassFn S la →
    (∀ j a₁, SubLat S a₁ a.1 → Sys.desc _ (val S (a₁, a.2) κ) (ζ [j]) = la (X.cls (part Sᶜ (a₁ / a.1)))) →
    Htpy R 0 (H.theta (kernel κ _ _) ∘ H.mirrorChainMap 1 a .univ _ ∘ H.sweep 1 a .univ Γ ζ)
      (⇑((u : ℤ) • X.zeta S (kernel κ n n) la H.low) ∘ (H.base a Γ).map H.low Prod.fst id) :=
  have : NeZero n := ⟨h.pos⟩
  DualThetaLift.Main.sweep κ h

end ArtinAllFields.Zeta
