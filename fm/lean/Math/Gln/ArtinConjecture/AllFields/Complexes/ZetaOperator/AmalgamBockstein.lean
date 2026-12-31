import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamFibreDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.BocksteinCap.BocksteinFamilies
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.BocksteinCap.TopClass
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
namespace AmalgamFibre
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  (ch : (p : R) = 0) {u : Fin (r + 1) → Kˣ} {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} (hτ : IsBasis S u σ τ ψ)
include ch hτ

theorem cap_sweep (κ : X.KroneckerData R) {H : Hyp n R X S} (h : H.Ok 1) (red : ∀ i, IsRed R q (H.red (τ i) .univ)) (cap : CyclicPatchedModules.Cap r → Module.End R (H.high 1 .univ).Ch)
    (bock : ∀ i, IsIteratedBockstein R q (H.red (τ (i.getD σ)) .univ) (if i = none then 2 else 1) (cap i)) {η} (hη : CyclicPatchedModules.deg η = r) {a : GA K n × GA K 1} {Γ : Subgroup (grp X S a)} {ζ}
    (hΓ : ∀ g ∈ Γ, g.1.m.2 = 1) (hζ : IsCycles (R := R) X S 1 a Γ (deg K * n + r : ℕ) ζ) :
    ∃ ζ', IsCycles X S 1 a Γ (deg K * n : ℕ) ζ' ∧
      Htpy R (deg K * n : ℕ) ((η.map cap).prod ∘ H.mirrorChainMap 1 a .univ _ ∘ H.sweep 1 a .univ Γ ζ) (H.mirrorChainMap 1 a .univ _ ∘ H.sweep 1 a .univ Γ ζ') ∧
      ∀ j a₁, SubLat S a₁ a.1 → Sys.desc _ (val S (a₁, a.2) κ) (ζ' [j]) = num S a σ τ κ η a₁ (ζ [j]) :=
  BocksteinCap.cap_sweep ⟨p, Fact.out, ch, hτ.pow⟩ hτ.smooth h red bock κ hη hζ

variable (X) in
theorem exists_top (lev : IsLev p S) : ∃ (ω : Fix R q (unitSys X S (univ R (τ σ))).Ch) (T : Finset (GA K 1)), ω ∈ DifferentialGrading.X r ∧ d ω = 0 ∧
    top X S σ τ (ω 0) = 1 ∧ IsUnit (T.card : R) ∧
    IsTop X S (τ σ) (∑ h ∈ T, Fix.map (Sys.map _ _ .plain (· • point (n := 0) X S (univ R (τ σ)) (1, h))) ω) := BocksteinCap.exists_top X ch hτ lev

end ArtinAllFields.Zeta.AmalgamFibre
