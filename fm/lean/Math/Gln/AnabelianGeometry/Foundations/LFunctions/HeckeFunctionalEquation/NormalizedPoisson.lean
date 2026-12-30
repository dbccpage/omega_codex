import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.ClassCharacterSum

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem card_riemannRochFinset₂ [Finite ka] (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D))
    {R : Type} [Field R] (D : B.HDiv ka K) :
    ((riemannRochFinset D).card : R) = (Nat.card ka : R) ^ (Module.finrank ka (B.LSp D) : ℤ) := by
  rw [card_riemannRochFinset (hfd D), Nat.cast_pow, zpow_natCast]

theorem poisson_identity_normalized {l : ℕ} [Fact l.Prime] [Finite ka]
    (hres : ∀ V : B.HPlace ka K, Finite (PlaceResidueField ka K V)) {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) (ψ : AddChar ka (PadicAlgCl l))
    (hψ : ψ ≠ 1) {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* (PadicAlgCl l)ˣ}
    (hch : IsHecke M ch) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) (D' : B.HDiv ka K) :
    HeckeGaussSum₂ ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch) *
                    (∑ a ∈ exactOrderFunctions (HeckeConductorPlaces M ch) (K0 + fD (HeckeConductorPlaces M ch) - D'),
                      (((ch⁻¹) (piE pi (chosenDivisor (ka := ka) a + (K0 + fD (HeckeConductorPlaces M ch) - D'))) :
                        (PadicAlgCl l)ˣ) : PadicAlgCl l)) +
                    (if HeckeConductorPlaces M ch = ∅ then 1 else 0) * ((ch (piE pi D') : (PadicAlgCl l)ˣ) : PadicAlgCl l) =
      (Nat.card ka : PadicAlgCl l) ^ ((K0 + fD (HeckeConductorPlaces M ch) - D').deg + 1 - g) *
        ((∑ b ∈ exactOrderFunctions (HeckeConductorPlaces M ch) D',
          ((ch (piE pi (chosenDivisor (ka := ka) b + D')) : (PadicAlgCl l)ˣ) : PadicAlgCl l)) +
        (if HeckeConductorPlaces M ch = ∅ then 1 else 0) * ((ch (piE pi D') : (PadicAlgCl l)ˣ) : PadicAlgCl l)) := by
  set f := HeckeConductorPlaces M ch with hf
  set D1 := K0 + fD f - D' with hD1
  have h := poisson_identity_exactOrder hres hW hfd ψ hψ hch hpi hu hd (K0 - D')
  have e1 : K0 - D' + fD f = D1 := by rw [hD1]; abel
  have e2 : K0 - (K0 - D') = D' := by abel
  have e3 : D' - fD f = K0 - D1 := by rw [hD1]; abel
  rw [e1, e2, e3] at h
  have hRR := hW.2.2.2.2.2.2.2 D1
  rw [card_riemannRochFinset₂ hfd, card_riemannRochFinset₂ hfd] at h
  set q := (Nat.card ka : PadicAlgCl l) with hq
  have hq0 : q ≠ 0 := by
    rw [hq, Nat.cast_ne_zero]; exact Nat.card_pos.ne'
  have hA : q ^ (Module.finrank ka (B.LSp D1) : ℤ) =
      q ^ (Module.finrank ka (B.LSp (K0 - D1)) : ℤ) * q ^ (D1.deg + 1 - g) := by
    rw [← zpow_add₀ hq0]; congr 1; omega
  rw [hA] at h
  have hB0 : q ^ (Module.finrank ka (B.LSp (K0 - D1)) : ℤ) ≠ 0 := zpow_ne_zero _ hq0
  rw [mul_assoc] at h
  have h2 := mul_left_cancel₀ hB0 h
  set e : PadicAlgCl l := if f = ∅ then 1 else 0 with he
  set χ : PadicAlgCl l := ((ch (piE pi D') : (PadicAlgCl l)ˣ) : PadicAlgCl l) with hχ
  have hA' : ∑ a ∈ exactOrderFunctions f D1, (((ch⁻¹) (piE pi (chosenDivisor (ka := ka) a + D1)) : (PadicAlgCl l)ˣ) :
      PadicAlgCl l) = (∑ a ∈ exactOrderFunctions f D1, (((ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ :
        (PadicAlgCl l)ˣ) : PadicAlgCl l)) *
        ((ch (piE pi (-K0 - fD f)) : (PadicAlgCl l)ˣ) : PadicAlgCl l) * χ := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hp : piE pi (-K0 - fD f) * piE pi D' = (piE pi D1)⁻¹ := by
      rw [← piE_map_add, ← piE_neg, hD1]; congr 1; abel
    rw [hχ, mul_assoc, ← Units.val_mul, ← map_mul, hp, map_inv, MonoidHom.inv_apply,
      piE_map_add, map_mul, ← Units.val_mul, mul_inv]
  have hB' : ∑ b ∈ exactOrderFunctions f D', ((ch (piE pi (chosenDivisor (ka := ka) b + D')) : (PadicAlgCl l)ˣ) :
      PadicAlgCl l) = (∑ b ∈ exactOrderFunctions f D', ((ch (piE pi (chosenDivisor (ka := ka) b)) : (PadicAlgCl l)ˣ) :
        PadicAlgCl l)) * χ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hχ, piE_map_add, map_mul, Units.val_mul]
  rw [hA', hB']
  unfold exactOrderFunctions
  linear_combination χ * h2

end FunctionFieldLFunctionRoots
end G
end PadicSections
