import Gln.AnabelianGeometry.Foundations.LFunctions.PoissonSummation.TwoSides
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.NormalizedPoisson

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem poisson_identity_exactOrderFunctions {l : ℕ} [Fact l.Prime] [Finite ka] {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) (ψ : AddChar ka (EllAdicAlgClosure l)) (hψ : ψ ≠ 1)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hres : ∀ w : B.HPlace ka K, Finite (PlaceResidueField ka K w))
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {f : B.HDiv ka K} (hf0 : f ≠ 0)
    {ch : Ide ka K →* (EllAdicAlgClosure l)ˣ} (hP : PrD f ch) (D : B.HDiv ka K) :
    ((riemannRochFinset (K0 - D - f)).card : EllAdicAlgClosure l) *
        ((∑ a ∈ exactOrderFunctions f.support (D + f), (((ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l)) *
          ∑ᶠ v : (divisorQuotientRing f)ˣ, ((divisorQuotientUnitChar hP.1.1 (fun V => ⟨_, hpi V⟩) ch hP.1.2.2.2)⁻¹ v : EllAdicAlgClosure l) *
            divisorQuotientAddChar hW ψ hpi hP.1.1 v) =
      ((riemannRochFinset (D + f)).card : EllAdicAlgClosure l) *
        ∑ b ∈ exactOrderFunctions f.support (K0 - D), ((ch (piE pi (chosenDivisor (ka := ka) b)) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) := by
  have h := poisson_summation_riemannRochFinset hres hW hfd ψ hψ hpi D hP.1.1
    (fun u => ((((divisorQuotientUnitChar hP.1.1 (fun V => ⟨_, hpi V⟩) ch hP.1.2.2.2) u)⁻¹ : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l))
  rw [Finset.sum_congr rfl fun a ha => poisson_fourier_term_eq_ite hW ψ hpi hres hd hf0 hP D
      (by rw [mem_riemannRochFinset (hfd _), mem_riemannRochSpace_iff_inL₄] at ha; exact ha),
    Finset.sum_congr rfl fun b hb => poisson_indicator_term_eq_ite hpi hd hf0 hP K0 D
      (by rw [mem_riemannRochFinset (hfd _), mem_riemannRochSpace_iff_inL₄] at hb; exact hb)] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter] at h
  unfold exactOrderFunctions
  rw [Finset.sum_mul, h]


theorem divisorQuotientUnitChar_inv {f : B.HDiv ka K} (hf : 0 ≤ f) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    {l : ℕ} [Fact l.Prime] (ch : Ide ka K →* (EllAdicAlgClosure l)ˣ) (hch : ∀ x ∈ UnitIdelesOneModDivisor f, ch x = 1)
    (hch' : ∀ x ∈ UnitIdelesOneModDivisor f, ch⁻¹ x = 1) :
    divisorQuotientUnitChar hf hu ch⁻¹ hch' = (divisorQuotientUnitChar hf hu ch hch)⁻¹ := by
  refine MonoidHom.ext fun r => ?_
  obtain ⟨x, rfl⟩ := unitIdeleReduction_surjective hf r
  rw [divisorQuotientUnitChar_U, MonoidHom.inv_apply, MonoidHom.inv_apply, divisorQuotientUnitChar_U]

theorem gaussSum_mul_sum_exactOrderFunctions {l : ℕ} [Fact l.Prime] [Finite ka] {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om)
    (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D)) (ψ : AddChar ka (EllAdicAlgClosure l)) (hψ : ψ ≠ 1)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hres : ∀ w : B.HPlace ka K, Finite (PlaceResidueField ka K w))
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {f : B.HDiv ka K} (hf0 : f ≠ 0)
    {ch : Ide ka K →* (EllAdicAlgClosure l)ˣ} (hP : PrD f ch) (D' : B.HDiv ka K) :
    GsD ψ om pi K0 ch⁻¹ f * (∑ a ∈ exactOrderFunctions f.support (K0 + f - D'),
        (((ch⁻¹) (piE pi (chosenDivisor (ka := ka) a + (K0 + f - D'))) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l)) =
      (Nat.card ka : EllAdicAlgClosure l) ^ ((K0 + f - D').deg + 1 - g) *
        ∑ b ∈ exactOrderFunctions f.support D', ((ch (piE pi (chosenDivisor (ka := ka) b + D')) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) := by
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  have hf := hP.1.1
  have hch := hP.1.2.2.2
  have hch' : ∀ x ∈ UnitIdelesOneModDivisor f, ch⁻¹ x = 1 := fun x hx => by rw [MonoidHom.inv_apply, hch x hx, inv_one]
  set D1 := K0 + f - D' with hD1
  have h := poisson_identity_exactOrderFunctions hW hfd ψ hψ hpi hres hd hf0 hP (K0 - D')
  have e1 : K0 - D' + f = D1 := by rw [hD1]; abel
  have e2 : K0 - (K0 - D') = D' := by abel
  have e3 : D' - f = K0 - D1 := by rw [hD1]; abel
  rw [e1, e2, e3, card_riemannRochFinset₂ hfd, card_riemannRochFinset₂ hfd] at h
  set q := (Nat.card ka : EllAdicAlgClosure l) with hq
  have hq0 : q ≠ 0 := by rw [hq, Nat.cast_ne_zero]; exact Nat.card_pos.ne'
  have hRR := hW.2.2.2.2.2.2.2 D1
  have hA : q ^ (Module.finrank ka (B.LSp D1) : ℤ) =
      q ^ (Module.finrank ka (B.LSp (K0 - D1)) : ℤ) * q ^ (D1.deg + 1 - g) := by
    rw [← zpow_add₀ hq0]; congr 1; omega
  rw [hA, mul_assoc] at h
  have h2 := mul_left_cancel₀ (zpow_ne_zero _ hq0) h
  have hG := gaussSum_eq_mul_finsum_divisorQuotientRing_units hW ψ hpi hf hres ch⁻¹ hch'
  rw [divisorQuotientUnitChar_inv hf hu ch hch hch'] at hG
  rw [hG]
  set Gm := ∑ᶠ v : (divisorQuotientRing f)ˣ, ((divisorQuotientUnitChar hf hu ch hch)⁻¹ v : EllAdicAlgClosure l) * divisorQuotientAddChar hW ψ hpi hf v with hGm
  have hsA : ∑ a ∈ exactOrderFunctions f.support D1, (((ch⁻¹) (piE pi (chosenDivisor (ka := ka) a + D1)) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) =
      (∑ a ∈ exactOrderFunctions f.support D1, (((ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l)) *
        (((ch (piE pi D1))⁻¹ : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [piE_map_add, MonoidHom.inv_apply, map_mul, mul_inv, Units.val_mul]
  have hsB : ∑ b ∈ exactOrderFunctions f.support D', ((ch (piE pi (chosenDivisor (ka := ka) b + D')) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) =
      (∑ b ∈ exactOrderFunctions f.support D', ((ch (piE pi (chosenDivisor (ka := ka) b)) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l)) *
        ((ch (piE pi D') : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [piE_map_add, map_mul, Units.val_mul]
  have hZ : ch (piE pi D') = (ch (piE pi D1))⁻¹ * (ch (piE pi (-K0 - f)))⁻¹ := by
    have h1 : piE pi (-K0 - f) * piE pi D1 * piE pi D' = 1 := by
      rw [← piE_map_add, ← piE_map_add, ← piE_map_zero pi]
      congr 1; rw [hD1]; abel
    have h3 := congrArg ch h1
    rw [map_mul, map_mul, map_one] at h3
    rw [eq_inv_of_mul_eq_one_right h3, mul_inv_rev]
  rw [hsA, hsB, hZ, MonoidHom.inv_apply]
  simp only [Units.val_mul]
  linear_combination ((((ch (piE pi (-K0 - f)))⁻¹ : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) *
    (((ch (piE pi D1))⁻¹ : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l)) * h2

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
