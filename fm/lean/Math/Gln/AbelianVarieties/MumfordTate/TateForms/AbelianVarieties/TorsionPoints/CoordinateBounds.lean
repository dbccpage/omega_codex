import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.IteratedDerivatives
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.RegularFunctionSize
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.PeriodDeterminant

open Complex Matrix NumberField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}
theorem exists_ringOfIntegers_lift_coeff_le [FiniteDimensional ℚ K] {H : ℝ} (P : MvPolynomial (Fin n) K)
    (hP : ∀ μ, IsSmallAlgebraicInteger H ((P.coeff μ : K) : ℂ)) :
    ∃ Q : MvPolynomial (Fin n) (𝓞 K), Q.map (algebraMap _ K) = P ∧ Q.totalDegree = P.totalDegree ∧
      ∀ μ (φ : K →+* ℂ), ‖φ (Q.coeff μ : K)‖ ≤ H := by
  have hint : ∀ c : K, IsIntegral ℤ (c : ℂ) → IsIntegral ℤ c := fun c hc =>
    (isIntegral_algebraMap_iff (A := K) (B := ℂ)).1 hc
  obtain ⟨Q, hQ⟩ : P ∈ Set.range (MvPolynomial.map (algebraMap (𝓞 K) K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, hint _ (hP μ).1⟩, rfl⟩
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := fun _ _ e => RingOfIntegers.ext e
  refine ⟨Q, hQ, ?_, fun μ φ => ?_⟩
  · rw [← hQ, MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq,
      MvPolynomial.support_map_of_injective _ hinj]
  · have hc : (Q.coeff μ : K) = P.coeff μ := by rw [← hQ, MvPolynomial.coeff_map]
    let j : IntegersAwayFrom₂ K 1 →+* ℂ :=
      { toFun := fun x => φ ⟨x.1, (mem_localizedIntegers_one_iff.1 x.2).1⟩
        map_one' := map_one φ
        map_mul' := fun x y => map_mul φ ⟨x.1, (mem_localizedIntegers_one_iff.1 x.2).1⟩ ⟨y.1, (mem_localizedIntegers_one_iff.1 y.2).1⟩
        map_zero' := map_zero φ
        map_add' := fun x y => map_add φ ⟨x.1, (mem_localizedIntegers_one_iff.1 x.2).1⟩ ⟨y.1, (mem_localizedIntegers_one_iff.1 y.2).1⟩ }
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_extends_integers_hom j
    have e : φ (Q.coeff μ : K) = σ ((P.coeff μ : K) : ℂ) := by
      rw [hc]; exact hσ ⟨((P.coeff μ : K) : ℂ), mem_localizedIntegers_one_iff.2 ⟨(P.coeff μ).2, (hP μ).1⟩⟩
    rw [e]; exact (hP μ).2 σ

theorem mul_add_two_mul_add_le_mul_mul (C u s k : ℕ) : C * (u + 2 * s + k + 1) ≤ C * (k + 2) * (u + s + 1) := by
  have : u + 2 * s + k + 1 ≤ (k + 2) * (u + s + 1) := by nlinarith
  calc C * (u + 2 * s + k + 1) ≤ C * ((k + 2) * (u + s + 1)) := Nat.mul_le_mul_left _ this
    _ = C * (k + 2) * (u + s + 1) := by ring

theorem co_ex (h : Std Φ K l) (δ C₁ C : ℕ) : ∃ C₂ C₃ : ℕ, ∀ N (X : Tow Φ K N) t s (B : X.Frame t s),
    (∀ s (f : X.S), f.1 ∈ RegK Φ K → X.HasIntegralSize s f → ∃ P : Fin δ → MvPolynomial (Fin n) K,
      (∀ τ, (bd Φ ^ (s + C₁) * f.1) τ = ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ)) ∧
      ∀ i, (P i).totalDegree ≤ C * (s + 1) ∧ ∀ μ, IsSmallAlgebraicInteger (2 ^ (C * (s + 1))) ((P i).coeff μ)) →
    ∀ u (F : X.S), X.HasIntegralSize u F → ∀ x : X.G × Fin δ, ∃ P : X.G × Fin δ → MvPolynomial (Fin n) (𝓞 K),
      (∀ τ, bd Φ τ ^ (u + 2 * s + C₂) * B.h.1 τ * F.1 τ * ((B.b x.1).1 τ * Φ.a τ ^ (x.2 : ℕ)) =
        ∑ x', MvPolynomial.aeval (Φ.y τ) ((P x').map (algebraMap _ K)) * ((B.b x'.1).1 τ * Φ.a τ ^ (x'.2 : ℕ))) ∧
      ∀ x', (P x').totalDegree ≤ C₃ * (u + s + 1) ∧ ∀ μ (φ : K →+* ℂ), ‖φ ((P x').coeff μ : 𝓞 K)‖ ≤ 2 ^ (C₃ * (u + s + 1)) := by
  haveI := h.fin
  have haR : (fun τ : Φ.T => Φ.a τ) ∈ RegK Φ K := Subring.subset_closure (Or.inr (by simp))
  obtain ⟨sa, hsa⟩ := sz_int h (isIntegral_algebraMap (x := (⟨_, haR⟩ : RegK Φ K)))
  refine ⟨sa * δ + C₁, C * (sa * δ + 2), ?_⟩
  intro N X t s B H u F hF x
  have hZ := X.isSz h
  let A : X.S := ⟨_, X.le haR⟩
  have hAsz : X.HasIntegralSize sa A := hsa N X _
  let F' : X.S := F * B.b x.1 * A ^ (x.2 : ℕ)
  have hF' : X.HasIntegralSize (u + s + sa * δ) F' :=
    hZ.mono (hZ.mul (hZ.mul hF (Tow.Nice.sz h (B.nice.1 x.1))) (hZ.pow hAsz x.2))
      (Nat.add_le_add_left (Nat.mul_le_mul_left sa x.2.isLt.le) _)
  have hco : ∀ σ', X.HasIntegralSize (u + 2 * s + sa * δ) (B.co F' σ') := fun σ' =>
    hZ.mono (B.sz _ F' σ' hF') (le_of_eq (by ring))
  have hH := fun σ' => H _ (B.co F' σ') (B.mem F' σ') (hco σ')
  choose P hPe hPb using hH
  have hL := fun σ' i => exists_ringOfIntegers_lift_coeff_le (P σ' i) (fun μ => (hPb σ' i).2 μ)
  choose Q hQm hQd hQc using hL
  have hle := mul_add_two_mul_add_le_mul_mul C u s (sa * δ)
  refine ⟨fun x' => Q x'.1 x'.2, fun τ => ?_, fun x' => ⟨?_, fun μ φ => ?_⟩⟩
  · have hsum : B.h.1 τ * (F.1 τ * (B.b x.1).1 τ * Φ.a τ ^ (x.2 : ℕ)) =
        ∑ σ', (B.co F' σ').1 τ * (B.b σ').1 τ := by
      have := congrArg (fun f : X.S => f.1 τ) (B.sum F')
      simpa [F', A, Finset.sum_apply] using this
    rw [Fintype.sum_prod_type]
    simp only [hQm]
    calc bd Φ τ ^ (u + 2 * s + (sa * δ + C₁)) * B.h.1 τ * F.1 τ * ((B.b x.1).1 τ * Φ.a τ ^ (x.2 : ℕ))
        = bd Φ τ ^ (u + 2 * s + sa * δ + C₁) * (B.h.1 τ * (F.1 τ * (B.b x.1).1 τ * Φ.a τ ^ (x.2 : ℕ))) := by
          rw [show u + 2 * s + (sa * δ + C₁) = u + 2 * s + sa * δ + C₁ by ring]; ring
      _ = ∑ σ', (bd Φ ^ (u + 2 * s + sa * δ + C₁) * (B.co F' σ').1) τ * (B.b σ').1 τ := by
          rw [hsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ' _ => ?_
          simp only [Pi.mul_apply, Pi.pow_apply]; ring
      _ = _ := by
          refine Finset.sum_congr rfl fun σ' _ => ?_
          rw [hPe σ' τ, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
  · exact (hQd _ _).le.trans ((hPb _ _).1.trans hle)
  · exact (hQc _ _ μ φ).trans (pow_le_pow_right₀ one_le_two hle)

end MumfordTateTateForms.LU
