import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.DiagonalizableTraces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.FourierIntegrality.Statements

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
open scoped TensorProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem character_trace_mean_eq_natCast {M : Type} [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    (G : Type) [Group G] [Fintype G] (χ : G → Module.End ℚ_[p] M) (ψ : G → ℂ_[p])
    (hχ : ∀ g h, χ (g * h) = χ h * χ g) (hψ : ∀ g h, ψ (g * h) = ψ g * ψ h) :
    ∃ r : ℕ, ((Fintype.card G : ℂ_[p]))⁻¹ *
      ∑ g, ψ g * algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace ℚ_[p] M (χ g)) = r := by
  classical
  have hk : (Fintype.card G : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let B : G → Module.End ℂ_[p] (ℂ_[p] ⊗[ℚ_[p]] M) := fun g => (χ g).baseChange ℂ_[p]
  let a : G → ℂ_[p] := fun g => (Fintype.card G : ℂ_[p])⁻¹ * ψ g
  let e : Module.End ℂ_[p] (ℂ_[p] ⊗[ℚ_[p]] M) := ∑ g, a g • B g
  have hB : ∀ g h, B g * B h = B (h * g) := by
    intro g h
    simp only [B, hχ]
    rw [LinearMap.baseChange_mul]
  have hterm : ∀ g h, (a g • B g) * (a h • B h) =
      (Fintype.card G : ℂ_[p])⁻¹ • (a (h * g) • B (h * g)) := by
    intro g h
    rw [smul_mul_smul_comm, hB, smul_smul]
    congr 1
    simp only [a, hψ]
    ring
  have hre : ∀ g, ∑ h, a (h * g) • B (h * g) = e := fun g =>
    Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => rfl)
  have he : IsIdempotentElem e := by
    unfold IsIdempotentElem
    calc e * e = ∑ g, ∑ h, (a g • B g) * (a h • B h) := by
          simp only [e, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ _g : G, (Fintype.card G : ℂ_[p])⁻¹ • e := by
          simp only [hterm, ← Finset.smul_sum, hre]
      _ = e := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul,
            mul_inv_cancel₀ hk, one_smul]
  have htr : LinearMap.trace ℂ_[p] _ e = ((Fintype.card G : ℂ_[p]))⁻¹ *
      ∑ g, ψ g * algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace ℚ_[p] M (χ g)) := by
    simp only [e, map_sum, map_smul, B, LinearMap.trace_baseChange, smul_eq_mul, a,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  refine ⟨Module.finrank ℂ_[p] (LinearMap.range e), ?_⟩
  rw [← htr, LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range e he)]

theorem exists_padicInt_eq_of_eigenspace_ne_bot {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (D : Module.End ℚ_[p] M)
    (hD : (⨆ w : ℤ_[p], Module.End.eigenspace D (w : ℚ_[p])) = ⊤) (μ : ℚ_[p])
    (hμ : Module.End.eigenspace D μ ≠ ⊥) : ∃ w : ℤ_[p], (w : ℚ_[p]) = μ := by
  by_contra h
  push Not at h
  apply hμ
  have hind := Module.End.eigenspaces_iSupIndep D μ
  have hle : (⊤ : Submodule ℚ_[p] M) ≤ ⨆ ν, ⨆ (_ : ν ≠ μ), Module.End.eigenspace D ν := by
    rw [← hD]
    exact iSup_le fun w => le_iSup₂_of_le (w : ℚ_[p]) (h w) le_rfl
  exact disjoint_top.mp (hind.mono_right hle)

theorem restrict_mul_eq_mul_restrict {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (X Y : Module.End ℚ_[p] M)
    (q : Submodule ℚ_[p] M) (hX : ∀ v ∈ q, X v ∈ q) (hY : ∀ v ∈ q, Y v ∈ q)
    (hXY : ∀ v ∈ q, (X * Y) v ∈ q) :
    (X * Y).restrict hXY = X.restrict hX * Y.restrict hY := by
  ext v
  simp only [LinearMap.coe_restrict_apply, Module.End.mul_apply]

theorem characterTraceMeanIntegral_holds : characterTraceMeanIntegral p := by
  intro M _ _ _ D m G _ _ χ ψ hD hc hχ hψ
  classical
  obtain ⟨S, hS0, hS⟩ := trace_quadratic_mul_eq_sum_eigenspace p D (iSup_eigenspace_eq_top_of_padicInt p D hD) (m : ℚ_[p])
  have hres : ∀ μ g h, (χ (g * h)).restrict (apply_mem_eigenspace_of_commute p (hc (g * h)) μ) =
      (χ h).restrict (apply_mem_eigenspace_of_commute p (hc h) μ) * (χ g).restrict (apply_mem_eigenspace_of_commute p (hc g) μ) := by
    intro μ g h
    have := restrict_mul_eq_mul_restrict p (χ h) (χ g) _ (apply_mem_eigenspace_of_commute p (hc h) μ) (apply_mem_eigenspace_of_commute p (hc g) μ)
      (hχ g h ▸ apply_mem_eigenspace_of_commute p (hc (g * h)) μ)
    rw [← this]
    congr 1
    exact hχ g h
  have hr : ∀ μ, ∃ r : ℕ, ((Fintype.card G : ℂ_[p]))⁻¹ * ∑ g, ψ g *
      algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace ℚ_[p] _ ((χ g).restrict (apply_mem_eigenspace_of_commute p (hc g) μ))) = r :=
    fun μ => character_trace_mean_eq_natCast p G (fun g => (χ g).restrict (apply_mem_eigenspace_of_commute p (hc g) μ)) ψ (hres μ) hψ
  choose r hr using hr
  have hsum : ((Fintype.card G : ℂ_[p]))⁻¹ * ∑ g, ψ g *
      algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace ℚ_[p] M (D * (D - (m : ℚ_[p]) • 1) * χ g)) =
      ∑ μ ∈ S, algebraMap ℚ_[p] ℂ_[p] (μ * (μ - m)) * (r μ : ℂ_[p]) := by
    simp only [← hr]
    simp only [hS _ (hc _), map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hsum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun μ hμ => ?_
  obtain ⟨w, rfl⟩ := exists_padicInt_eq_of_eigenspace_ne_bot p D hD μ (hS0 μ hμ)
  rw [norm_mul, norm_algebraMap']
  have h1 : ‖((w : ℚ_[p]) * ((w : ℚ_[p]) - (m : ℚ_[p])))‖ ≤ 1 := by
    have : ((w : ℚ_[p]) * ((w : ℚ_[p]) - (m : ℚ_[p]))) = ((w * (w - m) : ℤ_[p]) : ℚ_[p]) := by
      push_cast
      ring
    rw [this]
    exact (w * (w - m)).2
  calc _ ≤ 1 * 1 := mul_le_mul h1 (IsUltrametricDist.norm_natCast_le_one ℂ_[p] _)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end
end AbsoluteGrothendieck.SecondMomentModules
