import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.PhiModules

open PadicHodge
namespace PerfectRingCohomology.PhiModuleAlgebra
universe u
variable {p : ℕ} [Fact p.Prime]
theorem amax_towerLimit_hypotheses : letI := (zM p).toAlgebra
    (∀ y : AmaxWithCoefficients p ℤ_[p], (p : ℤ_[p]) • y = 0 → y = 0) ∧ IsAdicComplete (Ideal.span {(p : ℤ_[p])}) (AmaxWithCoefficients p ℤ_[p]) := by
  let _ := (zM p).toAlgebra
  refine ⟨fun y h => amax_eq_zero_of_p_mul_eq_zero₃ y (by rwa [Algebra.smul_def, map_natCast] at h), ?_⟩
  rw [← IsAdicComplete.map_algebraMap_iff (S := AmaxWithCoefficients p ℤ_[p]), Ideal.map_span, Set.image_singleton, map_natCast]
  exact isAdicComplete_MA_span_p
theorem box {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {d : ℤ} (h : IsCrystallineWithWeights H ρ (Set.Ici 0))
    (h' : IsCrystallineWithWeights H ρ {i | -(i + -d) ∈ Set.Ici 0}) : IsCrystallineWithWeights H ρ (Set.Icc 0 d) :=
  ⟨h.1, fun γ i hi => ⟨h.2 γ i hi, by have : 0 ≤ -(i + -d) := h'.2 γ i hi; omega⟩⟩
theorem almostFG_iff_of_almostIso {N : Type*} {N' : Type*} [AddCommGroup N] [Module (Ainf p) N] [AddCommGroup N']
    [Module (Ainf p) N'] {f : N →ₗ[Ainf p] N'} (hf : IsAlmostIso p f) (hp : ∀ y : N', (p : Ainf p) • y = 0)
    (ht : ∃ k, ∀ y : N', tm (pb p) ^ k • y = 0) : IsAlmostFinitelyGenerated p (Ainf p) N ↔ IsAlmostFinitelyGenerated p (Ainf p) N' :=
  ⟨serre.quot N N' f fun x hx => (hf x hx).2, serre.sub N N' f hp ht fun x hx => (hf x hx).1⟩
end PerfectRingCohomology.PhiModuleAlgebra
