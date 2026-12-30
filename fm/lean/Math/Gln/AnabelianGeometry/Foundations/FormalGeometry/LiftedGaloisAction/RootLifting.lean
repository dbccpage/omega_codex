import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.UnitsFromReduction
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.IntegralClosureStable
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.SimpleRootUniqueness

noncomputable section

namespace PadicSections
namespace G
namespace ActExD

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {om : TeichmullerMapData k p} {q κ : ℕ} {Fs : Finset k} {Fb : Polynomial (Polynomial k)}
  {rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K} {y th : K}

theorem adj_le (hy : rd (yk om q (κ + 1) Fs Fb) = y) (hth : rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a)
    (hrange : Set.range rd = {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K, ∃ m : ℕ,
      z = (o : K) / LinearFactorProduct₃ y Fs ^ m}) :
    ∀ z ∈ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th}, z ∈ Set.range rd := by
  let S : Subalgebra k K := { rd.range with algebraMap_mem' := fun a => ⟨_, ht a⟩ }
  have hle : Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨_, hy⟩
    · have h : (LinearFactorProduct₃ y Fs)⁻¹ ∈ Set.range rd := by
        rw [hrange]
        exact ⟨1, Subalgebra.one_mem _, 1, by rw [pow_one, one_div]⟩
      exact h
    · exact ⟨_, hth⟩
  intro z hz
  exact hle hz

theorem algEquiv_mem_range_reduction (hrange : Set.range rd = {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K,
      ∃ m : ℕ, z = (o : K) / LinearFactorProduct₃ y Fs ^ m})
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (z : K) (hz : z ∈ Set.range rd) :
    de z ∈ Set.range rd := by
  rw [hrange] at hz ⊢
  exact ActExC.algEquiv_mem_integralClosure_div_pow Fs de z hz

theorem unit_at (hMD : MDb k y Fs th Fb) (hy : rd (yk om q (κ + 1) Fs Fb) = y)
    (hth : rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a)
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (hrange : Set.range rd = {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K, ∃ m : ℕ,
      z = (o : K) / LinearFactorProduct₃ y Fs ^ m})
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (x : LevelAdjoinRootRing om q (κ + 1) Fs Fb)
    (hx : rd x = de th) : IsUnit (aeval x (derivative (LevelPolynomialLift om q (κ + 1) Fs Fb))) := by
  obtain ⟨u, hu, hu1⟩ := hMD.2.2.2.2.2.2
  obtain ⟨w, hw⟩ := algEquiv_mem_range_reduction hrange de u (adj_le hy hth ht hrange u hu)
  refine ActExB.isUnit_of_reduction_mul_eq_one hker _ w ?_
  rw [hw, ActExB.reduction_aeval_derivative_eq_eval om q κ Fs Fb rd y hy ht, hx, derivative_map, ← ActExC.algEquiv_eval_map_aeval,
    ← map_mul, hu1, map_one]

theorem root_ex (hMD : MDb k y Fs th Fb) (hy : rd (yk om q (κ + 1) Fs Fb) = y)
    (hth : rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a)
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (hrange : Set.range rd = {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K, ∃ m : ℕ,
      z = (o : K) / LinearFactorProduct₃ y Fs ^ m})
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) :
    ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th := by
  obtain ⟨t0, ht0⟩ := algEquiv_mem_range_reduction hrange de th ⟨_, hth⟩
  have hn : IsNilpotent (aeval t0 (LevelPolynomialLift om q (κ + 1) Fs Fb)) := by
    have := ActExB.isNilpotent_sub_of_reduction_eq hker (aeval t0 (LevelPolynomialLift om q (κ + 1) Fs Fb)) 0 (by
      rw [map_zero, ActExB.reduction_aeval_eq_eval_map om q κ Fs Fb rd y hy ht, ht0, ← ActExC.algEquiv_eval_map_aeval,
        hMD.2.2.2.2.2.1, map_zero])
    simpa using this
  obtain ⟨r, ⟨hr1, hr2⟩, -⟩ :=
    existsUnique_nilpotent_sub_and_aeval_eq_zero hn (unit_at hMD hy hth ht hker hrange de t0 ht0)
  refine ⟨r, hr2, ?_⟩
  have h0 : rd (t0 - r) = 0 := (hr1.map rd).eq_zero
  rw [map_sub, sub_eq_zero] at h0
  rw [← h0, ht0]

theorem root_uniq (hMD : MDb k y Fs th Fb) (hy : rd (yk om q (κ + 1) Fs Fb) = y)
    (hth : rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a)
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (hrange : Set.range rd = {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K, ∃ m : ℕ,
      z = (o : K) / LinearFactorProduct₃ y Fs ^ m})
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (x x' : LevelAdjoinRootRing om q (κ + 1) Fs Fb)
    (hx : aeval x (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0) (hx' : aeval x' (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0)
    (hxd : rd x = de th) (hxx : rd x' = rd x) : x = x' := by
  refine ReductionUniqueRoot.uniq_root (LevelPolynomialLift om q (κ + 1) Fs Fb) (algebraMap _ _) x x' ?_ ?_ ?_
    (ActExB.isNilpotent_sub_of_reduction_eq hker x' x hxx)
  · rw [← aeval_def]; exact hx
  · rw [← aeval_def]; exact hx'
  · rw [← aeval_def]; exact unit_at hMD hy hth ht hker hrange de x hxd

end ActExD
end G
end PadicSections
