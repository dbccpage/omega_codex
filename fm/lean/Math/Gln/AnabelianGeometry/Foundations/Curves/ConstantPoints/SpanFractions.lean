import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.FactorisationExists

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra k A] [Field F]
  [Algebra A F] [Algebra L F]

theorem exists_pow_mul_mem_span_place [IsAlgClosed k] (hLf : IsFunField k L) (V : HPlace k L) {t : L}
    (ht : IsUnif V t) {y : F} (hy : y ∈ Algebra.adjoin A (Set.range (algebraMap L F))) :
    ∃ N : ℕ, algebraMap L F t ^ N * y ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L)) := by
  classical
  have hcl : (Submonoid.closure (Set.range (algebraMap L F)) : Set F) = Set.range (algebraMap L F) := by
    apply le_antisymm
    · have : Submonoid.closure (Set.range (algebraMap L F)) ≤ (algebraMap L F).rangeS.toSubmonoid :=
        Submonoid.closure_le.2 (fun x hx => by
          obtain ⟨y, rfl⟩ := hx; exact ⟨y, rfl⟩)
      intro x hx
      obtain ⟨y, hy⟩ := this hx
      exact ⟨y, hy⟩
    · exact Submonoid.subset_closure
  have hy' : y ∈ Submodule.span A (Set.range (algebraMap L F)) := by
    have h0 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin A (Set.range (algebraMap L F))) := hy
    rw [Algebra.adjoin_eq_span, hcl] at h0
    exact h0
  clear hy
  obtain ⟨-, -, hD, -⟩ := CBaseT_base k L hLf
  have hv0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    by_cases hb : b = 0
    · exact ⟨0, by rw [hb, map_zero, mul_zero]; exact Submodule.zero_mem _⟩
    obtain ⟨Db, hDb⟩ := hD b hb
    refine ⟨(-(Db V)).toNat, Submodule.subset_span ⟨t ^ (-(Db V)).toNat * b, ?_, by
      rw [map_mul, map_pow]⟩⟩
    show _ ∈ V.1
    rw [← V.1.valuation_le_one_iff, map_mul, map_pow, hDb V t ht, ← zpow_natCast, ← zpow_add₀ hv0]
    have h1 : (0 : ℤ) ≤ ((-(Db V)).toNat : ℤ) + Db V := by
      have := Int.self_le_toNat (-(Db V)); omega
    have := (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hv0) ht.1).2 h1
    rwa [zpow_zero] at this
  | zero => exact ⟨0, by rw [mul_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨Nx, hx⟩ := hx
    obtain ⟨Ny, hy⟩ := hy
    refine ⟨Nx + Ny, ?_⟩
    have e : algebraMap L F t ^ (Nx + Ny) * (x + y) =
        algebraMap L F t ^ Ny * (algebraMap L F t ^ Nx * x) +
          algebraMap L F t ^ Nx * (algebraMap L F t ^ Ny * y) := by ring
    rw [e]
    exact Submodule.add_mem _ (pow_mul_mem_span_image_valuationRing V ht Ny hx) (pow_mul_mem_span_image_valuationRing V ht Nx hy)
  | smul a x _ hx =>
    obtain ⟨N, hx⟩ := hx
    exact ⟨N, by rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx⟩

end G
end PadicSections
