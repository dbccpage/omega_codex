import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ReductionMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace UnitCoefficientShift

theorem sum_lt {l : ℕ} [Fact l.Prime] {ι : Type} {g : ι → ℂ_[l]} {s : ℂ_[l]} (hs : HasSum g s) (hg : ∀ i, ‖g i‖ < 1) : ‖s‖ < 1 := by
  have ht := hs.summable.tendsto_cofinite_zero
  have hev : ∀ᶠ i in cofinite, ‖g i‖ < 1 / 2 := by
    have := (Metric.tendsto_nhds.1 ht) (1 / 2) (by norm_num)
    simpa [dist_zero_right] using this
  have hF : {i | ¬ ‖g i‖ < 1 / 2}.Finite := Filter.eventually_cofinite.1 hev
  obtain ⟨δ, h0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ i, ‖g i‖ ≤ δ := by
    by_cases hne : hF.toFinset.Nonempty
    · obtain ⟨i0, -, hmax⟩ := hF.toFinset.exists_max_image (fun i => ‖g i‖) hne
      refine ⟨max (1 / 2) ‖g i0‖, le_trans (by norm_num) (le_max_left _ _), max_lt (by norm_num) (hg i0), fun i => ?_⟩
      by_cases hi : ‖g i‖ < 1 / 2
      · exact le_trans hi.le (le_max_left _ _)
      · exact le_trans (hmax i (by simpa using hi)) (le_max_right _ _)
    · refine ⟨1 / 2, by norm_num, by norm_num, fun i => ?_⟩
      by_contra hi
      exact hne ⟨i, by simpa using (fun h : ‖g i‖ < 1 / 2 => hi h.le)⟩
  exact lt_of_le_of_lt (LaurentSeriesCauchyProduct.hs_le hs h0 hδ) hδ1

theorem co_c_mul_eq_mul_co₂ {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (s : S) (y : K) (j : Fin (r + 1)) (n : ℤ) :
    L.co (L.c s * y) j n = s * L.co y j n := by
  have h := L.mu (L.c s) y j n
  have h2 : HasSum (fun i : ℤ => L.co (L.c s) j i * L.co y j (n - i)) (s * L.co y j n) := by
    have : (fun i : ℤ => L.co (L.c s) j i * L.co y j (n - i)) = fun i => if i = 0 then s * L.co y j n else 0 := by
      funext i; rw [L.cs]; split_ifs with hi <;> simp [hi]
    rw [this]; exact hasSum_ite_eq 0 _
  exact h.unique h2

theorem co_one {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (n : ℤ) :
    L.co 1 j n = if n = 0 then 1 else 0 := by
  have := L.cs 1 j n
  rwa [map_one] at this

def psi {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (B : Type) [Field B] [Algebra κ B] : b.O →+* B :=
  (algebraMap κ B).comp b.r
end UnitCoefficientShift
end PadicSections.G.LocalCurveModels
