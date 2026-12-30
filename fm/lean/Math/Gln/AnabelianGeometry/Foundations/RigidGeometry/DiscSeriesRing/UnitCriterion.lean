import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.UnitSeries
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.SubringSeries
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscSeriesRing.MaximalNormIndex
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem unit_of_ne_zero_on_every_disc : NonvanishingSeriesIsUnit := by
  intro l f r _ k ρ R _ P S x hx hne
  obtain ⟨r0, hr0, hr1, hgap⟩ := exists_norm_bound_lt_one k
  have hk : ∀ j n, S.C.co x j n ∈ k.1 := fun j n => (mem_coeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k)).1 hx j n
  have hmx : ∀ j, ∃ N, S.C.co x j N ≠ 0 ∧ (∀ i, ‖S.C.co x j i‖ ≤ ‖S.C.co x j N‖) ∧
      ∀ i < N, ‖S.C.co x j i‖ < ‖S.C.co x j N‖ := by
    intro j
    obtain ⟨_, ht⟩ := (S.C.rg (S.C.co x)).1 ⟨x, rfl⟩
    exact exists_least_index_max_norm k _ (hk j) ⟨‖x‖, norm_co_le_norm S.C.toLr x j⟩ (ht j) (hne j)
  choose N hN0 hNm hNl using hmx
  let c : Fin (r + 1) → ℂ_[l] := fun j => S.C.co x j (N j)
  let fd : LaurentCoefficientFamily r ℂ_[l] := fun j i => if i = 0 then (c j)⁻¹ else 0
  have hfb : ∃ M : ℝ, ∀ j i, ‖fd j i‖ ≤ M := ⟨∑ j, ‖(c j)⁻¹‖, fun j i => by
    by_cases hi : i = 0
    · simp only [fd, if_pos hi]
      exact Finset.single_le_sum (f := fun j => ‖(c j)⁻¹‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)
    · simp only [fd, if_neg hi, norm_zero]
      exact Finset.sum_nonneg fun j _ => norm_nonneg _⟩
  have hfd : S.C.co (S.C.of fd) = fd :=
    co_of_eq_of_bounded_of_tendsto S.C.toLr hfb fun j => tendsto_atBot_zero_of_eq_zero_below (fd j) 0 fun i hi => if_neg (by omega)
  set d := S.C.of fd with hd_def
  have hd : d ∈ RationalSeriesSubring₂ S := (mem_coeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k)).2 fun j n => by
    rw [hfd]; simp only [fd]; split_ifs
    · exact k.1.inv_mem (hk j (N j))
    · exact (CoeffFieldSubring k).zero_mem
  have hxd : ∀ j n, S.C.co (x * d) j n = S.C.co x j n * (c j)⁻¹ := by
    intro j n
    have e : (fun i => S.C.co x j i * S.C.co d j (n - i)) = fun i => if i = n then S.C.co x j n * (c j)⁻¹ else 0 := by
      funext i; rw [hfd]
      by_cases h : i = n
      · subst h; simp [fd]
      · have h' : n - i ≠ 0 := fun h2 => h (by omega)
        simp [fd, h, h']
    have hs := S.C.mu x d j n
    rw [e] at hs
    exact hs.unique (hasSum_ite_eq n _)
  have hcpos : ∀ j, 0 < ‖c j‖ := fun j => norm_pos_iff.2 (hN0 j)
  obtain ⟨y, hyT, hy, -⟩ := exists_inv_mem_subring_series_of_leading S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k) (x * d) (Subring.mul_mem _ hx hd) N r0 hr0 hr1
    (fun j => ⟨1, (CoeffFieldSubring k).one_mem, by rw [mul_one, hxd]; exact mul_inv_cancel₀ (hN0 j), by simp⟩)
    (fun j i => by
      rw [hxd, ← div_eq_mul_inv, norm_div, div_le_one (hcpos j)]; exact hNm j i)
    (fun j i hi => by
      rw [hxd]
      refine hgap _ (k.1.mul_mem (hk j i) (k.1.inv_mem (hk j (N j)))) ?_
      rw [← div_eq_mul_inv, norm_div, div_lt_one (hcpos j)]; exact hNl j i hi)
  exact ⟨d * y, Subring.mul_mem _ hd hyT, by rw [← mul_assoc]; exact hy⟩
end PadicSections.G.LocalCurveModels.Q
