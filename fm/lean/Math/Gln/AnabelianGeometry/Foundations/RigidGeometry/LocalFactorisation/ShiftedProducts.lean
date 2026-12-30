import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.ShiftedCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem hasShiftedCoefficients_prod {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) {ι : Type} (jj : ι → Fin (r + 1)) (yy : ι → S) (e : ι → ℕ) (j : Fin (r + 1)) (t : Finset ι) :
    HasShiftedCoefficients C (∏ s ∈ t, C.pt (jj s) (yy s) ^ e s) j (∑ s ∈ t.filter (fun s => jj s = j), e s)
      (∏ s ∈ t.filter (fun s => jj s = j), (PowerSeries.X - algebraMap S (PowerSeries S) (yy s)) ^ e s) := by
  induction t using Finset.induction_on with
  | empty => simpa using hasShiftedCoefficients_one (C := C) j
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    by_cases hj : jj a = j
    · rw [if_pos hj, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_filter a h)),
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_filter a h))]
      have h := hasShiftedCoefficients_mul (hasShiftedCoefficients_pow ((hasShiftedCoefficients_pt (C := C) j (jj a) (yy a)).1 hj) (e a)) ih
      rwa [mul_one] at h
    · rw [if_neg hj]
      have h := hasShiftedCoefficients_mul (hasShiftedCoefficients_pow ((hasShiftedCoefficients_pt (C := C) j (jj a) (yy a)).2 hj) (e a)) ih
      rwa [mul_zero, zero_add, one_pow, one_mul] at h

theorem discFactorisationAssembly_holds : DiscFactorisationAssembly := by
  intro r O S K _ _ _ D C ι _ jj yy e x hy hψ
  choose ψ hψb hψc using hψ
  choose Mj hMj using hψb
  set g : LaurentCoefficientFamily r S := fun j n => if n < 0 then 0 else PowerSeries.coeff n.toNat (ψ j) with hg
  have hco : C.co (C.toLr.of g) = g := by
    refine coeff_of_eq_of_polarOrder_le_one g ⟨∑ j, |Mj j|, fun j n => ?_⟩ fun j i hi => by simp [g, show i < 0 by omega]
    simp only [g]
    split_ifs
    · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact ((hMj j _).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |Mj j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  set be := C.toLr.of g with hbe
  have hbeB : be ∈ C.B := by
    refine (C.ft be).2.1.2 (funext fun p => ?_)
    simp only [po, hco, g, Pi.zero_apply]
    rw [if_pos (by omega)]
  refine ⟨be, hbeB, boundedLaurentRing_ext₂ C.toLr fun j n => ?_⟩
  have hbeF : HasShiftedCoefficients C be j 0 (ψ j) := fun n => by
    rw [hco]; simp only [g, Nat.cast_zero, add_zero]
  have hPb := hasShiftedCoefficients_mul (hasShiftedCoefficients_prod C jj yy e j Finset.univ) hbeF n
  rw [add_zero] at hPb
  rw [hPb, hψc j n]
end PadicSections.G.LocalCurveModels
