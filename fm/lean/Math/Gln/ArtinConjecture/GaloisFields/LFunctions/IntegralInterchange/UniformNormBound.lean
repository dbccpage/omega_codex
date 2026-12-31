import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegralInterchange.WeightIntegrable
import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegralInterchange.AbstractInterchange
import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.Statement
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.ShiftedNormBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.AbsoluteBounds
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Swap
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.GroupExpansionBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem ball_of {nB : ℕ} {Mf : ℝ} {A₀ : B.P → ℂ}
    (hfb : ∀ (m : ℕ) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) (a : B.P → ℂ), m ≤ c.R → Tame W c i nB a →
      (∀ k, ∃ x, FactorConvergenceClaims.MembersInStrip W c i x (ξ k) ∧ x ≤ (α k).re + c.ϑ / 2) →
      ∀ p, ‖(a + ∑ k, sh (chG W (ξ k)) (α k)) p‖ ≤ Mf * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hA : Tame W c i nB A₀) (hR : 1 ≤ c.R) (h2 : 2 * W.ι i ≤ c.ϑ / 2) (hn1 : ∀ p : B.P, 1 ≤ (nm p : ℝ))
    (nmax : ℕ) :
    ∀ (m : ℕ) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ), m ≤ nmax →
      (∀ k, FactorConvergenceClaims.MembersInStrip W c i (2 * W.ι i) (ξ k) ∧ 0 ≤ (α k).re) → ∀ v : ℂ, 0 ≤ v.re →
      ∀ p, ‖(sh A₀ v + ∑ k, sh (chG W (ξ k)) (α k)) p‖ ≤ (((nmax : ℝ) + 1) * |Mf|) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  intro m ξ α hm hξ v hv p
  have hw : 0 ≤ (nm p : ℝ) ^ (-c.ϑ / 2) := by positivity
  have h0 : ‖A₀ p‖ ≤ |Mf| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    have := hfb 0 Fin.elim0 Fin.elim0 A₀ (Nat.zero_le _) hA (fun k => k.elim0) p
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw)
  have h1 : ∀ k, ‖sh (chG W (ξ k)) (α k) p‖ ≤ |Mf| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro k
    have := hfb 1 (fun _ => ξ k) (fun _ => α k) 0 hR (tame_zero nB)
      (fun _ => ⟨2 * W.ι i, (hξ k).1, by linarith [(hξ k).2]⟩) p
    simp only [Finset.univ_unique, Finset.sum_singleton, zero_add] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw)
  have hsh : ‖sh A₀ v p‖ ≤ ‖A₀ p‖ := by
    have hpos : (0 : ℝ) < nm p := lt_of_lt_of_le one_pos (hn1 p)
    rw [sh, norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hpos)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (hn1 p) (by simp; linarith))
  rw [Pi.add_apply, Finset.sum_apply]
  have hm' : (m : ℝ) ≤ nmax := by exact_mod_cast hm
  calc ‖sh A₀ v p + ∑ k, sh (chG W (ξ k)) (α k) p‖ ≤ ‖sh A₀ v p‖ + ∑ k, ‖sh (chG W (ξ k)) (α k) p‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ |Mf| * (nm p : ℝ) ^ (-c.ϑ / 2) + ∑ _k : Fin m, |Mf| * (nm p : ℝ) ^ (-c.ϑ / 2) :=
        add_le_add (hsh.trans h0) (Finset.sum_le_sum fun k _ => h1 k)
    _ = ((m : ℝ) + 1) * |Mf| * (nm p : ℝ) ^ (-c.ϑ / 2) := by simp; ring
    _ ≤ _ := by gcongr

end ArtinGaloisProofs.A6Swap
