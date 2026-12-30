import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.PoleCrossing
import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.ContinuationUnique
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B)

def bdW {m : ℕ} (π : Fin m → B.Form) (u : Fin m → ℂ) : B.P → ℂ := ∑ a, sh (W.dat (π a)) (u a)
def JdW {m : ℕ} (π : Fin m → B.Form) (s : Fin m → ℂ) : B.P → ℂ :=
  ∑ a, (sh (W.dat (B.star (π a))) (-s a) - sh (W.dat (π a)) (s a))

theorem sum_shift_append_sub_eq {m m' : ℕ} (π' : Fin m' → B.Form) (π : Fin m → B.Form) (s : Fin m' → ℂ) (v : Fin m → ℂ) :
    ∑ j, sh (W.dat (Fin.append (fun a => B.star (π' a)) π j)) ((s, Fin.append (-s) v).2 j) -
      ∑ a, sh (W.dat (π' a)) ((s, Fin.append (-s) v).1 a) = JdW W π' s + bdW W π v := by
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, JdW, bdW, Finset.sum_sub_distrib, Pi.neg_apply]
  abel

theorem sum_shift_star_sub_sum_shift {m' : ℕ} (π' : Fin m' → B.Form) (s : Fin m' → ℂ) :
    ∑ j, sh (W.dat (B.star (π' j))) ((s, -s).2 j) - ∑ a, sh (W.dat (π' a)) ((s, -s).1 a) = JdW W π' s := by
  simp only [JdW, Finset.sum_sub_distrib, Pi.neg_apply]

theorem bdW_sh {m : ℕ} (π : Fin m → B.Form) (u : Fin m → ℂ) (w : ℂ) (hp : ∀ p : B.P, 1 ≤ (nm p : ℝ)) :
    sh (bdW W π u) w = bdW W π (fun a => u a + w) := by
  funext p
  simp only [bdW, sh, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 : ((nm p : ℕ) : ℂ) ≠ 0 := by
    have := hp p; norm_cast; intro h; rw [h] at this; norm_num at this
  rw [mul_assoc, ← cpow_add _ _ h0, neg_add]

theorem dat_le (π : B.Form) (K ϑ : ℝ) (h : ∀ p, ‖B.dat π p‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) (p : B.P) :
    ‖W.dat π p‖ ≤ K * (nm p : ℝ) ^ (-ϑ) := by
  unfold TowerWithFamilies.dat off
  split_ifs
  · simp only [norm_zero]; exact (norm_nonneg _).trans (h p)
  · exact h p

theorem bdW_le {m : ℕ} (π : Fin m → B.Form) (u : Fin m → ℂ) (K ϑ β : ℝ) (hK : 0 ≤ K)
    (h : ∀ a p, ‖W.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) (hu : ∀ a, β ≤ (u a).re)
    (p : B.P) (hp : 1 ≤ (nm p : ℝ)) : ‖bdW W π u p‖ ≤ m * K * (nm p : ℝ) ^ (-ϑ - β) := by
  unfold bdW
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a ∈ Finset.univ, ‖sh (W.dat (π a)) (u a) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ - β) := by
    intro a _
    rw [sh_norm _ _ _ hp]
    have h1 : (nm p : ℝ) ^ (-(u a).re) ≤ (nm p : ℝ) ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hp (by linarith [hu a])
    have h2 : (nm p : ℝ) ^ (-ϑ - β) = (nm p : ℝ) ^ (-ϑ) * (nm p : ℝ) ^ (-β) := by
      rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
    rw [h2, ← mul_assoc]
    exact mul_le_mul (h a p) h1 (by positivity) ((norm_nonneg _).trans (h a p))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

theorem norm_shiftDifference_le {m : ℕ} (π : Fin m → B.Form) (s : Fin m → ℂ) (K ϑ β : ℝ) (hK : 0 ≤ K)
    (h : ∀ a p, ‖W.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) (h' : ∀ a p, ‖W.dat (B.star (π a)) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    (hs : ∀ a, |(s a).re| ≤ β) (p : B.P) (hp : 1 ≤ (nm p : ℝ)) :
    ‖JdW W π s p‖ ≤ 2 * m * K * (nm p : ℝ) ^ (-ϑ + β) := by
  unfold JdW
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ (d : B.P → ℂ) (z : ℂ), (∀ q, ‖d q‖ ≤ K * (nm q : ℝ) ^ (-ϑ)) → |z.re| ≤ β →
      ‖sh d z p‖ ≤ K * (nm p : ℝ) ^ (-ϑ + β) := by
    intro d z hd hz
    rw [sh_norm _ _ _ hp, Real.rpow_add (by linarith)]
    have h1 : (nm p : ℝ) ^ (-z.re) ≤ (nm p : ℝ) ^ β :=
      Real.rpow_le_rpow_of_exponent_le hp (by have := neg_abs_le z.re; linarith [abs_le.1 hz])
    rw [← mul_assoc]
    exact mul_le_mul (hd p) h1 (by positivity) ((norm_nonneg _).trans (hd p))
  have : ∀ a ∈ Finset.univ, ‖(sh (W.dat (B.star (π a))) (-s a) - sh (W.dat (π a)) (s a)) p‖ ≤
      2 * (K * (nm p : ℝ) ^ (-ϑ + β)) := by
    intro a _
    rw [Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have e1 := key _ (-s a) (h' a) (by simpa using hs a)
    have e2 := key _ (s a) (h a) (hs a)
    linarith
  refine (Finset.sum_le_sum this).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf; rfl

end ArtinGaloisProofs.MeanTailBound
