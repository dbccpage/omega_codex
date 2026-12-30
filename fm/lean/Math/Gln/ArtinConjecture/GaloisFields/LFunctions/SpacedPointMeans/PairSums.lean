import Gln.ArtinConjecture.GaloisFields.LFunctions.SpacedPointMeans.CoefficientMajorant
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpacedPointMeans.SquareSums
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PairingTailMeanProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {B : Base}

theorem conj_npow (n : ℕ) (hn : 0 < n) (z : ℂ) : conj ((n : ℂ) ^ z) = (n : ℂ) ^ conj z := by
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [Complex.cpow_def_of_ne_zero h, Complex.cpow_def_of_ne_zero h, ← Complex.exp_conj, map_mul, ← Complex.natCast_log,
    Complex.conj_ofReal]

theorem sh_sh (hB : ∀ v, 2 ≤ B.q v) (a : B.P → ℂ) (u v : ℂ) : sh (sh a u) v = sh a (u + v) := by
  funext p
  simp only [sh, mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (placeNorm_pos_of_two_le hB p).ne'), neg_add]

theorem pw_st_eq_mul_conj (hA : B.toPlaces.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (p : B.P) : pw a (st a') p = a p * conj (a' p) := by
  simp only [pw, st, (ArtinGaloisProofs.A6Mono.bar_facts hA p).1]

theorem pointwise_shift_star_shift (hA : B.toPlaces.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (x y : ℝ) :
    pw (sh a ((x : ℂ) * I)) (st (sh a' ((y : ℂ) * I))) = sh (pw a (st a')) (((x - y : ℝ) : ℂ) * I) := by
  funext p
  have hne : (nm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (placeNorm_pos_of_two_le hA.1 p).ne'
  simp only [sh, pw_st_eq_mul_conj hA, map_mul, conj_npow _ (placeNorm_pos_of_two_le hA.1 p), map_neg, Complex.conj_I, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.cpow_add _ _ hne]
  congr 2
  push_cast
  ring

variable {h : ℕ} (W : TowerWithFamilies B) (i : W.Fam) (ψ : Fin h → Option B.Form)

theorem θφ_sh (hB : ∀ v, 2 ≤ B.q v) (x τ : ℝ) (s : LineParameters h) :
    Θφ W i ((x : ℂ) + (τ : ℂ) * I) s = sh (Θφ W i (x : ℂ) s) ((τ : ℂ) * I) := by
  funext p
  have e : lυ W i ((x : ℂ) + (τ : ℂ) * I) s = lυ W i (x : ℂ) s := by simp [lυ]
  simp only [Θφ, e, sh_sh hB, Pi.sub_apply]
  simp only [sh, Pi.sub_apply, sub_mul, mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (placeNorm_pos_of_two_le hB p).ne')]
  ring_nf

theorem θψ_sh (hB : ∀ v, 2 ≤ B.q v) (x τ : ℝ) (s : LineParameters h) :
    Θψ W i ψ ((x : ℂ) + (τ : ℂ) * I) s = sh (Θψ W i ψ (x : ℂ) s) (((-τ : ℝ) : ℂ) * I) := by
  funext p
  have e : lυ W i ((x : ℂ) + (τ : ℂ) * I) s = lυ W i (x : ℂ) s := by simp [lυ]
  simp only [Θψ, e, sh_sh hB, Pi.sub_apply]
  simp only [sh, Pi.sub_apply, sub_mul, mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (placeNorm_pos_of_two_le hB p).ne')]
  push_cast
  ring_nf

def CommonSizeBound (p : B.P) : ℝ := ‖W.φ p‖ + ∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖

theorem θ_le (hB : ∀ v, 2 ≤ B.q v) (hι : 0 ≤ W.ι i) (x : ℝ) (s : LineParameters h) (p : B.P) :
    ‖Θφ W i (x : ℂ) s p‖ ≤ 2 * (nm p : ℝ) ^ (-W.ι i) * CommonSizeBound W ψ p ∧
      ‖Θψ W i ψ (x : ℂ) s p‖ ≤ 2 * (nm p : ℝ) ^ (-W.ι i) * CommonSizeBound W ψ p := by
  have h0 := placeNorm_pos_of_two_le hB p
  have h1 : (1 : ℝ) ≤ (nm p : ℝ) := Nat.one_le_cast.2 h0
  have hα : ‖(1 : ℂ) - (nm p : ℂ) ^ (-lα W i s)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_npow _ h0]
    have : (nm p : ℝ) ^ (-(lα W i s).re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by simpa [lα] using hι)
    linarith
  have hu : ((x : ℂ) + lυ W i (x : ℂ) s).re = W.ι i := by simp [lυ]
  have hp0 : 0 ≤ (nm p : ℝ) ^ (-W.ι i) := by positivity
  have hr : ‖W.φ p‖ ≤ CommonSizeBound W ψ p ∧ ∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖ ≤ CommonSizeBound W ψ p :=
    ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
  constructor
  · simp only [Θφ, Pi.sub_apply, sh]
    rw [← mul_one_sub, norm_mul, norm_mul, norm_npow _ h0, hu]
    calc _ ≤ ‖W.φ p‖ * (nm p : ℝ) ^ (-W.ι i) * 2 := mul_le_mul_of_nonneg_left hα (by positivity)
      _ ≤ CommonSizeBound W ψ p * (nm p : ℝ) ^ (-W.ι i) * 2 := by gcongr; exact hr.1
      _ = _ := by ring
  · simp only [Θψ, Pi.sub_apply, sh]
    rw [← mul_one_sub, norm_mul, norm_mul, norm_npow _ h0, Complex.neg_re, neg_neg, hu]
    have ha : ‖az W ψ (lz W i s) p‖ ≤ (∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖) * (nm p : ℝ) ^ (-(2 * W.ι i)) := by
      simp only [az, Finset.sum_apply]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [sh, st, norm_mul, norm_npow _ h0, Complex.norm_conj]
      simp [lz]
    calc _ ≤ CommonSizeBound W ψ p * (nm p : ℝ) ^ (-(2 * W.ι i)) * (nm p : ℝ) ^ W.ι i * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_right hr.2 (by positivity))) (by positivity))
            hα (norm_nonneg _) (by have := (norm_nonneg _).trans hr.1; positivity)
      _ = _ := by
          rw [mul_assoc (CommonSizeBound W ψ p), ← Real.rpow_add (by positivity)]
          ring_nf

theorem norm_pointwise_star_le_four_mul_sq (hA : B.toPlaces.HasBoundedNormMultiplicity) {a a' : B.P → ℂ} {p : B.P} {r y : ℝ}
    (h1 : ‖a p‖ ≤ 2 * (nm p : ℝ) ^ (-y) * r) (h2 : ‖a' p‖ ≤ 2 * (nm p : ℝ) ^ (-y) * r) :
    ‖pw a (st a') p‖ ≤ 4 * r ^ 2 * (nm p : ℝ) ^ (-(2 * y)) := by
  rw [pw_st_eq_mul_conj hA, norm_mul, Complex.norm_conj]
  refine (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans (le_of_eq ?_)
  rw [show -(2 * y) = -y + -y by ring, Real.rpow_add (by have := placeNorm_pos_of_two_le hA.1 p; positivity)]
  ring

theorem majorant_sq_le_succ_mul_sum_sq (p : B.P) :
    CommonSizeBound W ψ p ^ 2 ≤ ((h : ℝ) + 1) * (‖W.φ p‖ ^ 2 + ∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖ ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (h + 1))))
    (f := Fin.cases ‖W.φ p‖ fun a => ‖off W.S (dt B (ψ a)) (bar p)‖)
  simpa [Fin.sum_univ_succ, CommonSizeBound] using h

theorem four {a b c d a' b' c' d' : ℂ} {M : ℝ} (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M)
    (ha' : ‖a'‖ ≤ M) (hb' : ‖b'‖ ≤ M) (hc' : ‖c'‖ ≤ M) :
    ‖a * b * c * d - a' * b' * c' * d'‖ ≤ M ^ 3 * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ + ‖d - d'‖) := by
  have h0 : 0 ≤ M := (norm_nonneg _).trans hb
  have e : a * b * c * d - a' * b' * c' * d' =
      (a - a') * b * c * d + (b - b') * a' * c * d + (c - c') * a' * b' * d + (d - d') * a' * b' * c' := by ring
  rw [e, mul_add, mul_add, mul_add]
  have key : ∀ {u v w x : ℂ}, ‖v‖ ≤ M → ‖w‖ ≤ M → ‖x‖ ≤ M → ‖u * v * w * x‖ ≤ M ^ 3 * ‖u‖ := fun {u v w x} h1 h2 h3 => by
    simp only [norm_mul]
    calc ‖u‖ * ‖v‖ * ‖w‖ * ‖x‖ ≤ ‖u‖ * M * M * M := by gcongr
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (key hb hc hd) (key ha' hc hd))) (key ha' hb' hd))) (key ha' hb' hc'))

theorem pairs (J : Finset ℤ) (e : ℤ → ℤ → ℤ) (K : Finset ℤ) (g : ℤ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (he : ∀ t, Function.Injective (e t)) (hm : ∀ t ∈ J, ∀ t' ∈ J, e t t' ∈ K) :
    ∑ t ∈ J, ∑ t' ∈ J, g (e t t') ≤ J.card * ∑ k ∈ K, g k := by
  refine (Finset.sum_le_card_nsmul _ _ (∑ k ∈ K, g k) fun t ht => ?_).trans (by rw [nsmul_eq_mul])
  rw [← Finset.sum_image (f := g) fun x _ y _ h => he t h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hk
    exact hm t ht t' ht') fun k _ _ => hg k

end ArtinGaloisProofs.PairingTailMeanProof
