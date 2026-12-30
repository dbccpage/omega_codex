import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.LengthOfProducts
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegInsertion
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.A6Poly

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

lemma off_le (S : Finset B.V) (a : B.P → ℂ) (p : B.P) : ‖off S a p‖ ≤ ‖a p‖ := by
  simp only [off]; split_ifs
  · simp
  · rfl

lemma sh_bd (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {a : B.P → ℂ} {K : ℝ} (ha : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ))
    {u : ℂ} (hu : |u.re| ≤ c.ϑ / 2) (p : B.P) : ‖sh a u p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  rw [sh_norm hM hB]
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hM hB p
  have h0 : (0 : ℝ) < nm p := by linarith
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (ha p)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos h0 _)
  calc ‖a p‖ * (nm p : ℝ) ^ (-u.re) ≤ K * (nm p : ℝ) ^ (-c.ϑ) * (nm p : ℝ) ^ (-u.re) :=
        mul_le_mul_of_nonneg_right (ha p) (by positivity)
    _ = K * (nm p : ℝ) ^ (-c.ϑ + -u.re) := by rw [mul_assoc, ← Real.rpow_add h0]
    _ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 ?_) hK
        have := (abs_le.1 hu).1; linarith

lemma J_bd (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (ax : W.Ax c) :
    ∃ K, ∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ c.ϑ / 2) →
      ∀ p, ‖W.J cf p‖ ≤ (2 * K * cf.length) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  obtain ⟨K, hK, -⟩ := ax.a4.b41
  refine ⟨K, fun cf => ?_⟩
  induction cf with
  | nil => intro _ p; simp [TowerWithFamilies.J]
  | cons ξ cf ih =>
    intro h p
    have hξ := h ξ List.mem_cons_self
    have ih' := ih (fun ζ hζ => h ζ (List.mem_cons_of_mem _ hζ)) p
    have hr : B.rank ξ.1 ≤ c.R := hξ.1.1
    have hr' : B.rank (B.star ξ.1) ≤ c.R := by rw [(ax.a4.star ξ.1).2.1]; exact hr
    have hd : ∀ π, B.rank π ≤ c.R → ∀ q, ‖W.dat π q‖ ≤ K * (nm q : ℝ) ^ (-c.ϑ) :=
      fun π hπ q => (off_le _ _ _).trans (hK π hπ q)
    have e1 := sh_bd c hM hB (hd _ hr') (u := -ξ.2) (by simpa using hξ.2) p
    have e2 := sh_bd c hM hB (hd _ hr) (u := ξ.2) hξ.2 p
    have eJ : W.J (ξ :: cf) p = (W.hm ξ p - W.hp ξ p) + W.J cf p := by
      simp [TowerWithFamilies.J, TowerWithFamilies.chg]
    rw [eJ]
    simp only [TowerWithFamilies.hm, TowerWithFamilies.hp] at *
    calc ‖sh (W.dat (B.star ξ.1)) (-ξ.2) p - sh (W.dat ξ.1) ξ.2 p + W.J cf p‖
        ≤ ‖sh (W.dat (B.star ξ.1)) (-ξ.2) p‖ + ‖sh (W.dat ξ.1) ξ.2 p‖ + ‖W.J cf p‖ :=
          (norm_add_le _ _).trans (by
            have := norm_sub_le (sh (W.dat (B.star ξ.1)) (-ξ.2) p) (sh (W.dat ξ.1) ξ.2 p); linarith)
      _ ≤ _ := by
          rw [List.length_cons]; push_cast; nlinarith [e1, e2, ih']

lemma summable_norm_sq_add {f g : B.P → ℂ} (hf : Summable fun p => ‖f p‖ ^ 2) (hg : Summable fun p => ‖g p‖ ^ 2) :
    Summable fun p => ‖(f + g) p‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) ((hf.add hg).mul_left 2)
  have := norm_add_le (f p) (g p)
  simp only [Pi.add_apply]
  calc ‖f p + g p‖ ^ 2 ≤ (‖f p‖ + ‖g p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ ≤ 2 * (‖f p‖ ^ 2 + ‖g p‖ ^ 2) := by nlinarith [sq_nonneg (‖f p‖ - ‖g p‖)]

lemma summable_norm_sq_neg {f : B.P → ℂ} (hf : Summable fun p => ‖f p‖ ^ 2) : Summable fun p => ‖(-f) p‖ ^ 2 := by
  simpa using hf

lemma summable_norm_sq_sub {f g : B.P → ℂ} (hf : Summable fun p => ‖f p‖ ^ 2) (hg : Summable fun p => ‖g p‖ ^ 2) :
    Summable fun p => ‖(f - g) p‖ ^ 2 := by
  have h := summable_norm_sq_add hf (summable_norm_sq_neg hg)
  refine h.congr fun p => ?_
  simp [sub_eq_add_neg]

lemma sh_add (a b : B.P → ℂ) (u : ℂ) : sh (a + b) u = sh a u + sh b u := by
  funext p; simp [sh, add_mul]

lemma sh_sub (a b : B.P → ℂ) (u : ℂ) : sh (a - b) u = sh a u - sh b u := by
  funext p; simp [sh, sub_mul]

lemma sh_sh (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (u v : ℂ) : sh (sh a u) v = sh a (u + v) := by
  funext p
  have h0 : (nm p : ℂ) ≠ 0 := by exact_mod_cast (ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hM hB p).ne'
  simp only [sh, mul_assoc, neg_add, Complex.cpow_add _ _ h0]

lemma summable_norm_sq_of_finite_support {f : B.P → ℂ} (hf : (Function.support f).Finite) : Summable fun p => ‖f p‖ ^ 2 :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun p hp => by simp [show f p = 0 by simpa using hp]

lemma summable_norm_sq_sh_J (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (ax : W.Ax c) {σ x : ℝ} (hx : σ < x) (hσ : 0 ≤ σ) :
    ∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ) →
      Summable fun p => ‖sh (W.J cf) x p‖ ^ 2 := by
  intro cf
  induction cf with
  | nil => intro _; simp [TowerWithFamilies.J, sh]
  | cons ξ cf ih =>
    intro h
    have hξ := h ξ List.mem_cons_self
    have hr : B.rank ξ.1 ≤ c.R := hξ.1.1
    have hr' : B.rank (B.star ξ.1) ≤ c.R := by rw [(ax.a4.star ξ.1).2.1]; exact hr
    have eJ : W.J (ξ :: cf) = (W.hm ξ - W.hp ξ) + W.J cf := by simp [TowerWithFamilies.J, TowerWithFamilies.chg]
    rw [eJ, sh_add, sh_sub]
    refine summable_norm_sq_add (summable_norm_sq_sub ?_ ?_) (ih fun ζ hζ => h ζ (List.mem_cons_of_mem _ hζ))
    · have hs := ax.a4.summ _ hr' (x - σ) (by linarith)
      refine hs.congr fun p => ?_
      simp only [TowerWithFamilies.hm]
      rw [sh_sh hM hB, sh_norm hM hB, sh_norm hM hB]
      have e : (-ξ.2 + (x : ℂ)).re = ((x - σ : ℝ) : ℂ).re := by simp [hξ.2]; ring
      rw [e]
    · have hs := ax.a4.summ _ hr (x + σ) (by linarith)
      refine hs.congr fun p => ?_
      simp only [TowerWithFamilies.hp]
      rw [sh_sh hM hB, sh_norm hM hB, sh_norm hM hB]
      have e : (ξ.2 + (x : ℂ)).re = ((x + σ : ℝ) : ℂ).re := by simp [hξ.2]; ring
      rw [e]

end ArtinGaloisProofs.LegInsertion
