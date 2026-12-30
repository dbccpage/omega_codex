import Gln.ArtinConjecture.GaloisFields.LFunctions.StripIdentity.CharpolyRoots
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.HaarProbability
import Mathlib.MeasureTheory.Constructions.Polish.Basic
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StripRatioFactors
open ArtinGalois.AW ArtinGalois.AW.Places

section world
variable {B : Base} (W : TowerWithFamilies B)

theorem x_congr (i : W.Fam) (p : B.P) (g g' : W.K) (h : g (pl p) = g' (pl p)) : W.x i p g = W.x i p g' := by
  unfold TowerWithFamilies.x TowerWithFamilies.tracePowerAtPrime; rw [h]

theorem x_eq_x_update_one (i : W.Fam) (v : B.V) (p : {p : B.P // pl p = v}) (x : W.K) :
    W.x i p.1 x = W.x i p.1 (Function.update 1 v (x v)) := by
  obtain ⟨p, hp⟩ := p
  subst hp
  exact x_congr W i p _ _ (by simp)

theorem localValue_eq_update_one (i : W.Fam) (v : B.V) (a : B.P → ℂ) (x : W.K) :
    ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v a x = ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v a (Function.update 1 v (x v)) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂
  simp_rw [x_eq_x_update_one W i v _ x]

instance cnt (v : B.V) : Countable {p : B.P // pl p = v} := by
  refine Function.Injective.countable (f := fun p : {p : B.P // pl p = v} => (p.1.1.2.1, p.1.1.2.2)) ?_
  rintro ⟨⟨⟨v1, b1, d1⟩, h1⟩, e1⟩ ⟨⟨⟨v2, b2, d2⟩, h2⟩, e2⟩ h
  simp only [pl] at e1 e2
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  subst e1; subst e2; rfl

theorem measurable_coordinate_update_one (i : W.Fam) (p : B.P) (v : B.V) :
    Measurable fun y : grp W.n (B.split v) => W.x i p (Function.update (1 : W.K) v y) := by
  unfold TowerWithFamilies.x
  exact (((ArtinGaloisProofs.A6Poly.measurable_trp W i p).comp (measurable_update 1)).sub measurable_const).div_const _

theorem meas_tsum_x (i : W.Fam) (v : B.V) (a : B.P → ℂ) :
    Measurable fun y : grp W.n (B.split v) =>
      ∑' p : {p : B.P // pl p = v}, a p.1 * W.x i p.1 (Function.update (1 : W.K) v y) := by
  have hm : ∀ p : {p : B.P // pl p = v},
      Measurable fun y : grp W.n (B.split v) => a p.1 * W.x i p.1 (Function.update (1 : W.K) v y) :=
    fun p => measurable_const.mul (measurable_coordinate_update_one W i p.1 v)
  exact Measurable.tsum hm

theorem measurable_localValue_update_one (i : W.Fam) (v : B.V) (a : B.P → ℂ) :
    Measurable fun y : grp W.n (B.split v) => ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v a (Function.update (1 : W.K) v y) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂
  exact Complex.measurable_exp.comp ((meas_tsum_x W i v a).sub measurable_const)

theorem transfer (hp : ∀ w, IsProbabilityMeasure (W.hμ w)) {Ω : Type} [MeasurableSpace Ω] (μΩ : Measure Ω)
    (v : B.V) (p : Ω → grp W.n (B.split v)) (hpm : Measurable p) (hmap : μΩ.map p = W.hμ v)
    (H : grp W.n (B.split v) → ℂ) (hH : Measurable H) :
    ∫ o, H (p o) ∂μΩ = ∫ x, H (x v) ∂W.μK := by
  rw [← integral_map hpm.aemeasurable hH.aestronglyMeasurable, hmap]
  have := measurePreserving_eval_infinitePi W.hμ v
  rw [← this.map_eq, integral_map (measurable_pi_apply v).aemeasurable hH.aestronglyMeasurable]
  rfl

theorem norm_trp_one (i : W.Fam) (p : B.P) : ‖W.tracePowerAtPrime i p 1‖ = 2 * W.n + 1 := by
  have h1 : ∀ z : ℂ, ‖z‖ = 1 →
      ‖((z • (1 : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)) ^ deg p).trace‖ = 2 * W.n + 1 := by
    intro z hz
    rw [smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, norm_mul, norm_pow, hz,
      one_pow, one_mul, Complex.norm_natCast]
    push_cast; ring
  unfold TowerWithFamilies.tracePowerAtPrime
  simp only [Pi.one_apply, OneMemClass.coe_one]
  split_ifs
  · rw [Complex.norm_conj]; exact h1 _ (Circle.norm_coe _)
  · exact h1 _ (Circle.norm_coe _)
  · simpa using h1 1 (by simp)

theorem x_one_ne (hn : 1 ≤ W.n) (i : W.Fam) (p : B.P) : W.x i p 1 ≠ 0 := by
  unfold TowerWithFamilies.x
  have hd : (Real.sqrt (deg p) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < deg p := by unfold deg; exact_mod_cast p.1.2.2.pos
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  refine div_ne_zero ?_ hd
  intro h
  have hm : ‖mu p‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  have := norm_trp_one W i p
  rw [sub_eq_zero.1 h] at this
  have : (3 : ℝ) ≤ 2 * W.n + 1 := by have : (1 : ℝ) ≤ W.n := by exact_mod_cast hn
                                     linarith
  linarith

theorem f_meas (hn : 1 ≤ W.n) (i : W.Fam) (μ : B.P →₀ ℕ) (f : ∀ v : B.V, grp W.n (B.split v) → ℂ)
    (hf1 : ∀ x, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) μ)
    (hf2 : ∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) (v : B.V) : Measurable (f v) := by
  set T : Finset B.V := insert v (μ.support.image pl)
  set C : ℂ := ∏ w ∈ T.erase v, f w ((1 : W.K) w)
  have hsplit : ∀ y, ∏ᶠ w, f w (Function.update (1 : W.K) v y w) = f v y * C := by
    intro y
    rw [finprod_eq_prod_of_mulSupport_subset (s := T)]
    · rw [← Finset.mul_prod_erase T _ (Finset.mem_insert_self v _)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun w hw => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    · intro w hw
      by_contra hT
      apply hw
      show f w (Function.update (1 : W.K) v y w) = 1
      have hwv : w ≠ v := fun e => hT (e ▸ Finset.mem_insert_self v _)
      rw [Function.update_of_ne hwv]
      have : f w = 1 := hf2 w fun p hp e => hT (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨p, hp, e⟩))
      rw [this]; rfl
  have hmono : mono (fun p => W.x i p 1) μ ≠ 0 := by
    unfold mono
    rw [Finsupp.prod_ne_zero_iff]
    exact fun p _ => pow_ne_zero _ (x_one_ne W hn i p)
  have hC : C ≠ 0 := by
    intro h0
    have := hsplit ((1 : W.K) v)
    rw [Function.update_eq_self, hf1, h0, mul_zero] at this
    exact hmono this
  have hfv : f v = fun y => mono (fun p => W.x i p (Function.update (1 : W.K) v y)) μ / C := by
    funext y
    rw [← hf1, hsplit, mul_div_cancel_right₀ _ hC]
  rw [hfv]
  unfold mono Finsupp.prod
  exact (Finset.measurable_prod _ fun p _ => (measurable_coordinate_update_one W i p v).pow_const _).div_const _

end world
end ArtinGaloisProofs.StripRatioFactors
