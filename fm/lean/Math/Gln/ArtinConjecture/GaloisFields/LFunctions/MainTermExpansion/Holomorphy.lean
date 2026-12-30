import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.HolomorphyReduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.ExponentialSeries
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.RankZero
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.Continuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem primeNorm_cpow_eq_exp {B : Places} (p : B.P) (hp : 0 < nm p) (z : ℂ) :
    (nm p : ℂ) ^ z = exp ((Real.log (nm p) : ℂ) * z) := by
  have h0 : (nm p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [cpow_def_of_ne_zero h0]
  congr 2
  rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]

theorem log_primeNorm_nonneg {B : Places} (p : B.P) (hp : 0 < nm p) : 0 ≤ Real.log (nm p) :=
  Real.log_nonneg (by exact_mod_cast hp)

theorem primeNorm_rpow_neg_two_eq_exp {B : Places} (p : B.P) (hp : 0 < nm p) :
    (nm p : ℝ) ^ (-2 : ℝ) = Real.exp (-2 * Real.log (nm p)) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp)]; ring_nf

theorem exp_bd (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ -3 * l) (e : ℝ) (he0 : 0 ≤ e) (he : e ≤ l) :
    Real.exp r * (1 + e) ≤ Real.exp (-2 * l) := by
  have h1 : 1 + e ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
  calc Real.exp r * (1 + e) ≤ Real.exp (-3 * l) * Real.exp l :=
        mul_le_mul (Real.exp_le_exp.2 hr) h1 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-2 * l) := by rw [← Real.exp_add]; ring_nf

theorem convex_half {m : ℕ} (M : ℝ) : Convex ℝ {u : Fin m → ℂ | ∀ a, M < (u a).re} := by
  intro x hx y hy s t hs ht hst a
  have hxa : M < (x a).re := hx a
  have hya : M < (y a).re := hy a
  have e1 : ((s • x + t • y) a).re = s * (x a).re + t * (y a).re := by
    simp [Complex.real_smul]
  show M < ((s • x + t • y) a).re
  rw [e1]
  rcases hs.lt_or_eq with hs' | hs'
  · have h1 := mul_lt_mul_of_pos_left hxa hs'
    have h2 := mul_le_mul_of_nonneg_left hya.le ht
    have h3 : M = s * M + t * M := by rw [← add_mul, hst, one_mul]
    linarith
  · subst hs'
    have ht1 : t = 1 := by linarith
    subst ht1; simp; linarith

theorem open_half {m : ℕ} (M : ℝ) : IsOpen {u : Fin m → ℂ | ∀ a, M < (u a).re} := by
  have e1 : {u : Fin m → ℂ | ∀ a, M < (u a).re} = ⋂ a, {u : Fin m → ℂ | M < (u a).re} := by ext u; simp
  rw [e1]
  exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (by fun_prop)

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem sum_norm_ite {m : ℕ} (j : Fin m) (z : ℂ) : ∑ a, ‖(if a = j then z else 0)‖ = ‖z‖ := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem sum_ite_mul {m : ℕ} (j : Fin m) (z : ℂ) (u : Fin m → ℂ) :
    ∑ a, (if a = j then z else 0) * u a = z * u j := by
  simp

theorem differentiableOn_asaiProduct_neg_sum_shift {B : Base} {m : ℕ} (d : Fin m → B.P → ℂ) (K : ℝ) (hd : ∀ j p, ‖d j p‖ ≤ K)
    (hpos : ∀ p : B.P, 0 < nm p) (hs : Summable fun p : B.P => (nm p : ℝ) ^ (-2 : ℝ)) :
    DifferentiableOn ℂ (fun u : Fin m → ℂ => Apm (-1) (∑ a, sh (d a) (u a))) {u | ∀ a, 3 < (u a).re} := by
  set U : Set (Fin m → ℂ) := {u | ∀ a, 3 < (u a).re} with hUdef
  set K' := |K| with hK'
  have hd' : ∀ j p, ‖d j p‖ ≤ K' := fun j p => le_trans (hd j p) (le_abs_self K)
  have hK0 : 0 ≤ K' := abs_nonneg K
  let ℓ : B.P → ℝ := fun p => Real.log (nm p)
  have hℓ : ∀ p, 0 ≤ ℓ p := fun p => log_primeNorm_nonneg p (hpos p)
  let c1 : B.P → Fin m → ℂ := fun p j => mu p * d j p / (Real.sqrt (deg p) : ℂ)
  let l1 : B.P → Fin m → Fin m → ℂ := fun p j a => if a = j then -(ℓ p : ℂ) else 0
  let c2 : B.P → Fin m × Fin m → ℂ := fun p j => d j.1 p * d j.2 (bar p)
  let l2 : B.P → Fin m × Fin m → Fin m → ℂ := fun p j a =>
    (if a = j.1 then -(ℓ p : ℂ) else 0) + (if a = j.2 then -(ℓ (bar p) : ℂ) else 0)
  have hu0 : (fun _ : Fin m => (4 : ℂ)) ∈ U := by intro a; norm_num
  have hmu : ∀ p : B.P, ‖mu p‖ ≤ 1 := by intro p; unfold mu; split_ifs <;> simp
  have hsq : ∀ p : B.P, ‖((Real.sqrt (deg p) : ℂ))⁻¹‖ ≤ 1 := by
    intro p
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases Nat.eq_zero_or_pos (deg p) with h | h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast h))
  have hT1 : DifferentiableOn ℂ (fun u => ∑' p, ∑ j, c1 p j * exp (∑ a, l1 p j a * u a)) U := by
    refine tsum_exp_diffOn c1 l1 U (open_half 3) (convex_half 3).isPreconnected _ hu0
      (fun p => K' * (nm p : ℝ) ^ (-2 : ℝ)) (hs.mul_left _) ?_
    intro p u hu j
    have e1 : ∑ a, l1 p j a * u a = -(ℓ p : ℂ) * u j := sum_ite_mul j _ u
    have e2 : ∑ a, ‖l1 p j a‖ = ℓ p := by
      rw [sum_norm_ite j, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hℓ p)]
    have hc : ‖c1 p j‖ ≤ K' := by
      simp only [c1, div_eq_mul_inv, norm_mul]
      calc ‖mu p‖ * ‖d j p‖ * ‖((Real.sqrt (deg p) : ℂ))⁻¹‖ ≤ 1 * K' * 1 :=
            mul_le_mul (mul_le_mul (hmu p) (hd' j p) (norm_nonneg _) zero_le_one) (hsq p) (norm_nonneg _)
              (by positivity)
        _ = K' := by ring
    have hre : (∑ a, l1 p j a * u a).re ≤ -3 * ℓ p := by
      rw [e1]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
        zero_mul, sub_zero]
      nlinarith [hu j, hℓ p]
    rw [e2, primeNorm_rpow_neg_two_eq_exp p (hpos p), mul_assoc]
    exact mul_le_mul hc (exp_bd (ℓ p) _ (hℓ p) hre (ℓ p) (hℓ p) le_rfl) (by positivity) hK0
  have hT2 : DifferentiableOn ℂ (fun u => ∑' p, ∑ j, c2 p j * exp (∑ a, l2 p j a * u a)) U := by
    refine tsum_exp_diffOn c2 l2 U (open_half 3) (convex_half 3).isPreconnected _ hu0
      (fun p => K' ^ 2 * (nm p : ℝ) ^ (-2 : ℝ)) (hs.mul_left _) ?_
    intro p u hu j
    have e1 : ∑ a, l2 p j a * u a = -(ℓ p : ℂ) * u j.1 + -(ℓ (bar p) : ℂ) * u j.2 := by
      simp only [l2, add_mul, Finset.sum_add_distrib]
      rw [sum_ite_mul, sum_ite_mul]
    have e2 : ∑ a, ‖l2 p j a‖ ≤ ℓ p + ℓ (bar p) := by
      calc ∑ a, ‖l2 p j a‖ ≤ ∑ a, (‖(if a = j.1 then -(ℓ p : ℂ) else 0)‖ + ‖(if a = j.2 then -(ℓ (bar p) : ℂ) else 0)‖) :=
            Finset.sum_le_sum fun a _ => norm_add_le _ _
        _ = ℓ p + ℓ (bar p) := by
            rw [Finset.sum_add_distrib, sum_norm_ite, sum_norm_ite, norm_neg, norm_neg, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hℓ p), abs_of_nonneg (hℓ (bar p))]
    have hc : ‖c2 p j‖ ≤ K' ^ 2 := by
      simp only [c2, norm_mul]
      rw [sq]
      exact mul_le_mul (hd' _ _) (hd' _ _) (norm_nonneg _) hK0
    have hre : (∑ a, l2 p j a * u a).re ≤ -3 * (ℓ p + ℓ (bar p)) := by
      rw [e1]
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, zero_mul, sub_zero]
      nlinarith [hu j.1, hu j.2, hℓ p, hℓ (bar p)]
    have he0 : 0 ≤ ∑ a, ‖l2 p j a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h3 := exp_bd (ℓ p + ℓ (bar p)) _ (add_nonneg (hℓ p) (hℓ (bar p))) hre _ he0 e2
    have h4 : Real.exp (-2 * (ℓ p + ℓ (bar p))) ≤ Real.exp (-2 * ℓ p) :=
      Real.exp_le_exp.2 (by nlinarith [hℓ (bar p)])
    rw [primeNorm_rpow_neg_two_eq_exp p (hpos p), mul_assoc]
    exact mul_le_mul hc (h3.trans h4) (by positivity) (by positivity)
  have heq : ∀ u : Fin m → ℂ, Apm (-1) (∑ a, sh (d a) (u a)) =
      exp (-(∑' p, ∑ j, c1 p j * exp (∑ a, l1 p j a * u a)) + (2 : ℂ)⁻¹ * (∑' p, ∑ j, c2 p j * exp (∑ a, l2 p j a * u a))) := by
    intro u
    have hE : ∀ (p : B.P) (a : Fin m), sh (d a) (u a) p = d a p * exp (-(ℓ p : ℂ) * u a) := by
      intro p a
      unfold sh
      rw [primeNorm_cpow_eq_exp p (hpos p)]
      simp only [ℓ]
      ring
    have hS : ∀ p : B.P, (∑ a, sh (d a) (u a)) p = ∑ a, d a p * exp (-(ℓ p : ℂ) * u a) := by
      intro p
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => hE p a
    unfold Apm pr
    congr 1
    have h1 : ∑' p, mu p * (∑ a, sh (d a) (u a)) p / (Real.sqrt (deg p) : ℂ) =
        ∑' p, ∑ j, c1 p j * exp (∑ a, l1 p j a * u a) := by
      refine tsum_congr fun p => ?_
      rw [hS p, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sum_ite_mul]
      simp only [c1]
      ring
    have h2 : ∑' p, (∑ a, sh (d a) (u a)) p * (∑ a, sh (d a) (u a)) (bar p) =
        ∑' p, ∑ j, c2 p j * exp (∑ a, l2 p j a * u a) := by
      refine tsum_congr fun p => ?_
      rw [hS p, hS (bar p), Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
      simp only [c2, l2, add_mul, Finset.sum_add_distrib]
      rw [sum_ite_mul, sum_ite_mul, Complex.exp_add]
      ring
    rw [h1, h2]
    push_cast
    ring
  have hD := ((hT1.neg.add (hT2.const_mul ((2 : ℂ)⁻¹))).cexp)
  refine hD.congr fun u _ => ?_
  exact heq u
end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem asaiMinusHolomorphic_holds : AsaiMinusHolomorphic := by
  intro A
  have hB41 := A.b41
  unfold SatakeBoundAndDual ForallTwistData at hB41
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hSet T gc hb R
  obtain ⟨K₁, hK₁⟩ := (hB41 k k' L K hSet T gc hb).1 R
  refine ⟨3, fun n Tw m π hR => ?_⟩
  refine differentiableOn_asaiProduct_neg_sum_shift (B := base T) (fun a => (W0 T Tw n gc).dat (π a)) K₁ ?_ (fun p => ArtinGaloisProofs.NormSquareSeriesBound.primePowerNorm_base_pos T p)
    (ArtinGaloisProofs.a4b.summable_primePowerNorm_rpow_neg (ArtinGalois.PW.placeNormCount_holds k) (by norm_num))
  intro j p
  have hr : (base T).rank (π j) ≤ R :=
    le_trans (Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)) hR
  have h1 := hK₁ (π j) p hr
  have hnm : (1 : ℝ) ≤ (nm p : ℝ) := by exact_mod_cast ArtinGaloisProofs.NormSquareSeriesBound.primePowerNorm_base_pos T p
  have hth : 0 ≤ th R := by unfold th; positivity
  have hx0 : 0 < (nm p : ℝ) ^ (-th R) := Real.rpow_pos_of_pos (by linarith) _
  have hx1 : (nm p : ℝ) ^ (-th R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnm (by linarith)
  have hK0 : 0 ≤ K₁ := by
    by_contra hneg
    push_neg at hneg
    have : K₁ * (nm p : ℝ) ^ (-th R) < 0 := mul_neg_of_neg_of_pos hneg hx0
    linarith [norm_nonneg ((base T).dat (π j) p)]
  have h2 : ‖(W0 T Tw n gc).dat (π j) p‖ ≤ ‖(base T).dat (π j) p‖ := by
    unfold TowerWithFamilies.dat off
    split_ifs <;> simp
  calc ‖(W0 T Tw n gc).dat (π j) p‖ ≤ K₁ * (nm p : ℝ) ^ (-th R) := h2.trans h1
    _ ≤ K₁ * 1 := mul_le_mul_of_nonneg_left hx1 hK0
    _ = K₁ := mul_one _

theorem differenceHolomorphic_holds : DifferenceHolomorphic := holomorphyImplication_holds asaiMinusHolomorphic_holds
end ArtinGaloisProofs.ResidueExpansionBound
