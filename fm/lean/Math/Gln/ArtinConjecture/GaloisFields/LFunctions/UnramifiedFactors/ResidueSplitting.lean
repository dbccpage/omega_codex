import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.HolomorphicFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses
variable {B : Base}

theorem dite_zero_apply {P : Prop} (f : P → ℂ → ℂ) :
    (if h : P then f h 0 else 0) = (if h : P then f h else 0) 0 := by
  split <;> rfl

theorem th_le_one (r : ℕ) : 1 / ((r : ℝ) ^ 2 + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (r : ℝ)]

theorem partialAsaiContinuation_split (S Sg : Finset B.V) (hS : S ⊆ Sg) (c : ℤˣ) (π : B.Form) (K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ v ∈ Sg \ S, 1 < B.q v)
    (hb : ∀ p, ‖B.dat π p‖ ≤ K * (nm p : ℝ) ^ (-(1 / ((B.rank π : ℝ) ^ 2 + 1))))
    (h1 : ∀ u : ℂ, 1 / 2 < u.re →
      Summable (fun p => if pl p ∈ S then 0 else mu p * sh (B.dat π) u p / (Real.sqrt (deg p) : ℂ)))
    (h2 : ∀ u : ℂ, 1 / 2 < u.re →
      Summable (fun p => if pl p ∈ S then 0 else sh (B.dat π) u p * sh (B.dat π) u (bar p))) :
    ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.PartialAsaiContinuation B S c π 0 =
      ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.PartialAsaiContinuation B Sg c π 0 * ∏ v ∈ Sg \ S, Apm c (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v (B.dat π)) := by
  have hθ : 0 < 1 / ((B.rank π : ℝ) ^ 2 + 1) := by positivity
  have hθ1 := th_le_one (B.rank π)
  have hU : {u : ℂ | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} = {u : ℂ | -(1 / ((B.rank π : ℝ) ^ 2 + 1)) < u.re} := by
    ext u; simp only [Set.mem_setOf_eq, neg_div]
  have hUo : IsOpen {u : ℂ | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {u : ℂ | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} :=
    (convex_halfSpace_re_gt _).isPreconnected
  have hE : DifferentiableOn ℂ (fun u => ∑ v ∈ Sg \ S, evA c (B.dat π) v u) {u : ℂ | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} := by
    rw [hU]
    exact DifferentiableOn.fun_sum (fun v hv => differentiableOn_localAsaiExponent (B.dat π) K _ hK hb v (hq v hv) c)
  have h0 : (0 : ℂ) ∈ {u : ℂ | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} := by
    show -1 / ((B.rank π : ℝ) ^ 2 + 1) < (0 : ℂ).re
    rw [neg_div]; simp only [Complex.zero_re]; linarith
  have hz1 : (1 : ℂ) ∈ {u : ℂ | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} := by
    show -1 / ((B.rank π : ℝ) ^ 2 + 1) < (1 : ℂ).re
    rw [neg_div]; simp only [Complex.one_re]; linarith
  have key := cont_fac {u : ℂ | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} hUo hUc h0 (fun u => 1 / 2 < u.re)
    (isOpen_lt continuous_const Complex.continuous_re) 1 (by norm_num) hz1
    (fun u => u * Apm c (sh (off S (B.dat π)) u)) (fun u => u * Apm c (sh (off Sg (B.dat π)) u))
    (fun u => ∑ v ∈ Sg \ S, evA c (B.dat π) v u) hE (by
      intro u hu
      have hu' : 1 / 2 < u.re := hu
      have hθu : -(1 / ((B.rank π : ℝ) ^ 2 + 1)) < u.re := by linarith
      show u * Apm c (sh (off S (B.dat π)) u) =
        u * Apm c (sh (off Sg (B.dat π)) u) * exp (∑ v ∈ Sg \ S, evA c (B.dat π) v u)
      rw [asaiProduct_off_eq_mul_prod_sdiff S Sg hS c (B.dat π) u (h1 u hu') (h2 u hu')
        (fun v hv => summable_fibre_linearTerm (B.dat π) K _ hK hb v (hq v hv) u hθu)
        (fun v hv => summable_fibre_quadraticTerm (B.dat π) K _ hK hb v (hq v hv) u hθu), Complex.exp_sum, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl (fun v _ => asaiProduct_fibre_eq_exp c (B.dat π) v u))
  unfold ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.PartialAsaiContinuation
  refine key.trans ?_
  congr 1
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl (fun v hv => ?_)
  rw [← asaiProduct_fibre_eq_exp, sh_zero]

theorem rankinSelbergResidue_eq_mul_prod_sdiff (S Sg : Finset B.V) (hS : S ⊆ Sg) (π : B.Form) (K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ v ∈ Sg \ S, 1 < B.q v)
    (hb : ∀ p, ‖B.dat π p‖ ≤ K * (nm p : ℝ) ^ (-(1 / ((B.rank π : ℝ) ^ 2 + 1))))
    (h1 : ∀ z : ℂ, 0 < z.re → Summable (fun p => if pl p ∈ S then 0 else sh (B.dat π) z p * conj (B.dat π p))) :
    ArtinGalois.PW.DDc B S π π 0 =
      ArtinGalois.PW.DDc B Sg π π 0 * ∏ v ∈ Sg \ S, D (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v (B.dat π)) (st (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v (B.dat π))) := by
  have hθ : 0 < 1 / ((B.rank π : ℝ) ^ 2 + 1) := by positivity
  have hU : {z : ℂ | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re} =
      {z : ℂ | -(2 * (1 / ((B.rank π : ℝ) ^ 2 + 1))) < z.re} := by
    ext u; simp only [Set.mem_setOf_eq, neg_div, mul_one_div, max_self]
  have hUo : IsOpen {z : ℂ | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {z : ℂ | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re} :=
    (convex_halfSpace_re_gt _).isPreconnected
  have hE : DifferentiableOn ℂ (fun z => ∑ v ∈ Sg \ S, evD (B.dat π) v z) {z : ℂ | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re} := by
    rw [hU]
    exact DifferentiableOn.fun_sum (fun v hv => differentiableOn_localRankinSelbergExponent (B.dat π) K _ hK hb v (hq v hv))
  have h0 : (0 : ℂ) ∈ {z : ℂ | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re} := by
    show -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < (0 : ℂ).re
    have : 0 < 2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) := by positivity
    simp only [Complex.zero_re]; rw [neg_div]; linarith
  have hz1 : (1 : ℂ) ∈ {z : ℂ | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re} := by
    show -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < (1 : ℂ).re
    have : 0 < 2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) := by positivity
    simp only [Complex.one_re]; rw [neg_div]; linarith
  have key := cont_fac {z : ℂ | -2 / ((max (B.rank π) (B.rank π) : ℝ) ^ 2 + 1) < z.re} hUo hUc h0 (fun z => 0 < z.re)
    (isOpen_lt continuous_const Complex.continuous_re) 1 (by norm_num) hz1
    (fun z => (if π = π then z / (z + 1) else 1) * D (sh (off S (B.dat π)) z) (st (off S (B.dat π))))
    (fun z => (if π = π then z / (z + 1) else 1) * D (sh (off Sg (B.dat π)) z) (st (off Sg (B.dat π))))
    (fun z => ∑ v ∈ Sg \ S, evD (B.dat π) v z) hE (by
      intro z hz
      have hz' : 0 < z.re := hz
      have hθz : -(2 * (1 / ((B.rank π : ℝ) ^ 2 + 1))) < z.re := by linarith
      show (if π = π then z / (z + 1) else 1) * D (sh (off S (B.dat π)) z) (st (off S (B.dat π))) =
        (if π = π then z / (z + 1) else 1) * D (sh (off Sg (B.dat π)) z) (st (off Sg (B.dat π))) *
          exp (∑ v ∈ Sg \ S, evD (B.dat π) v z)
      rw [D_split S Sg hS (B.dat π) z (h1 z hz') (fun v hv => summable_fibre_hermitianTerm (B.dat π) K _ hK hb v (hq v hv) z hθz),
        Complex.exp_sum, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl (fun v _ => D_fib (B.dat π) v z))
  unfold ArtinGalois.PW.DDc
  dsimp only
  rw [dite_zero_apply, dite_zero_apply]
  refine key.trans ?_
  congr 1
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl (fun v hv => ?_)
  rw [← D_fib, sh_zero]

end ArtinGaloisProofs.MeanTestUnramified
