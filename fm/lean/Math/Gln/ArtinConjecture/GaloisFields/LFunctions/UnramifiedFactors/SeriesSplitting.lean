import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {B : Base}

theorem place_conjugate₂ (p : B.P) : pl (bar p) = pl p := by
  obtain ⟨⟨v, b, m⟩, hp⟩ := p
  by_cases h : B.split v <;> simp [bar, pl, h]

theorem deg_bar (p : B.P) : deg (bar p) = deg p := by
  obtain ⟨⟨v, b, m⟩, hp⟩ := p
  by_cases h : B.split v <;> simp [bar, deg, h]

theorem primeNorm_conjugate (p : B.P) : nm (bar p) = nm p := by
  unfold nm; rw [place_conjugate₂, deg_bar]

theorem bar_bar (p : B.P) : bar (bar p) = p := by
  obtain ⟨⟨v, b, m⟩, hp⟩ := p
  by_cases h : B.split v <;> simp [bar, h] <;> exact Subtype.ext rfl

theorem summable_fibre_side_pow_deg (v : B.V) (b : Bool) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : B.P => if pl p = v ∧ p.1.2.1 = b then r ^ deg p else 0) := by
  have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  let s : Set B.P := {p | pl p = v ∧ p.1.2.1 = b}
  let ι : s → ℕ := fun p => deg p.1
  have hι : Function.Injective ι := by
    intro x y hxy
    have hx : pl x.1 = v ∧ x.1.1.2.1 = b := x.2
    have hy : pl y.1 = v ∧ y.1.1.2.1 = b := y.2
    have h3 : x.1.1.2.2 = y.1.1.2.2 := PNat.coe_inj.mp hxy
    have h1 : x.1.1.1 = y.1.1.1 := hx.1.trans hy.1.symm
    have h2 : x.1.1.2.1 = y.1.1.2.1 := hx.2.trans hy.2.symm
    exact Subtype.ext (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)))
  have hs : Summable ((fun n : ℕ => r ^ n) ∘ ι) := hg.comp_injective hι
  have hs' : Summable (Set.indicator s (fun p => r ^ deg p)) := by
    rw [← summable_subtype_iff_indicator]; exact hs
  refine hs'.congr (fun p => ?_)
  by_cases hp : pl p = v ∧ p.1.2.1 = b
  · rw [if_pos hp, Set.indicator_of_mem (show p ∈ s from hp)]
  · rw [if_neg hp, Set.indicator_of_notMem (show p ∉ s from hp)]

theorem summable_fibre_primeNorm_rpow_neg (v : B.V) (hq : 1 < B.q v) (ε : ℝ) (hε : 0 < ε) :
    Summable (fun p : B.P => if pl p = v then ((nm p : ℝ) ^ (-ε)) else 0) := by
  have hq' : (1 : ℝ) < (B.q v : ℝ) := Nat.one_lt_cast.mpr hq
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (B.q v : ℝ) ^ (-ε) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.rpow_nonneg (by linarith) _
  have hr1 : r < 1 := hr ▸ Real.rpow_lt_one_of_one_lt_of_neg hq' (by linarith)
  have he : ∀ p : B.P, pl p = v → ((nm p : ℝ) ^ (-ε)) = r ^ deg p := by
    intro p hp
    unfold nm
    rw [hp, hr, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      ← Real.rpow_mul (by linarith), mul_comm]
  refine ((summable_fibre_side_pow_deg v true r hr0 hr1).add (summable_fibre_side_pow_deg v false r hr0 hr1)).congr (fun p => ?_)
  by_cases hp : pl p = v
  · rw [if_pos hp, he p hp]
    cases hb : p.1.2.1 <;> simp [hp]
  · simp [hp]

end ArtinGaloisProofs.MeanTestUnramified

namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses
variable {B : Base}

theorem one_le_primeNorm_of_one_lt_card (p : B.P) (hq : 1 < B.q (pl p)) : (1 : ℝ) ≤ (nm p : ℝ) := by
  unfold nm
  exact_mod_cast Nat.one_le_pow _ _ (by omega)

theorem summable_fibre_const_mul_primeNorm_rpow_neg (v : B.V) (hq : 1 < B.q v) (M ε : ℝ) (hε : 0 < ε) :
    Summable (fun p : B.P => if pl p = v then M * (nm p : ℝ) ^ (-ε) else 0) :=
  ((summable_fibre_primeNorm_rpow_neg v hq ε hε).mul_left M).congr (fun p => by simp only [mul_ite, mul_zero])

theorem summable_fibre_series_of_bound (v : B.V) (hq : 1 < B.q v) (x0 M lam : ℝ) (hlam : 0 < lam) (F : B.P → ℂ → ℂ)
    (hb : ∀ p u, x0 < u.re → ‖F p u‖ ≤ if pl p = v then M * (nm p : ℝ) ^ (-(lam * (u.re - x0))) else 0)
    (u : ℂ) (hu : x0 < u.re) : Summable (fun p => F p u) :=
  Summable.of_norm_bounded (summable_fibre_const_mul_primeNorm_rpow_neg v hq M _ (mul_pos hlam (sub_pos.mpr hu))) (fun p => hb p u hu)

theorem diff_F (v : B.V) (hq : 1 < B.q v) (x0 M lam : ℝ) (hM : 0 ≤ M) (hlam : 0 < lam) (F : B.P → ℂ → ℂ)
    (hF : ∀ p, Differentiable ℂ (F p))
    (hb : ∀ p u, x0 < u.re → ‖F p u‖ ≤ if pl p = v then M * (nm p : ℝ) ^ (-(lam * (u.re - x0))) else 0) :
    DifferentiableOn ℂ (fun u => ∑' p, F p u) {u | x0 < u.re} := by
  intro u0 hu0
  have hu0' : x0 < u0.re := hu0
  have hd : 0 < u0.re - x0 := sub_pos.mpr hu0'
  have hε : 0 < lam * (u0.re - x0) / 2 := by positivity
  let U : Set ℂ := {u | x0 + (u0.re - x0) / 2 < u.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hmem : u0 ∈ U := by show x0 + (u0.re - x0) / 2 < u0.re; linarith
  have hDU : DifferentiableOn ℂ (fun u => ∑' p, F p u) U := by
    refine differentiableOn_tsum_of_summable_norm (summable_fibre_const_mul_primeNorm_rpow_neg v hq M _ hε) (fun p => (hF p).differentiableOn) hU ?_
    intro p w hw
    have hw' : x0 + (u0.re - x0) / 2 < w.re := hw
    have hx : x0 < w.re := by linarith
    refine (hb p w hx).trans ?_
    by_cases hp : pl p = v
    · rw [if_pos hp, if_pos hp]
      have h1 : (1 : ℝ) ≤ (nm p : ℝ) := one_le_primeNorm_of_one_lt_card p (hp ▸ hq)
      have h2 : -(lam * (w.re - x0)) ≤ -(lam * (u0.re - x0) / 2) := by
        have : lam * ((u0.re - x0) / 2) ≤ lam * (w.re - x0) := mul_le_mul_of_nonneg_left (by linarith) hlam.le
        linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 h2) hM
    · rw [if_neg hp, if_neg hp]
  exact (hDU.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

end ArtinGaloisProofs.MeanTestUnramified

namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses
variable {B : Base}

theorem tsum_split (S Sg : Finset B.V) (hS : S ⊆ Sg) (h : B.P → ℂ)
    (hs : Summable (fun p => if pl p ∈ S then 0 else h p))
    (hf : ∀ v ∈ Sg \ S, Summable (fun p => if pl p = v then h p else 0)) :
    ∑' p, (if pl p ∈ S then 0 else h p) =
      ∑' p, (if pl p ∈ Sg then 0 else h p) + ∑ v ∈ Sg \ S, ∑' p, (if pl p = v then h p else 0) := by
  have hpt : ∀ p, (if pl p ∈ S then 0 else h p) =
      (if pl p ∈ Sg then 0 else h p) + ∑ v ∈ Sg \ S, (if pl p = v then h p else 0) := by
    intro p
    rw [Finset.sum_ite_eq]
    by_cases h1 : pl p ∈ S
    · have h2 : pl p ∈ Sg := hS h1
      simp [h1, h2]
    · by_cases h2 : pl p ∈ Sg
      · simp [h1, h2]
      · simp [h1, h2]
  have hsumF : Summable (fun p => ∑ v ∈ Sg \ S, (if pl p = v then h p else 0)) := summable_sum hf
  have hSg : Summable (fun p => if pl p ∈ Sg then 0 else h p) :=
    (hs.sub hsumF).congr (fun p => by rw [hpt p]; ring)
  rw [tsum_congr hpt, hSg.tsum_add hsumF, Summable.tsum_finsetSum hf]

theorem linearTerm_off_eq_ite (S : Finset B.V) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    mu p * sh (off S a) u p / (Real.sqrt (deg p) : ℂ) = if pl p ∈ S then 0 else mu p * sh a u p / (Real.sqrt (deg p) : ℂ) := by
  unfold sh off; split_ifs <;> simp

theorem off_term2 (S : Finset B.V) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    sh (off S a) u p * sh (off S a) u (bar p) = if pl p ∈ S then 0 else sh a u p * sh a u (bar p) := by
  unfold sh off; rw [place_conjugate₂]; split_ifs <;> simp

theorem linearTerm_fibre_eq_ite (v : B.V) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    mu p * sh (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) u p / (Real.sqrt (deg p) : ℂ) =
      if pl p = v then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0 := by
  unfold sh ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib; split_ifs <;> simp

theorem fib_term2 (v : B.V) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    sh (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) u p * sh (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) u (bar p) =
      if pl p = v then sh a u p * sh a u (bar p) else 0 := by
  unfold sh ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib; rw [place_conjugate₂]; split_ifs <;> simp

theorem hermitianTerm_off_eq_ite (S : Finset B.V) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    sh (off S a) u p * st (off S a) (bar p) = if pl p ∈ S then 0 else sh a u p * conj (a p) := by
  unfold sh st off; rw [bar_bar]; split_ifs <;> simp

theorem hermitianTerm_fibre_eq_ite (v : B.V) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    sh (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) u p * st (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) (bar p) =
      if pl p = v then sh a u p * conj (a p) else 0 := by
  unfold sh st ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib; rw [bar_bar]; split_ifs <;> simp

theorem asaiProduct_off_eq_mul_prod_sdiff (S Sg : Finset B.V) (hS : S ⊆ Sg) (c : ℤˣ) (a : B.P → ℂ) (u : ℂ)
    (h1 : Summable (fun p => if pl p ∈ S then 0 else mu p * sh a u p / (Real.sqrt (deg p) : ℂ)))
    (h2 : Summable (fun p => if pl p ∈ S then 0 else sh a u p * sh a u (bar p)))
    (f1 : ∀ v ∈ Sg \ S, Summable (fun p => if pl p = v then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0))
    (f2 : ∀ v ∈ Sg \ S, Summable (fun p => if pl p = v then sh a u p * sh a u (bar p) else 0)) :
    Apm c (sh (off S a) u) = Apm c (sh (off Sg a) u) * ∏ v ∈ Sg \ S, Apm c (sh (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) u) := by
  unfold Apm pr
  simp only [linearTerm_off_eq_ite, off_term2, linearTerm_fibre_eq_ite, fib_term2]
  rw [tsum_split S Sg hS _ h1 f1, tsum_split S Sg hS _ h2 f2, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

theorem D_split (S Sg : Finset B.V) (hS : S ⊆ Sg) (a : B.P → ℂ) (u : ℂ)
    (h1 : Summable (fun p => if pl p ∈ S then 0 else sh a u p * conj (a p)))
    (f1 : ∀ v ∈ Sg \ S, Summable (fun p => if pl p = v then sh a u p * conj (a p) else 0)) :
    D (sh (off S a) u) (st (off S a)) =
      D (sh (off Sg a) u) (st (off Sg a)) * ∏ v ∈ Sg \ S, D (sh (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) u) (st (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a)) := by
  unfold D pr
  simp only [hermitianTerm_off_eq_ite, hermitianTerm_fibre_eq_ite]
  rw [tsum_split S Sg hS _ h1 f1, ← Complex.exp_sum, ← Complex.exp_add]

end ArtinGaloisProofs.MeanTestUnramified
