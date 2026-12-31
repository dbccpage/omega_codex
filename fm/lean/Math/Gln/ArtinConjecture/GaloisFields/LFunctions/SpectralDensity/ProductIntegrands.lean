import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.SumsAndPairing
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B) {m : ℕ} (π : Fin m → B.Form)

def ee (ρ ρ' : B.Form) (z : ℂ) : ℂ := if ρ = ρ' then z else 1
def Dif (v : Fin m → ℂ) : ℂ := ∏ a, ∏ b, if a ≠ b ∧ π a = π b then v a - v b else 1
def RegularisedPairFactor (a b : Fin m) (v : Fin m → ℂ) : ℂ :=
  if B.star (π a) = π b then -DEz W (B.star (π a)) (π b) (-v a - v b)
  else (v a + v b) * DEz W (B.star (π a)) (π b) (-v a - v b)
def cross (a b : Fin m) (v : Fin m → ℂ) : ℂ :=
  DEz W (B.star (π a)) (π b) (-v a - v b) / ee (B.star (π a)) (π b) (-v a - v b)
def DualAsaiPlusFactor (a : Fin m) (v : ℂ) : ℂ := Apm 1 (sh (W.dat (B.star (π a))) (-v))

theorem DE_eq_DEz_div_ee (ρ ρ' : B.Form) (z : ℂ) : ContinuedRankinSelbergFunction W ρ ρ' z = DEz W ρ ρ' z / ee ρ ρ' z := by
  unfold ContinuedRankinSelbergFunction DEz ee
  split <;> rfl

theorem isEntireRankinSelbergExtension_val {ρ ρ' : B.Form} {G : ℂ → ℂ} (h : IsEntireRankinSelbergExtension W ρ ρ' G) {z : ℂ} (hz : 0 < z.re) :
    G z / ee ρ ρ' z = D (sh (W.dat ρ) z) (st (W.dat ρ')) := by
  rw [h.2 z hz]
  have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  unfold ee; split
  · field_simp
  · simp

theorem g0_split (x u : Fin m → ℂ) : g0 x u = exp (∑ a, x a * u a) *
    (2 ^ m * (∏ a, u a) * (∏ a, ∏ b, if a < b then u a + u b else 1) * exp (∑ a, u a ^ 2)) := by
  unfold g0
  have e1 : ∀ a b : Fin m, (if a ≤ b then u a + u b else 1) =
      (if a = b then 2 * u a else 1) * (if a < b then u a + u b else 1) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.le, h.ne]
    · subst h; simp; ring
    · simp [not_le.2 h, h.ne', not_lt.2 h.le]
  simp_rw [e1, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ∑ a, (u a ^ 2 + x a * u a) = ∑ a, x a * u a + ∑ a, u a ^ 2 by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring]
  rw [Complex.exp_add]; ring

theorem prod_ne_pairs (f : Fin m → Fin m → ℂ) :
    (∏ a, ∏ b, if a ≠ b then f a b else 1) = ∏ a, ∏ b, if a < b then f a b * f b a else 1 := by
  have e1 : ∀ a b : Fin m, (if a ≠ b then f a b else 1) = (if a < b then f a b else 1) * (if b < a then f a b else 1) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  simp_rw [e1, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun a b => if b < a then f a b else 1)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  split <;> simp

def pp (f : Fin m → Fin m → ℂ) : ℂ := ∏ a, ∏ b, if a < b then f a b else 1

theorem pairProduct_mul (f g : Fin m → Fin m → ℂ) : pp f * pp g = pp fun a b => f a b * g a b := by
  unfold pp; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  split <;> simp

theorem pairProduct_congr {f g : Fin m → Fin m → ℂ} (h : ∀ a b, a < b → f a b = g a b) : pp f = pp g := by
  unfold pp
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  split
  · exact h a b ‹_›
  · rfl

theorem pairProduct_inv (f : Fin m → Fin m → ℂ) : (pp f)⁻¹ = pp fun a b => (f a b)⁻¹ := by
  unfold pp; rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  split <;> simp

theorem pairProduct_ne_zero (f : Fin m → Fin m → ℂ) (h : ∀ a b, a < b → f a b ≠ 0) : pp f ≠ 0 := by
  unfold pp
  refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b _ => ?_
  split
  · exact h a b ‹_›
  · exact one_ne_zero

theorem norm_sh (hB : B.toPlaces.HasBoundedNormMultiplicity) (d : B.P → ℂ) (u : ℂ) (p : B.P) :
    ‖sh d u p‖ = ‖d p‖ * (nm p : ℝ) ^ (-u.re) := by
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by have := primeNorm_cast_pos hB p; exact_mod_cast this)]
  simp

theorem one_le_primeNorm (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : (1 : ℝ) ≤ nm p := by
  have := (ArtinGaloisProofs.A6Mono.bar_facts hB p).2.2.2
  exact_mod_cast (by omega : 1 ≤ nm p)

theorem summable_norm_sh_and_norm_sh_le (hB : B.toPlaces.HasBoundedNormMultiplicity) {d : B.P → ℂ} {K θ : ℝ} (hK : 0 ≤ K)
    (hd : ∀ p, ‖d p‖ ≤ K * (nm p : ℝ) ^ (-θ)) {x : ℝ} (hx : 1 < θ + x) {u : ℂ} (hu : x ≤ u.re) :
    (Summable fun p => ‖sh d u p‖) ∧ ∀ p, ‖sh d u p‖ ≤ K * (nm p : ℝ) ^ (-(θ + x)) := by
  have hb : ∀ p, ‖sh d u p‖ ≤ K * (nm p : ℝ) ^ (-(θ + x)) := by
    intro p
    rw [norm_sh hB]
    have h1 := one_le_primeNorm hB p
    have h2 : (nm p : ℝ) ^ (-u.re) ≤ (nm p : ℝ) ^ (-x) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    rw [neg_add, Real.rpow_add (by linarith)]
    calc ‖d p‖ * (nm p : ℝ) ^ (-u.re) ≤ (K * (nm p : ℝ) ^ (-θ)) * (nm p : ℝ) ^ (-x) :=
          mul_le_mul (hd p) h2 (by positivity) (by positivity)
      _ = _ := by ring
  exact ⟨Summable.of_nonneg_of_le (fun p => norm_nonneg _) hb
    ((ArtinGaloisProofs.A6Mono.summable_placeNorm_rpow_neg hB (θ + x) hx).mul_left K), hb⟩

theorem rpow_neg_le_one (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) {y : ℝ} (hy : 0 ≤ y) : (nm p : ℝ) ^ (-y) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_primeNorm hB p) (by linarith)

def P0 (γ : Fin m → ℂ → ℂ) (v : Fin m → ℂ) : ℂ :=
  g0 0 v * Dif π v * (∏ a, γ a (v a)) * Apm 1 (∑ a, sh (W.dat (B.star (π a))) (-v a))
def P1 (γ : Fin m → ℂ → ℂ) (v : Fin m → ℂ) : ℂ :=
  2 ^ m * (∏ a, v a * γ a (v a) * DualAsaiPlusFactor W π a (v a)) * pp (fun a b => (v a + v b) * cross W π a b v) * Dif π v
def F1 (g : Fin m → ℂ → ℂ) (v : Fin m → ℂ) : ℂ :=
  2 ^ m * (∏ a, g a (v a)) * pp (fun a b => RegularisedPairFactor W π a b v) * Dif π v

variable {W π}

theorem P0_eq (hB : B.toPlaces.HasBoundedNormMultiplicity) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hd : ∀ a p, ‖W.dat (B.star (π a)) p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (hstar : ∀ a, W.dat (B.star (π a)) = st (W.dat (π a)))
    (hDE : ∀ a b, IsEntireRankinSelbergExtension W (B.star (π a)) (π b) (DEz W (B.star (π a)) (π b)))
    (γ : Fin m → ℂ → ℂ) (v : Fin m → ℂ) (hv : ∀ a, (v a).re ≤ -1 + θ / 2) :
    P0 W π γ v = exp (∑ a, v a ^ 2) * P1 W π γ v := by
  have hs : ∀ a, (Summable fun p => ‖sh (W.dat (B.star (π a))) (-v a) p‖) ∧
      ∀ p, ‖sh (W.dat (B.star (π a))) (-v a) p‖ ≤ K * (nm p : ℝ) ^ (-(θ + (1 - θ / 2))) :=
    fun a => summable_norm_sh_and_norm_sh_le hB hK (hd a) (by linarith) (by simp; linarith [hv a])
  have hsum := asaiProduct_sum hB 1 (fun a => sh (W.dat (B.star (π a))) (-v a)) K (fun a => (hs a).1)
    (fun a p => le_trans ((hs a).2 p) (by
      have := rpow_neg_le_one hB p (y := θ + (1 - θ / 2)) (by linarith)
      nlinarith))
  have hcross : ∀ a b, exp (pr (sh (W.dat (B.star (π a))) (-v a)) (sh (W.dat (B.star (π b))) (-v b))) =
      cross W π a b v := by
    intro a b
    unfold cross
    have hz : 0 < (-v a - v b).re := by simp; linarith [hv a, hv b]
    rw [isEntireRankinSelbergExtension_val W (hDE a b) hz, pairing_shift_shift_eq_add hB, hstar b, show -v a + -v b = -v a - v b by ring]
    rfl
  unfold P0 P1
  rw [hsum, g0_split]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero, one_mul]
  have e1 : (∏ a, ∏ b, if a < b then exp (pr (sh (W.dat (B.star (π a))) (-v a)) (sh (W.dat (B.star (π b))) (-v b))) else 1)
      = pp fun a b => cross W π a b v := by
    unfold pp
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    split
    · exact hcross a b
    · rfl
  rw [e1]
  have e2 : (∏ a, v a * γ a (v a) * DualAsaiPlusFactor W π a (v a)) = (∏ a, v a) * (∏ a, γ a (v a)) * ∏ a, DualAsaiPlusFactor W π a (v a) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have e3 : pp (fun a b => (v a + v b) * cross W π a b v) = (∏ a, ∏ b, if a < b then v a + v b else 1) *
      pp fun a b => cross W π a b v := by
    rw [show (∏ a, ∏ b, if a < b then v a + v b else 1) = pp fun a b => v a + v b from rfl, pairProduct_mul]
  rw [e2, e3]
  unfold DualAsaiPlusFactor
  ring

theorem P1_eq_F1 (γ g : Fin m → ℂ → ℂ) (v : Fin m → ℂ) (hv : ∀ a, -2 < (v a).re ∧ (v a).re < -1 / 2)
    (hg : ∀ a, g a (v a) = v a * γ a (v a) * DualAsaiPlusFactor W π a (v a)) : P1 W π γ v = F1 W π g v := by
  unfold P1 F1
  have e1 : (∏ a, v a * γ a (v a) * DualAsaiPlusFactor W π a (v a)) = ∏ a, g a (v a) :=
    Finset.prod_congr rfl fun a _ => (hg a).symm
  have e2 : pp (fun a b => (v a + v b) * cross W π a b v) = pp fun a b => RegularisedPairFactor W π a b v := by
    refine pairProduct_congr fun a b _ => ?_
    unfold cross RegularisedPairFactor ee
    have hz : -v a - v b ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith [(hv a).2, (hv b).2]
    split
    · field_simp; ring
    · simp
  rw [e1, e2]

variable (W π)
def H0 (u : Fin m → ℂ) : ℂ := g0 0 u * (∏ a, (W.Res (π a) : ℂ)) *
  (∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (u a - u b) else 1) / Apm (-1) (∑ a, sh (W.dat (π a)) (u a))
def rho (g : Fin m → ℂ → ℂ) (u : Fin m → ℂ) : ℂ :=
  (∏ a, g a (u a) / u a * Apm (-1) (sh (W.dat (π a)) (u a)) / (W.Res (π a) : ℂ)) *
    ∏ a, ∏ b, if a < b then pfE W (π a, u a) (π b, u b) else 1
variable {W π}

theorem Dif_eq (u : Fin m → ℂ) : Dif π u = pp fun a b => ee (π a) (π b) (u a - u b) * ee (π b) (π a) (u b - u a) := by
  unfold Dif pp
  rw [← prod_ne_pairs (fun a b => ee (π a) (π b) (u a - u b))]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  unfold ee
  by_cases h1 : a = b
  · simp [h1]
  · by_cases h2 : π a = π b <;> simp [h1, h2]

theorem H0_rho (hB : B.toPlaces.HasBoundedNormMultiplicity) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hd : ∀ a p, ‖W.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (hstar : ∀ a, W.dat (B.star (π a)) = st (W.dat (π a)))
    (hDE2 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (B.star (π b)) (DEz W (π a) (B.star (π b))))
    (g : Fin m → ℂ → ℂ) (u : Fin m → ℂ) (M : ℝ) (hM : 1 ≤ M) (hu : ∀ a, (u a).re = M)
    (hRes : ∀ a, (W.Res (π a) : ℂ) ≠ 0) (hnz : ∀ a b, a ≠ b → DEz W (π a) (π b) (u a - u b) ≠ 0)
    (hoff : ∀ a b, a ≠ b → π a = π b → u a ≠ u b) :
    H0 W π u * rho W π g u = exp (∑ a, u a ^ 2) * F1 W π g u := by
  have hs : ∀ a, (Summable fun p => ‖sh (W.dat (π a)) (u a) p‖) ∧
      ∀ p, ‖sh (W.dat (π a)) (u a) p‖ ≤ K * (nm p : ℝ) ^ (-(θ + M)) :=
    fun a => summable_norm_sh_and_norm_sh_le hB hK (hd a) (by linarith) (le_of_eq (hu a).symm)
  have hsum := asaiProduct_sum hB (-1) (fun a => sh (W.dat (π a)) (u a)) K (fun a => (hs a).1)
    (fun a p => le_trans ((hs a).2 p) (by
      have := rpow_neg_le_one hB p (y := θ + M) (by linarith)
      nlinarith))
  have hu0 : ∀ a, u a ≠ 0 := fun a h0 => by have := hu a; rw [h0] at this; simp at this; linarith
  have hE : ∀ a b, exp (pr (sh (W.dat (π a)) (u a)) (sh (W.dat (π b)) (u b))) =
      ContinuedRankinSelbergFunction W (π a) (B.star (π b)) (u a + u b) := by
    intro a b
    have hz : 0 < (u a + u b).re := by simp [hu a, hu b]; linarith
    rw [DE_eq_DEz_div_ee, isEntireRankinSelbergExtension_val W (hDE2 a b) hz, hstar b, ArtinGaloisProofs.A6Symm.st_st, pairing_shift_shift_eq_add hB]
    rfl
  have hA : ∀ a, Apm (-1) (sh (W.dat (π a)) (u a)) ≠ 0 := fun a => Complex.exp_ne_zero _
  unfold H0 rho F1
  rw [hsum, g0_split, Dif_eq, prod_ne_pairs]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero, one_mul]
  have eS : (∏ a, u a) * (∏ a, (W.Res (π a) : ℂ)) * (∏ a, Apm (-1) (sh (W.dat (π a)) (u a)))⁻¹ *
      (∏ a, g a (u a) / u a * Apm (-1) (sh (W.dat (π a)) (u a)) / (W.Res (π a) : ℂ)) = ∏ a, g a (u a) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    field_simp [hu0 a, hRes a, hA a]
  have eP : (pp fun a b => u a + u b) * (pp fun a b => DEz W (π a) (π b) (u a - u b) * DEz W (π b) (π a) (u b - u a)) *
      (pp fun a b => exp (pr (sh (W.dat (π a)) (u a)) (sh (W.dat (π b)) (u b))))⁻¹ *
      (pp fun a b => pfE W (π a, u a) (π b, u b)) =
      pp fun a b => RegularisedPairFactor W π a b u * (ee (π a) (π b) (u a - u b) * ee (π b) (π a) (u b - u a)) := by
    rw [pairProduct_inv, pairProduct_mul, pairProduct_mul, pairProduct_mul]
    refine pairProduct_congr fun a b hab => ?_
    have hne : a ≠ b := hab.ne
    have hee1 : ee (π a) (π b) (u a - u b) ≠ 0 := by
      unfold ee; split
      · exact sub_ne_zero.2 (hoff a b hne ‹_›)
      · exact one_ne_zero
    have hee2 : ee (π b) (π a) (u b - u a) ≠ 0 := by
      unfold ee; split
      · exact sub_ne_zero.2 (hoff b a hne.symm ‹_›)
      · exact one_ne_zero
    have hz1 := hnz a b hne
    have hz2 := hnz b a hne.symm
    have hpr := hE a b
    have hpr0 : ContinuedRankinSelbergFunction W (π a) (B.star (π b)) (u a + u b) ≠ 0 := by rw [← hpr]; exact Complex.exp_ne_zero _
    have hs0 : -u a - u b ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [hu a, hu b] at this; linarith
    unfold pfE
    simp only
    rw [hpr, DE_eq_DEz_div_ee W (π a) (π b), DE_eq_DEz_div_ee W (π b) (π a), DE_eq_DEz_div_ee W (B.star (π a)) (π b)]
    unfold RegularisedPairFactor
    unfold ee at hee1 hee2 ⊢
    split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> field_simp <;> ring
  have hAne : (∏ i, Apm (-1) (sh (W.dat (π i)) (u i))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hA a
  have hBne : (pp fun a b => exp (pr (sh (W.dat (π a)) (u a)) (sh (W.dat (π b)) (u b)))) ≠ 0 :=
    pairProduct_ne_zero _ fun a b _ => Complex.exp_ne_zero _
  rw [← eS]
  conv_rhs => rw [mul_assoc (2 ^ m * _), pairProduct_mul, ← eP]
  unfold pp at hBne ⊢
  field_simp

end ArtinGaloisProofs.a12_s4
