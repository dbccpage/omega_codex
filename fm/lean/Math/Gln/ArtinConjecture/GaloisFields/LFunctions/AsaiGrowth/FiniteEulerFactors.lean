import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.RightHalfPlaneBound
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open ArtinGalois.AW ArtinGalois.AW.Places

theorem place_bar₃ {B : Places} (p : B.P) : pl (bar p) = pl p := by
  by_cases h : B.split p.1.1
  · have hb : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h
    rw [hb]; rfl
  · have hb : bar p = p := dif_neg h
    rw [hb]

theorem deg_bar {B : Places} (p : B.P) : deg (bar p) = deg p := by
  by_cases h : B.split p.1.1
  · have hb : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h
    rw [hb]; rfl
  · have hb : bar p = p := dif_neg h
    rw [hb]

theorem placeNorm_bar₂ {B : Places} (p : B.P) : nm (bar p) = nm p := by
  unfold nm; rw [place_bar₃, deg_bar]

def exS {B : Places} (S : Finset B.V) (c : ℤˣ) (a : B.P → ℂ) (u : ℂ) : ℂ :=
  ((c : ℤ) : ℂ) * (∑' p, if pl p ∈ S then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0) +
    (∑' p, if pl p ∈ S then sh a u p * sh a u (bar p) else 0) / 2

theorem summable_S {B : Places} (h : B.HasBoundedNormMultiplicity) (S : Finset B.V) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun p : B.P => if pl p ∈ S then ((nm p : ℕ) : ℝ) ^ (-ε) else 0) := by
  set r : ℝ := (2 : ℝ) ^ (-ε) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : Summable (fun m : ℕ+ => r ^ (m : ℕ)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective PNat.coe_injective
  have hf : Summable (fun v : B.V => if v ∈ S then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := S) (fun v hv => if_neg hv)
  have hbm : Summable (fun x : Bool × ℕ+ => (1 : ℝ) * r ^ (x.2 : ℕ)) :=
    Summable.mul_of_nonneg (f := fun _ : Bool => (1 : ℝ)) (g := fun m : ℕ+ => r ^ (m : ℕ)) Summable.of_finite hg
      (fun _ => zero_le_one) (fun m => pow_nonneg hr0 _)
  have hall : Summable (fun x : B.V × Bool × ℕ+ => (if x.1 ∈ S then (1 : ℝ) else 0) * ((1 : ℝ) * r ^ (x.2.2 : ℕ))) :=
    Summable.mul_of_nonneg (f := fun v : B.V => if v ∈ S then (1 : ℝ) else 0)
      (g := fun x : Bool × ℕ+ => (1 : ℝ) * r ^ (x.2 : ℕ)) hf hbm
      (fun v => by dsimp only; split_ifs <;> norm_num) (fun x => mul_nonneg zero_le_one (pow_nonneg hr0 _))
  have hsub : Summable (fun p : B.P => (if p.1.1 ∈ S then (1 : ℝ) else 0) * ((1 : ℝ) * r ^ (p.1.2.2 : ℕ))) :=
    hall.comp_injective (i := fun p : B.P => p.1) Subtype.val_injective
  refine hsub.of_nonneg_of_le (fun p => by split_ifs <;> positivity) fun p => ?_
  by_cases hp : pl p ∈ S
  · have hp' : p.1.1 ∈ S := hp
    rw [if_pos hp, if_pos hp', one_mul, one_mul]
    have h2 : (2 : ℝ) ^ (deg p) ≤ (nm p : ℝ) := by
      unfold nm; push_cast; exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h.1 _) _
    calc ((nm p : ℕ) : ℝ) ^ (-ε) ≤ ((2 : ℝ) ^ (deg p)) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
      _ = r ^ (deg p) := by
          rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
      _ = r ^ (p.1.2.2 : ℕ) := rfl
  · rw [if_neg hp]; split_ifs <;> positivity

theorem norm_sh_le' {B : Places} (h : B.HasBoundedNormMultiplicity) (a : B.P → ℂ) (K θ : ℝ) (ha : ∀ p, ‖a p‖ ≤ K * ((nm p : ℕ) : ℝ) ^ (-θ))
    (u : ℂ) (x : ℝ) (hu : x ≤ u.re) (p : B.P) : ‖sh a u p‖ ≤ max K 0 * ((nm p : ℕ) : ℝ) ^ (-(θ + x)) := by
  have hn := placeNorm_pos₃ h p
  have hn1 : (1 : ℝ) ≤ (nm p : ℝ) := by exact_mod_cast hn
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  have h1 : ((nm p : ℕ) : ℝ) ^ (-u.re) ≤ ((nm p : ℕ) : ℝ) ^ (-x) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 : ‖a p‖ ≤ max K 0 * ((nm p : ℕ) : ℝ) ^ (-θ) :=
    (ha p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc ‖a p‖ * ((nm p : ℕ) : ℝ) ^ (-u.re) ≤ (max K 0 * ((nm p : ℕ) : ℝ) ^ (-θ)) * ((nm p : ℕ) : ℝ) ^ (-x) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = max K 0 * ((nm p : ℕ) : ℝ) ^ (-(θ + x)) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity)]; ring_nf

theorem norm_mu_term {B : Places} (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    ‖mu p * sh a u p / (Real.sqrt (deg p) : ℂ)‖ ≤ ‖sh a u p‖ := by
  have hmu : ‖(mu p : ℂ)‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  have hd : (1 : ℝ) ≤ Real.sqrt (deg p) := by
    rw [Real.one_le_sqrt]; exact_mod_cast p.1.2.2.pos
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖mu p‖ * ‖sh a u p‖ / Real.sqrt (deg p) ≤ ‖mu p‖ * ‖sh a u p‖ := div_le_self (by positivity) hd
    _ ≤ 1 * ‖sh a u p‖ := mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
    _ = _ := one_mul _

section ex
variable {B : Places} (h : B.HasBoundedNormMultiplicity) (S : Finset B.V) (c : ℤˣ) (a : B.P → ℂ) (K θ : ℝ)
  (ha : ∀ p, ‖a p‖ ≤ K * ((nm p : ℕ) : ℝ) ^ (-θ))
include h ha

theorem term_bounds (ε : ℝ) (hε : 0 < ε) (u : ℂ) (hu : -θ + ε ≤ u.re) (p : B.P) :
    ‖(if pl p ∈ S then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0)‖ ≤
      max K 0 * (if pl p ∈ S then ((nm p : ℕ) : ℝ) ^ (-ε) else 0) ∧
    ‖(if pl p ∈ S then sh a u p * sh a u (bar p) else 0)‖ ≤
      max K 0 ^ 2 * (if pl p ∈ S then ((nm p : ℕ) : ℝ) ^ (-ε) else 0) := by
  have hb := norm_sh_le' h a K θ ha u (-θ + ε) hu
  have e : θ + (-θ + ε) = ε := by ring
  rw [e] at hb
  have hK : 0 ≤ max K 0 := le_max_right _ _
  split_ifs with hp
  · refine ⟨(norm_mu_term a u p).trans (hb p), ?_⟩
    have hn1 : (1 : ℝ) ≤ (nm (bar p) : ℝ) := by exact_mod_cast placeNorm_pos₃ h (bar p)
    have hq : ((nm (bar p) : ℕ) : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    rw [norm_mul]
    calc ‖sh a u p‖ * ‖sh a u (bar p)‖ ≤ (max K 0 * ((nm p : ℕ) : ℝ) ^ (-ε)) * (max K 0 * 1) :=
          mul_le_mul (hb p) ((hb (bar p)).trans (mul_le_mul_of_nonneg_left hq hK)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · simp

theorem exS_diff : DifferentiableOn ℂ (exS S c a) {u | -θ < u.re} := by
  intro u hu
  have hu' : -θ < u.re := hu
  set ε := (u.re + θ) / 2 with hεd
  have hε : 0 < ε := by rw [hεd]; linarith
  set U : Set ℂ := {z | -θ + ε < z.re} with hUd
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have huU : u ∈ U := by rw [hUd]; show -θ + ε < u.re; rw [hεd]; linarith
  have hsS := summable_S h S hε
  have hterm : ∀ p : B.P, Differentiable ℂ (fun w : ℂ => sh a w p) := by
    intro p
    have hn : ((nm p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (placeNorm_pos₃ h p).ne'
    unfold sh
    exact (differentiable_neg.const_cpow (Or.inl hn)).const_mul _
  have d1 : DifferentiableOn ℂ (fun w => ∑' p, if pl p ∈ S then mu p * sh a w p / (Real.sqrt (deg p) : ℂ) else 0) U := by
    refine differentiableOn_tsum_of_summable_norm (hsS.mul_left (max K 0)) (fun p => ?_) hUo
      (fun p w hw => (term_bounds h S a K θ ha ε hε w (le_of_lt hw) p).1)
    split_ifs
    · exact (((hterm p).const_mul _).div_const _).differentiableOn
    · exact differentiableOn_const _
  have d2 : DifferentiableOn ℂ (fun w => ∑' p, if pl p ∈ S then sh a w p * sh a w (bar p) else 0) U := by
    refine differentiableOn_tsum_of_summable_norm (hsS.mul_left (max K 0 ^ 2)) (fun p => ?_) hUo
      (fun p w hw => (term_bounds h S a K θ ha ε hε w (le_of_lt hw) p).2)
    split_ifs
    · exact ((hterm p).mul (hterm (bar p))).differentiableOn
    · exact differentiableOn_const _
  have dU : DifferentiableOn ℂ (exS S c a) U := by
    unfold exS
    exact (d1.const_mul _).add (d2.div_const _)
  exact (dU.differentiableAt (hUo.mem_nhds huU)).differentiableWithinAt

theorem exS_bound (hθ : 0 < θ) : ∃ C : ℝ, ∀ u : ℂ, -(3 * θ / 4) ≤ u.re → ‖exS S c a u‖ ≤ C := by
  have hε : 0 < θ / 4 := by linarith
  have hsS := summable_S h S hε
  set T := ∑' p : B.P, (if pl p ∈ S then ((nm p : ℕ) : ℝ) ^ (-(θ / 4)) else 0)
  refine ⟨max K 0 * T + max K 0 ^ 2 * T / 2, fun u hu => ?_⟩
  have hu' : -θ + θ / 4 ≤ u.re := by linarith
  have tb := term_bounds h S a K θ ha (θ / 4) hε u hu'
  have s1 := hsS.mul_left (max K 0)
  have s2 := hsS.mul_left (max K 0 ^ 2)
  have n1 : ‖∑' p, (if pl p ∈ S then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0)‖ ≤ max K 0 * T := by
    have hsn := s1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (tb p).1)
    calc _ ≤ _ := norm_tsum_le_tsum_norm hsn
      _ ≤ _ := hsn.tsum_le_tsum (fun p => (tb p).1) s1
      _ = _ := tsum_mul_left
  have n2 : ‖∑' p, (if pl p ∈ S then sh a u p * sh a u (bar p) else 0)‖ ≤ max K 0 ^ 2 * T := by
    have hsn := s2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (tb p).2)
    calc _ ≤ _ := norm_tsum_le_tsum_norm hsn
      _ ≤ _ := hsn.tsum_le_tsum (fun p => (tb p).2) s2
      _ = _ := tsum_mul_left
  have hc : ‖((c : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or c with e | e <;> simp [e]
  unfold exS
  calc _ ≤ ‖((c : ℤ) : ℂ) * ∑' p, (if pl p ∈ S then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0)‖ +
        ‖(∑' p, if pl p ∈ S then sh a u p * sh a u (bar p) else 0) / 2‖ := norm_add_le _ _
    _ = ‖∑' p, (if pl p ∈ S then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0)‖ +
        ‖∑' p, (if pl p ∈ S then sh a u p * sh a u (bar p) else 0)‖ / 2 := by
        rw [norm_mul, hc, one_mul, norm_div]; norm_num
    _ ≤ _ := by linarith
end ex

theorem sh_off {B : Places} (S : Finset B.V) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    sh (off S a) u p = if pl p ∈ S then 0 else sh a u p := by
  unfold sh off; split_ifs <;> simp

theorem tsum_split {B : Places} (S : Finset B.V) (f : B.P → ℂ) (hf : Summable f) :
    ∑' p, f p = (∑' p, if pl p ∈ S then 0 else f p) + ∑' p, if pl p ∈ S then f p else 0 := by
  have h1 : Summable (fun p => if pl p ∈ S then 0 else f p) :=
    (hf.indicator {p | pl p ∉ S}).congr fun p => by by_cases h : pl p ∈ S <;> simp [Set.indicator_apply, h]
  have h2 : Summable (fun p => if pl p ∈ S then f p else 0) :=
    (hf.indicator {p | pl p ∈ S}).congr fun p => by by_cases h : pl p ∈ S <;> simp [Set.indicator_apply, h]
  rw [← h1.tsum_add h2]
  exact tsum_congr fun p => by split_ifs <;> simp

theorem asai_eq_off_mul_exp {B : Base} (S : Finset B.V) (c : ℤˣ) (a : B.P → ℂ) (u : ℂ)
    (h1 : Summable fun p => mu p * sh a u p / (Real.sqrt (deg p) : ℂ))
    (h2 : Summable fun p => sh a u p * sh a u (bar p)) :
    ArtinGalois.AsaiFamilyMasses.Apm c (sh a u) = ArtinGalois.AsaiFamilyMasses.Apm c (sh (off S a) u) * Complex.exp (exS S c a u) := by
  unfold ArtinGalois.AsaiFamilyMasses.Apm exS
  rw [← Complex.exp_add]
  congr 1
  have e1 : (∑' p, mu p * sh (off S a) u p / (Real.sqrt (deg p) : ℂ)) =
      ∑' p, if pl p ∈ S then 0 else mu p * sh a u p / (Real.sqrt (deg p) : ℂ) :=
    tsum_congr fun p => by rw [sh_off]; split_ifs <;> simp
  have e2 : pr (sh (off S a) u) (sh (off S a) u) = ∑' p, if pl p ∈ S then 0 else sh a u p * sh a u (bar p) := by
    unfold pr
    exact tsum_congr fun p => by rw [sh_off, sh_off, place_bar₃]; split_ifs <;> simp
  have e3 : pr (sh a u) (sh a u) = ∑' p, sh a u p * sh a u (bar p) := rfl
  rw [e1, e2, e3, tsum_split S _ h1, tsum_split S _ h2]
  ring

end ArtinGaloisProofs.a12_as
