import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.TowerInduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.PlusPolynomialBound
set_option autoImplicit false
open NumberField Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW.Places

theorem th_pos (r : ℕ) : 0 < th (r + 1) := by rw [th]; positivity

theorem th_le (r : ℕ) : th (r + 1) ≤ 1 / 2 := by
  rw [th]; apply one_div_le_one_div_of_le (by norm_num); push_cast; nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]

theorem bd_mono {a b X p q : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) (hX : 1 ≤ X) (hpq : p ≤ q) : a * X ^ p ≤ b * X ^ q :=
  (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg (by linarith) _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hpq) hb)

theorem chi_bar {B : Places} (u : B.V → Circle) (p : B.P) :
    (if B.split (pl p) then (if p.1.2.1 then star (u (pl p) : ℂ) else u (pl p)) else -1) *
      (if B.split (pl (bar p)) then (if (bar p).1.2.1 then star (u (pl (bar p)) : ℂ) else u (pl (bar p))) else -1) = 1 := by
  rcases p with ⟨⟨v, b, m⟩, hp⟩
  by_cases hs : B.split v
  · have e1 : pl (bar ⟨(v, b, m), hp⟩ : B.P) = v := by simp [pl, bar, hs]
    have e2 : (bar ⟨(v, b, m), hp⟩ : B.P).1.2.1 = !b := by simp [bar, hs]
    rw [e1, e2]
    have e3 : pl (⟨(v, b, m), hp⟩ : B.P) = v := rfl
    rw [e3]
    simp only [hs, if_true]
    cases b
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
      rw [Complex.star_def, Complex.mul_conj', Circle.norm_coe]; simp
    · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
      rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; simp
  · have e1 : (bar ⟨(v, b, m), hp⟩ : B.P) = ⟨(v, b, m), hp⟩ := by unfold bar; exact dif_neg hs
    rw [e1]
    have e3 : pl (⟨(v, b, m), hp⟩ : B.P) = v := rfl
    rw [e3]; simp [hs]

theorem mul_conjugate_eq_of_twist {B : Places} (u : B.V → Circle) (a b : B.P → ℂ) (p : B.P)
    (h1 : b p = (if B.split (pl p) then (if p.1.2.1 then star (u (pl p) : ℂ) else u (pl p)) else -1) ^ deg p * a p)
    (h2 : b (bar p) = (if B.split (pl (bar p)) then (if (bar p).1.2.1 then star (u (pl (bar p)) : ℂ)
      else u (pl (bar p))) else -1) ^ deg (bar p) * a (bar p)) :
    a p * a (bar p) = b p * b (bar p) := by
  have hχ := chi_bar u p
  rw [h1, h2, deg_bar]
  have h3 : (if B.split (pl p) then (if p.1.2.1 then star (u (pl p) : ℂ) else u (pl p)) else -1) ^ deg p *
      (if B.split (pl (bar p)) then (if (bar p).1.2.1 then star (u (pl (bar p)) : ℂ) else u (pl (bar p))) else -1) ^ deg p
        = 1 := by rw [← mul_pow, hχ, one_pow]
  linear_combination (-(a p * a (bar p))) * h3

section
variable (ha : Ana) (r : ℕ) {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K]
    [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hb : BaseField k)
include ha hb

theorem right_poly : ∃ L₁ : ℝ, ∀ (Tw : Tower2 k) (n : ℕ) (c : ℤˣ) (π : Form k), (base T).rank π = r + 1 →
    ∀ w : ℂ, 1 - th (r + 1) / 2 ≤ w.re →
      ‖AsC (W0 T Tw n gc) c π w‖ ≤ Real.exp L₁ * ((base T).cond π * (1 + ‖w‖)) ^ (1 : ℝ) := by
  have hq : ∀ v, 2 ≤ (base T).q v := (ha.pl k).1
  obtain ⟨M, hM⟩ := (ha.pl k).2
  obtain ⟨KB, hKB⟩ := (ha.b41 k k' L K hS T gc hb).1 (r + 1)
  set θ := th (r + 1) with hθdef
  have hθ : 0 < θ := th_pos r
  have hθ2 : θ ≤ 1 / 2 := th_le r
  set K₀ := max KB 0 with hK₀
  set Lx := (K₀ + K₀ ^ 2) * ∑' p : (base T).P, (nm p : ℝ) ^ (-(1 + θ / 2)) with hLx
  refine ⟨Lx, fun Tw n c π hπ w hw => ?_⟩
  have hx : ∀ p, ‖(base T).dat π p‖ ≤ K₀ * (nm p : ℝ) ^ (-θ) := fun p =>
    (hKB π p (le_of_eq hπ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hd := off_bd (W0 T Tw n gc).S _ (le_max_right _ _) hx
  obtain ⟨-, hbd⟩ := series_right hq M hM hθ (le_max_right _ _) hd c
  obtain ⟨-, hA2⟩ := asc_eq (ha.as k k' L K hS T gc hb Tw n c π).1
  rw [hA2 w (by linarith), asaiProduct_shift_eq_exp, norm_mul, Complex.norm_exp, Real.rpow_one]
  have hc1 : 1 ≤ (base T).cond π := ArtinGaloisProofs.a12_s3a.condGe k k' L K hS T π
  have h1 : ‖w‖ ≤ (base T).cond π * (1 + ‖w‖) := by nlinarith [norm_nonneg w]
  have h2 : Real.exp (hh c ((W0 T Tw n gc).dat π) w).re ≤ Real.exp Lx :=
    Real.exp_le_exp.mpr ((re_le_norm _).trans (hbd w hw))
  calc ‖w‖ * Real.exp (hh c ((W0 T Tw n gc).dat π) w).re ≤ ((base T).cond π * (1 + ‖w‖)) * Real.exp Lx :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = Real.exp Lx * ((base T).cond π * (1 + ‖w‖)) := by ring

theorem plus_full (Tw : Tower2 k) (n : ℕ) (A A' : ℝ) (hgood : ArtinGaloisProofs.a12_s3a.Good T gc Tw n r A A') :
    ∃ B B' : ℝ, 0 ≤ B ∧ 0 ≤ B' ∧ ∀ π : Form k, (base T).rank π = r + 1 → ∀ w : ℂ, -(th (r + 1) / 2) ≤ w.re →
      ‖AsC (W0 T Tw n gc) 1 π w‖ ≤ B * ((base T).cond π * (1 + ‖w‖)) ^ B' := by
  obtain ⟨B₁, B₁', hB₁', hP⟩ := plus_poly ha r T gc hb Tw n A A' hgood
  obtain ⟨L₁, hR⟩ := right_poly ha r T gc hb
  refine ⟨max B₁ (Real.exp L₁), max B₁' 1, le_trans (Real.exp_pos _).le (le_max_right _ _),
    le_trans zero_le_one (le_max_right _ _), fun π hπ w hw => ?_⟩
  have hc1 : 1 ≤ (base T).cond π := ArtinGaloisProofs.a12_s3a.condGe k k' L K hS T π
  have hX : 1 ≤ (base T).cond π * (1 + ‖w‖) := one_le_mul_of_one_le_of_one_le hc1 (by linarith [norm_nonneg w])
  have hM0 : 0 ≤ max B₁ (Real.exp L₁) := le_trans (Real.exp_pos _).le (le_max_right _ _)
  by_cases h : w.re ≤ 1 - th (r + 1) / 2
  · exact (hP π hπ w hw h).trans (bd_mono (le_max_left _ _) hM0 hX (le_max_left _ _))
  · exact (hR Tw n 1 π hπ w (le_of_lt (not_le.mp h))).trans (bd_mono (le_max_right _ _) hM0 hX (le_max_right _ _))

set_option maxHeartbeats 800000 in
theorem minus_full (Tw : Tower2 k) (n : ℕ) (A A' : ℝ) (hgood : ArtinGaloisProofs.a12_s3a.Good T gc Tw n r A A') :
    ∃ B B' : ℝ, 0 ≤ B' ∧ ∀ π : Form k, (base T).rank π = r + 1 → ∀ w : ℂ, -(th (r + 1) / 2) ≤ w.re →
      ‖AsC (W0 T Tw n gc) (-1) π w‖ ≤ B * ((base T).cond π * (1 + ‖w‖)) ^ B' := by
  obtain ⟨Bp, Bp', hBp, hBp', hP⟩ := plus_full ha r T gc hb Tw n A A' hgood
  obtain ⟨u, P, hTw⟩ := ha.tw k k' L K hS T gc hb
  obtain ⟨Ct, hCt⟩ := hTw (r + 1)
  have hq : ∀ v, 2 ≤ (base T).q v := (ha.pl k).1
  obtain ⟨M, hM⟩ := (ha.pl k).2
  obtain ⟨KB, hKB⟩ := (ha.b41 k k' L K hS T gc hb).1 (r + 1)
  set θ := th (r + 1) with hθdef
  have hθ : 0 < θ := th_pos r
  set K₀ := max KB 0 with hK₀
  have hK0 : 0 ≤ K₀ := le_max_right _ _
  set F := (W0 T Tw n gc).S ∪ P with hF
  set Z := ∑' p : (base T).P, (if pl p ∈ F then (nm p : ℝ) ^ (-(θ / 4)) else 0) with hZ
  set LF := 2 * (K₀ + K₀ ^ 2) * Z with hLF
  set Cp := max Ct 1 with hCp
  have hC1 : 1 ≤ Cp := le_max_right _ _
  refine ⟨Real.exp LF * (Bp * Cp ^ Bp'), Cp * Bp', by positivity, fun π hπ w hw => ?_⟩
  obtain ⟨π'', hrk'', hcond'', hdat''⟩ := hCt π (le_of_eq hπ)
  have hπ'' : (base T).rank π'' = r + 1 := by rw [hrk'', hπ]
  have hθeq : ∀ ρ : Form k, (base T).rank ρ = r + 1 → -1 / (((base T).rank ρ : ℝ) ^ 2 + 1) ≤ -(3 * θ / 4) := by
    intro ρ hρ; rw [hρ, hθdef, th, neg_div]; have := th_pos r; rw [th] at this; linarith
  have hbd : ∀ ρ : Form k, (base T).rank ρ = r + 1 → ∀ p, ‖(base T).dat ρ p‖ ≤ K₀ * (nm p : ℝ) ^ (-θ) := fun ρ hρ p =>
    (hKB ρ p (le_of_eq hρ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hrel : ∀ p, pl p ∉ F → (((-1 : ℤˣ) : ℤ) : ℂ) * mu p * (W0 T Tw n gc).dat π p =
      (((1 : ℤˣ) : ℤ) : ℂ) * mu p * (W0 T Tw n gc).dat π'' p ∧
      (W0 T Tw n gc).dat π p * (W0 T Tw n gc).dat π (bar p) =
        (W0 T Tw n gc).dat π'' p * (W0 T Tw n gc).dat π'' (bar p) := by
    intro p hp
    have h1 : pl p ∉ (W0 T Tw n gc).S := fun h => hp (Finset.mem_union_left _ h)
    have h2 : pl p ∉ P := fun h => hp (Finset.mem_union_right _ h)
    have h1' : pl (bar p) ∉ (W0 T Tw n gc).S := by rw [place_conjugate_prime]; exact h1
    have h2' : pl (bar p) ∉ P := by rw [place_conjugate_prime]; exact h2
    have ea : (W0 T Tw n gc).dat π p = (base T).dat π p := by simp [TowerWithFamilies.dat, off, h1]
    have eb : (W0 T Tw n gc).dat π'' p = (base T).dat π'' p := by simp [TowerWithFamilies.dat, off, h1]
    have ea' : (W0 T Tw n gc).dat π (bar p) = (base T).dat π (bar p) := by simp [TowerWithFamilies.dat, off, h1']
    have eb' : (W0 T Tw n gc).dat π'' (bar p) = (base T).dat π'' (bar p) := by simp [TowerWithFamilies.dat, off, h1']
    have hd2 : ∀ q : (base T).P, pl q ∉ P → (base T).dat π'' q =
        (if (base T).split (pl q) then (if q.1.2.1 then star (u (pl q) : ℂ) else u (pl q)) else -1) ^ deg q *
          (base T).dat π q := fun q hq => hdat'' q hq
    rw [ea, eb, ea', eb']
    refine ⟨?_, mul_conjugate_eq_of_twist u _ _ p (hd2 p h2) (hd2 (bar p) h2')⟩
    rw [hd2 p h2]
    by_cases hmu : ¬(base T).split (pl p) ∧ Odd (deg p)
    · have hmu1 : mu p = 1 := by unfold mu; rw [if_pos hmu]
      rw [hmu1, if_neg hmu.1, Odd.neg_one_pow hmu.2]; simp
    · have hmu0 : mu p = 0 := by unfold mu; rw [if_neg hmu]
      rw [hmu0]; simp
  have htr := asc_transfer hq M hM hθ hK0 (ha.as k k' L K hS T gc hb Tw n (-1) π).1
    (ha.as k k' L K hS T gc hb Tw n 1 π'').1 (hθeq π hπ) (hθeq π'' hπ'')
    (off_bd _ _ hK0 (hbd π hπ)) (off_bd _ _ hK0 (hbd π'' hπ'')) F hrel w (by linarith)
  have hEb := (series_fin hq hθ hK0 (off_bd (W0 T Tw n gc).S _ hK0 (hbd π hπ))
    (off_bd (W0 T Tw n gc).S _ hK0 (hbd π'' hπ'')) F (-1) 1).2 w (by linarith)
  rw [htr, norm_mul, Complex.norm_exp]
  have hex := Real.exp_le_exp.mpr ((re_le_norm _).trans hEb)
  have hc1 : 1 ≤ (base T).cond π := ArtinGaloisProofs.a12_s3a.condGe k k' L K hS T π
  have hc1'' : 1 ≤ (base T).cond π'' := ArtinGaloisProofs.a12_s3a.condGe k k' L K hS T π''
  set X := (base T).cond π * (1 + ‖w‖) with hXdef
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hc1 (by linarith [norm_nonneg w])
  have hw1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  have hX'' : (base T).cond π'' * (1 + ‖w‖) ≤ Cp * X ^ Cp := by
    have a1 : (base T).cond π'' ≤ Cp * (base T).cond π ^ Cp :=
      hcond''.trans (bd_mono (le_max_left _ _) (by linarith) hc1 (le_max_left _ _))
    have a2 : 1 + ‖w‖ ≤ (1 + ‖w‖) ^ Cp := by
      calc 1 + ‖w‖ = (1 + ‖w‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 + ‖w‖) ^ Cp := Real.rpow_le_rpow_of_exponent_le hw1 hC1
    calc (base T).cond π'' * (1 + ‖w‖) ≤ (Cp * (base T).cond π ^ Cp) * (1 + ‖w‖) ^ Cp :=
          mul_le_mul a1 a2 (by linarith) (by positivity)
      _ = Cp * X ^ Cp := by rw [hXdef, Real.mul_rpow (by linarith) (by linarith)]; ring
  have hpb := hP π'' hπ'' w hw
  have hpow : ((base T).cond π'' * (1 + ‖w‖)) ^ Bp' ≤ Cp ^ Bp' * X ^ (Cp * Bp') := by
    calc ((base T).cond π'' * (1 + ‖w‖)) ^ Bp' ≤ (Cp * X ^ Cp) ^ Bp' :=
          Real.rpow_le_rpow (by positivity) hX'' hBp'
      _ = Cp ^ Bp' * X ^ (Cp * Bp') := by
          rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by linarith)]
  calc ‖AsC (W0 T Tw n gc) 1 π'' w‖ * Real.exp (FinitePlacesExponent F (-1) 1 ((W0 T Tw n gc).dat π) ((W0 T Tw n gc).dat π'') w).re
      ≤ (Bp * (Cp ^ Bp' * X ^ (Cp * Bp'))) * Real.exp LF :=
        mul_le_mul (hpb.trans (mul_le_mul_of_nonneg_left hpow hBp)) hex (Real.exp_pos _).le (by positivity)
    _ = Real.exp LF * (Bp * Cp ^ Bp') * X ^ (Cp * Bp') := by ring
end

theorem poly : ArtinGaloisProofs.a12_s3a.Poly := by
  intro ha r k _ _ k' L K _ _ hS T gc hb Tw n A A' hgood
  obtain ⟨B₁, B₁', hB₁, hB₁', hP⟩ := plus_full ha r T gc hb Tw n A A' hgood
  obtain ⟨B₂, B₂', hB₂', hN⟩ := minus_full ha r T gc hb Tw n A A' hgood
  refine ⟨max B₁ B₂, max B₁' B₂', fun c π hπ w hw => ?_⟩
  have e : -1 / (2 * ((((r + 1 : ℕ) : ℝ)) ^ 2 + 1)) = -(th (r + 1) / 2) := by rw [th]; field_simp
  rw [e] at hw
  have hc1 : 1 ≤ (base T).cond π := ArtinGaloisProofs.a12_s3a.condGe k k' L K hS T π
  have hX : 1 ≤ (base T).cond π * (1 + ‖w‖) := one_le_mul_of_one_le_of_one_le hc1 (by linarith [norm_nonneg w])
  have hM0 : 0 ≤ max B₁ B₂ := le_trans hB₁ (le_max_left _ _)
  rcases Int.units_eq_one_or c with rfl | rfl
  · exact (hP π hπ w hw).trans (bd_mono (le_max_left _ _) hM0 hX (le_max_left _ _))
  · exact (hN π hπ w hw).trans (bd_mono (le_max_right _ _) hM0 hX (le_max_right _ _))

end ArtinGaloisProofs.a12_s3a
