import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_l6h
open ArtinGalois.AW ArtinGalois.AW.Places

theorem sh_bound {B : Base} (W : TowerWithFamilies B) (π : B.Form) (K θ e : ℝ) (p : B.P) (hq : 1 ≤ (nm p : ℝ))
    (hπ : ‖B.dat π p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (u : ℂ) (hu : -u.re ≤ e) :
    ‖sh (W.dat π) u p‖ ≤ K * (nm p : ℝ) ^ (-θ + e) := by
  have hpos : 0 < nm p := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have hoff : ‖W.dat π p‖ ≤ ‖B.dat π p‖ := by
    unfold TowerWithFamilies.dat off; split_ifs <;> simp
  unfold sh
  rw [norm_mul, norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  have h1 : (nm p : ℝ) ^ (-u.re) ≤ (nm p : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hq hu
  have h0 : 0 ≤ (nm p : ℝ) ^ (-u.re) := by positivity
  have hK : 0 ≤ K * (nm p : ℝ) ^ (-θ) := (norm_nonneg _).trans hπ
  calc ‖W.dat π p‖ * (nm p : ℝ) ^ (-u.re) ≤ (K * (nm p : ℝ) ^ (-θ)) * (nm p : ℝ) ^ e := by
        gcongr; exact hoff.trans hπ
    _ = K * (nm p : ℝ) ^ (-θ + e) := by
        rw [mul_assoc, ← Real.rpow_add (by linarith)]

theorem norm_shiftedData_le {B : Base} (W : TowerWithFamilies B) {m m' : ℕ} (π : Fin m → B.Form) (ρ : Fin m' → B.Form) (K θ e : ℝ)
    (hq : ∀ p : B.P, 1 ≤ (nm p : ℝ))
    (hπ : ∀ a p, ‖B.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (hρ : ∀ j p, ‖B.dat (ρ j) p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (z : (Fin m → ℂ) × (Fin m' → ℂ)) (h1 : ∀ a, -(z.1 a).re ≤ e) (h2 : ∀ j, -(z.2 j).re ≤ e) (p : B.P) :
    ‖(∑ j, sh (W.dat (ρ j)) (z.2 j) - ∑ a, sh (W.dat (π a)) (z.1 a)) p‖ ≤
      ((m' + m : ℕ) * K) * (nm p : ℝ) ^ (-θ + e) := by
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sub_le _ _).trans ?_
  have A1 : ‖∑ j, sh (W.dat (ρ j)) (z.2 j) p‖ ≤ m' * (K * (nm p : ℝ) ^ (-θ + e)) := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m')) (fun j => ‖sh (W.dat (ρ j)) (z.2 j) p‖)
      (K * (nm p : ℝ) ^ (-θ + e)) (fun j _ => sh_bound W (ρ j) K θ e p (hq p) (hρ j p) _ (h2 j))
    simpa using this
  have A2 : ‖∑ a, sh (W.dat (π a)) (z.1 a) p‖ ≤ m * (K * (nm p : ℝ) ^ (-θ + e)) := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) (fun a => ‖sh (W.dat (π a)) (z.1 a) p‖)
      (K * (nm p : ℝ) ^ (-θ + e)) (fun a _ => sh_bound W (π a) K θ e p (hq p) (hπ a p) _ (h1 a))
    simpa using this
  push_cast
  linarith
end ArtinGaloisProofs.a12_l6h
