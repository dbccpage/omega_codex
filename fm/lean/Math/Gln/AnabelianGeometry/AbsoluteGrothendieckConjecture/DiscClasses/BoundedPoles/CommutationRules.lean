import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.SumsAndProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.RowConnection

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

section A
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

theorem boundedPoles_pol_closed (Q : (Fin R → LeafSeriesFractionField m CC) → Prop) (hadd : ∀ ψ φ, Q ψ → Q φ → Q (ψ + φ))
    (hC : ∀ (c : CC) ψ, Q ψ → Q ((ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • ψ)) (hna : ∀ ψ, Q ψ → Q (L.na ψ))
    (P : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) (hψ : Q ψ) : Q (L.pol P ψ) := by
  induction P using Polynomial.induction_on' with
  | add P P' hP hP' => rw [connectionPolynomial_add]; exact hadd _ _ hP hP'
  | monomial k c => rw [connectionPolynomial_monomial]; exact hC _ _ (Function.Iterate.rec Q hψ hna k)

theorem connectionPolynomial_sub₂ (P Q : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol (P - Q) ψ = L.pol P ψ - L.pol Q ψ := by
  rw [eq_sub_iff_add_eq, ← connectionPolynomial_add, sub_add_cancel]

theorem polynomial_nabla_comm (P : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol P (L.na ψ) = L.na (L.pol P ψ) := by
  rw [← connectionPolynomial_X, ← connectionPolynomial_mul, mul_comm, connectionPolynomial_mul, connectionPolynomial_X]

theorem pol_smul0 {u : LeafSeriesFractionField m CC} (hu : EulerDerivationFractionField L.w u = 0) (P : Polynomial CC) :
    ∀ ψ : Fin R → LeafSeriesFractionField m CC, L.pol P (u • ψ) = u • L.pol P ψ := by
  have hna : ∀ ψ : Fin R → LeafSeriesFractionField m CC, L.na (u • ψ) = u • L.na ψ := fun ψ => by
    simp only [LeafModule₂.na, rowTheta_smul, hu, zero_smul, zero_add, smul_comm u]
  induction P using Polynomial.induction_on with
  | C c => intro ψ; rw [connectionPolynomial_C, connectionPolynomial_C, smul_comm]
  | add P Q hP hQ => intro ψ; rw [connectionPolynomial_add, connectionPolynomial_add, hP, hQ, smul_add]
  | monomial k c ih =>
    intro ψ; rw [pow_succ, ← mul_assoc, connectionPolynomial_mul, connectionPolynomial_mul _ _ Polynomial.X, connectionPolynomial_X, connectionPolynomial_X, hna, ih]

theorem pol_s (hw : L.w 0 = 1) (P : Polynomial CC) : ∀ ψ : Fin R → LeafSeriesFractionField m CC,
    L.pol P (sK m CC • ψ) = sK m CC • L.pol P ψ + L.pol (Polynomial.derivative P) ψ := by
  have hs := fractionCoord_ne_zero (m := m) (CC := CC)
  have hna : ∀ ψ : Fin R → LeafSeriesFractionField m CC, L.na (sK m CC • ψ) = sK m CC • L.na ψ + ψ := fun ψ => by
    simp only [LeafModule₂.na, rowTheta_smul, fractionEuler_sK _ hw, smul_add, smul_smul, inv_mul_cancel₀ hs,
      mul_inv_cancel₀ hs, one_smul, add_comm ψ]
  induction P using Polynomial.induction_on with
  | C c => intro ψ; rw [Polynomial.derivative_C, ← Polynomial.C_0, connectionPolynomial_C, connectionPolynomial_C, connectionPolynomial_C, smul_comm]; simp
  | add P Q hP hQ => intro ψ; rw [map_add, connectionPolynomial_add, connectionPolynomial_add, connectionPolynomial_add, hP, hQ, smul_add]; abel
  | monomial k c ih =>
    intro ψ
    rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul (g := Polynomial.X), Polynomial.derivative_X, mul_one,
      connectionPolynomial_add]
    simp only [connectionPolynomial_mul _ _ Polynomial.X, connectionPolynomial_X]
    rw [hna, pol_add_right, ih, add_assoc]

variable {w : Fin (m + 1) → ℤ} {i : ℕ}

theorem euler_X_mul_s_pow_eq_zero (hw : w 0 = 1) (j : Fin (m + 1)) (k : ℕ) (hk : w j = -k) :
    EulerDerivationFractionField w (ik (MvPowerSeries.X j) * sK m CC ^ k) = 0 := by
  rw [fractionEuler_mul, fractionEuler_toFraction, seriesEuler_X, euler_s_pow, hw, hk]
  simp only [map_mul, map_intCast, one_mul]
  push_cast; ring

theorem inv_s_mul_euler_mul_s_pow_succ {x : LeafSeriesFractionField m CC} {B : ℕ} {g : PS m CC} (e : x * sK m CC ^ B = ik g) :
    (sK m CC)⁻¹ * EulerDerivationFractionField w x * sK m CC ^ (B + 1) = ik (WeightedEulerOperator w g - MvPowerSeries.C ((w 0 * B : ℤ) : CC) * g) := by
  have := fractionCoord_ne_zero (m := m) (CC := CC)
  rw [← euler_mul_s_pow w e]; field_simp; ring

theorem Van_der (hw : w 0 = 1) {x : LeafSeriesFractionField m CC} (hx : Van w x 0 i) : Van w ((sK m CC)⁻¹ * EulerDerivationFractionField w x) 0 i := by
  obtain ⟨B, g, e, h⟩ := hx
  refine ⟨B + 1, _, inv_s_mul_euler_mul_s_pow_succ e, fun I h1 h2 => ?_⟩
  have h3 : multiIndexWeight w I < ((B + 1 : ℕ) : ℤ) + 0 := h2
  rw [coeff_euler_sub_weight_mul]
  by_cases h4 : multiIndexWeight w I < B + 0
  · rw [h I h1 h4, mul_zero]
  · rw [show multiIndexWeight w I - w 0 * B = 0 by rw [hw]; omega]; simp

theorem Van_of_der [CharZero CC] (hw : w 0 = 1) (x : ℕ → LeafSeriesFractionField m CC) (A : ℤ)
    (hx : ∀ k, x (k + 1) = (sK m CC)⁻¹ * EulerDerivationFractionField w (x k)) (hA : ∀ k, Ord (x k) A i) : Van w (x 0) 0 i := by
  obtain ⟨B, g, e, -⟩ := hA 0
  have key : ∀ k : ℕ, ∃ g', x k * sK m CC ^ (B + k) = ik g' ∧
      ∀ I, multiIndexWeight w I < B → MvPowerSeries.coeff I g' = 0 → MvPowerSeries.coeff I g = 0 := by
    intro k
    induction k with
    | zero => exact ⟨g, e, fun _ _ h => h⟩
    | succ k ih =>
      obtain ⟨g', e', h'⟩ := ih
      refine ⟨_, by rw [hx]; exact inv_s_mul_euler_mul_s_pow_succ e', fun I h1 h2 => h' I h1 ?_⟩
      rw [coeff_euler_sub_weight_mul] at h2
      refine (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr ?_)
      rw [hw, one_mul]; intro h3
      have h4 : multiIndexWeight w I - ((B + k : ℕ) : ℤ) = 0 := h3
      omega
  refine ⟨B, g, e, fun I h1 h2 => ?_⟩
  obtain ⟨g', e', h'⟩ := key (I 0 + A.natAbs + 1)
  exact h' I (by rw [add_zero] at h2; exact h2) ((ord_iff_coeff_eq_zero e').1 (hA _) I h1 (by omega))
end A

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {i : ℕ} {x y : ℕ → LeafSeriesFractionField m CC}

def isNullModIdeal (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (i : ℕ) (x : ℕ → LeafSeriesFractionField m CC) : Prop :=
  EventuallyForAllEpsilon fun ε N => NormLeModIdealPower β r i (x N) ε

theorem Sm_of_scaled_bound {Q Q' : ℝ → ℕ → Prop} {D : ℝ} (hD : 0 < D) (hQ : EventuallyForAllEpsilon Q) (h : ∀ δ N, 0 < δ → Q δ N → Q' (D * δ) N) :
    EventuallyForAllEpsilon Q' := fun ε hε => by
  obtain ⟨N0, hN⟩ := hQ (ε / D) (div_pos hε hD)
  refine ⟨N0, fun N h1 => ?_⟩
  have := h _ N (div_pos hε hD) (hN N h1)
  rwa [mul_div_cancel₀ _ hD.ne'] at this

theorem isNullModIdeal_add (hR : Rg β r) (hx : isNullModIdeal β r i x) (hy : isNullModIdeal β r i y) :
    isNullModIdeal β r i fun N => x N + y N := fun ε hε => by
  obtain ⟨N1, h1⟩ := hx ε hε; obtain ⟨N2, h2⟩ := hy ε hε
  exact ⟨max N1 N2, fun N hN => NLeT_add hR (h1 N (le_of_max_le_left hN)) (h2 N (le_of_max_le_right hN))⟩
theorem isNullModIdeal_sub (hR : Rg β r) (hx : isNullModIdeal β r i x) (hy : isNullModIdeal β r i y) :
    isNullModIdeal β r i fun N => x N - y N := fun ε hε => by
  obtain ⟨N1, h1⟩ := hx ε hε; obtain ⟨N2, h2⟩ := hy ε hε
  exact ⟨max N1 N2, fun N hN => NLeT_sub hR (h1 N (le_of_max_le_left hN)) (h2 N (le_of_max_le_right hN))⟩
theorem isNullModIdeal_const_mul (hR : Rg β r) {c : LeafSeriesFractionField m CC} (hc : MemLocalizationAwayS β r c) (hx : isNullModIdeal β r i x) :
    isNullModIdeal β r i fun N => c * x N := by
  obtain ⟨K, hc⟩ := hc
  exact Sm_of_scaled_bound (D := |K| + 1) (by positivity) hx fun δ N _ h =>
    NLeT_mul hR (NLe_mono (additiveBoundedGenericRadii_radius_nonneg hR 0) hc (by linarith [le_abs_self K])) h
theorem isNullModIdeal_sum {ι : Type} (hR : Rg β r) (s : Finset ι) (F : ι → ℕ → LeafSeriesFractionField m CC)
    (hF : ∀ k ∈ s, isNullModIdeal β r i (F k)) : isNullModIdeal β r i fun N => ∑ k ∈ s, F k N := by
  have := Finset.sum_induction F (isNullModIdeal β r i) (fun _ _ => isNullModIdeal_add hR)
    (fun ε _ => ⟨0, fun _ _ => normLeModIdeal_of_memLocalizedIdealPower memLocalizedIdealPower_zero ε⟩) hF
  convert this using 2; simp
theorem nullSequence_euler (hR : Rg β r) (w : Fin (m + 1) → ℤ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x K, NLe β r x K → NLe β r (EulerDerivationFractionField w x) (C * K)) (hx : isNullModIdeal β r i x) :
    isNullModIdeal β r i fun N => EulerDerivationFractionField w (x N) := by
  refine Sm_of_scaled_bound (D := C + 1) (by positivity) hx fun δ N hδ h => ?_
  obtain ⟨z, ⟨⟨K, hz⟩, hz'⟩, h⟩ := h
  refine ⟨EulerDerivationFractionField w z, ⟨⟨_, hC _ _ hz⟩, fun a => order_euler w (hz' a)⟩, ?_⟩
  rw [← fractionEuler_sub]; exact NLe_mono (additiveBoundedGenericRadii_radius_nonneg hR 0) (hC _ _ h) (by linarith)

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
