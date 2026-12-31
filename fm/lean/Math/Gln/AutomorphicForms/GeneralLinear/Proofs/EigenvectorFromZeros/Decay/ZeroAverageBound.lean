import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.CompactConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem avg_scal [AdeleTopologyProperties k] (ha : St_avg) (ι : Type) [Fintype ι] (Φ : (ι → Ad k) → ℂ) (hΦ : Continuous Φ) (hP : Per Φ) (c : ℕ) (c0 : c ≠ 0) :
    avg (fun x => Φ (fun i => (c : Ad k) * x i)) = avg Φ := by
  have := (ha k ι).lin Φ (Units.map (Matrix.scalar ι).toMonoidHom (Units.mk0 (c : k) (Nat.cast_ne_zero.2 c0))) hΦ hP
  rw [← this]
  congr 1
  funext x
  congr 1
  funext i
  show _ = (((Matrix.scalar ι) (c : k)).map (algebraMap k (Ad k)) *ᵥ x) i
  rw [Matrix.scalar_apply, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal]
  simp

theorem per_V (F : G k (m + 1) → ℂ) (hI : IsInvariantRationalUnipotentFromRow (m + 1) F) {ι : Type} (p : Pos (m + 1) ι) (g : G k (m + 1)) :
    Per fun x => F (V p x * g) := by
  intro ξ x
  show F (V p (ra ξ + x) * g) = F (V p x * g)
  have : V p (ra ξ) = rat (V p ξ) := (V_map (algebraMap k (Ad k)) p ξ).symm
  rw [V_add, this, mul_assoc]
  exact hI _ _ fun a b h => absurd a.2 (by omega)

theorem core [IsTotallyReal k] [AdeleTopologyProperties k] (hc : St_cmp) (hb : St_bas) (hsa : St_sa) (ha : St_avg) (hh1 : GodementJacquet.St_ht) (hd : EigenvectorFromZeros.St_dif) (F : G k (m + 1) → ℂ) (r : ℕ) (M : (Ad k)ˣ)
    (hF : HasModerateGrowthOfOrder r F) (hS : SmW r F) (hL : Lev Set.univ M F) (hI : IsInvariantRationalUnipotentFromRow (m + 1) F) (Ω : Set (G k (m + 1))) (hΩ : IsCompact Ω) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (p : Pos (m + 1) ι) (g₁ w : G k (m + 1)) (B : GL (Fin (m + 1)) (EE k))
      (t : Fin (m + 1) → (EE k)ˣ) (s : Fin (m + 1) → ℝ) (e : ℝ), w ∈ Ω → (∀ v, gv v g₁ = gv v w) → glInfiniteComponent g₁ = dg t * B →
      (∀ i, (t i).val = algebraMap ℝ _ (Real.exp (s i))) → 0 ≤ e → (∀ i, Real.exp (s (p.c i) - s (p.r i)) ≤ e) →
      avg (fun x => F (V p x * g₁)) = 0 → ‖F g₁‖ ≤ C * (‖B.inv‖ * e * ‖B.val‖) ^ N * hh g₁ ^ r := by
  obtain ⟨Q, Q0, hQ⟩ := fin_part hc hb Ω hΩ M
  obtain ⟨R, hR⟩ := (hsa k).2.2.1
  obtain ⟨Cd, hCd⟩ := hd k m F r N M hF.1 hS hL
  obtain ⟨Cm, hCm⟩ := hF.2
  set K₀ : ℝ := (m + 1 : ℕ) * (Q * max R 0) with hK
  have K0 : 0 ≤ K₀ := by positivity
  refine ⟨(|Cd| + |Cm| * 2 ^ N) * K₀ ^ N, by positivity, ?_⟩
  intro ι _ p g₁ w B t s e hw hv hi ht e0 he hav
  have hh0 : 0 ≤ hh g₁ ^ r := pow_nonneg (zero_le_one.trans ((hh1 k (m + 1)).one g₁).1) r
  set b : ℝ := ‖B.inv‖ * e * ‖B.val‖ with hbdef
  have b0 : 0 ≤ b := by positivity
  set ε : ℝ := ‖B.inv‖ * ((m + 1 : ℕ) * (e * (Q * max R 0))) * ‖B.val‖ with hε
  have hεb : ε = K₀ * b := by rw [hε, hK, hbdef]; ring
  have goal : (|Cd| + |Cm| * 2 ^ N) * K₀ ^ N * b ^ N * hh g₁ ^ r = (|Cd| + |Cm| * 2 ^ N) * ε ^ N * hh g₁ ^ r := by
    rw [hεb, mul_pow]; ring
  rw [goal]
  have ε0 : 0 ≤ ε := by rw [hεb]; positivity
  by_cases hle : ε ≤ 1 / 2
  · have key := hCd ι (fun x => V p (fun i => (Q : Ad k) * x i)) g₁ ε ?_ ?_ ?_ hle ?_
    · refine key.trans ?_
      gcongr
      exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
    · exact (V_cont p).comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))
    · intro x x'
      rw [← V_add]; congr 1; funext i; simp [mul_add]
    · intro j hj
      have := avg_scal ha ι (fun x => F (V p x * g₁)) (hF.1.comp ((V_cont p).mul continuous_const)) (per_V F hI p g₁) (Q * j)
        (Nat.mul_ne_zero Q0 hj.ne')
      rw [hav] at this
      rw [← this]
      congr 1; funext x; congr 3; funext i
      simp [mul_assoc]
    · intro x hx
      set U := V p (fun i => (Q : Ad k) * x i) with hU
      refine ⟨glInfiniteComponent (g₁⁻¹ * U * g₁), (jE (glInfiniteComponent (g₁⁻¹ * U * g₁)))⁻¹ * (g₁⁻¹ * U * g₁), ?_, ⟨?_, fun v hv => absurd trivial hv, fun v => ?_⟩, by group⟩
      · have e1 : glInfiniteComponent (g₁⁻¹ * U * g₁) = (dg t * B)⁻¹ * V p (pinf ∘ fun i => (Q : Ad k) * x i) * (dg t * B) := by
          rw [map_mul, map_mul, map_inv, hi, hU]; congr 2; exact V_map _ _ _
        rw [e1]
        refine inf_part p B t s ht _ _ e (by positivity) e0 (fun i => ?_) he
        have h1 := (hR (hx i trivial)).1
        show ‖pinf ((Q : Ad k) * x i)‖ ≤ _
        rw [← nsmul_eq_mul, map_nsmul]
        exact (norm_nsmul_le).trans (by gcongr; exact h1.trans (le_max_left _ _))
      · rw [map_mul, map_inv, ((hc k (m + 1)).jE _).1, inv_mul_cancel]; simp
      · have e2 : gv v ((jE (glInfiniteComponent (g₁⁻¹ * U * g₁)))⁻¹ * (g₁⁻¹ * U * g₁)) = gv v (w⁻¹ * U * w) := by
          simp only [map_mul, map_inv, ((hc k (m + 1)).jE _).2 v, inv_one, one_mul, hv v]
        rw [e2]
        exact hQ ι p x (fun i => (hx i trivial).2) w hw v
  · have h2 : 1 ≤ (2 * ε) ^ N := one_le_pow₀ (by linarith)
    calc ‖F g₁‖ ≤ Cm * hh g₁ ^ r := hCm g₁
      _ ≤ |Cm| * hh g₁ ^ r := by gcongr; exact le_abs_self _
      _ ≤ |Cm| * (2 * ε) ^ N * hh g₁ ^ r := by
        gcongr; exact le_mul_of_one_le_right (abs_nonneg _) h2
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc]
        gcongr
        exact le_add_of_nonneg_left (abs_nonneg _)

end GeneralLinearForms.Proofs₂.EigenvectorDecay
