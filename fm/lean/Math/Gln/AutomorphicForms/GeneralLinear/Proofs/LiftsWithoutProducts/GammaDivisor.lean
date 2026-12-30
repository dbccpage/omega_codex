import Gln.AutomorphicForms.GeneralLinear.Proofs.LiftsWithoutProducts.BoundedParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_b
open GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_a

variable {k : Type} [Field k] [NumberField k]

def HasGammaDivisor (lam : ℂ) (Γ : ℂ → ℂ) (D : ℂ → ℤ) : Prop := ∃ (n : ℕ) (P Q : Fin n → ℂ[X]) (β : Fin n → ℂ) (c₀ : ℂ), (∀ j, P j ≠ 0) ∧ (∀ j, Q j ≠ 0) ∧ β ∈ Tor n ∧ GammaPolynomialIdentity lam Γ P Q β c₀ ∧
  ∀ z ≠ 0, D z = ∑ j, (((Q j).rootMultiplicity (z / β j)⁻¹ : ℤ) - (P j).rootMultiplicity (z / β j)⁻¹)

theorem hasGammaDivisor_one_zero (lam : ℂ) : HasGammaDivisor lam 1 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, 1, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ⟨0, 0, 1, one_pos, fun x _ _ => by simp⟩, fun z _ => by simp⟩

theorem hasGammaDivisor_mul {lam : ℂ} {Γ Δ : ℂ → ℂ} {D E : ℂ → ℤ} (h1 : HasGammaDivisor lam Γ D) (h2 : HasGammaDivisor lam Δ E) : HasGammaDivisor lam (Γ * Δ) (D + E) := by
  obtain ⟨n, P, Q, β, c, a1, a2, a3, ⟨i, i', ρ, hρ, a4⟩, a5⟩ := h1
  obtain ⟨m, P', Q', β', c', b1, b2, b3, ⟨j, j', ρ', hρ', b4⟩, b5⟩ := h2
  refine ⟨n + m, Fin.append P P', Fin.append Q Q', Fin.append β β', c * c', fun l => ?_, fun l => ?_, fun l => ?_, ⟨i + j, i' + j', min ρ ρ', lt_min hρ hρ', fun x hx hxn => ?_⟩, fun z hz => ?_⟩
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [a1, b1]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [a2, b2]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa using a3 l
    · simpa using b3 l
  · have e1 := a4 x hx (lt_of_lt_of_le hxn (min_le_left _ _))
    have e2 := b4 x hx (lt_of_lt_of_le hxn (min_le_right _ _))
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.mul_apply, pow_add]
    linear_combination (Δ x * (∏ j, (P' j).eval (β' j * (lam / x))) * (lam / x) ^ j) * e1 + (c * (∏ j, (Q j).eval (β j * (lam / x))) * (lam / x) ^ i') * e2
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply]
    rw [a5 z hz, b5 z hz]

def IsMeromorphicAtZero (Γ : ℂ → ℂ) : Prop := ∃ (K : ℕ) (ρ : ℝ) (f : ℂ → ℂ), 0 < ρ ∧ DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ ∀ x, x ≠ 0 → ‖x‖ < ρ → f x = x ^ K * Γ x

theorem Hl_one_fun : IsMeromorphicAtZero 1 := ⟨0, 1, 1, one_pos, differentiableOn_const _, fun x _ _ => by simp⟩

theorem Hl_mul_of_Hl {Γ Δ : ℂ → ℂ} (h1 : IsMeromorphicAtZero Γ) (h2 : IsMeromorphicAtZero Δ) : IsMeromorphicAtZero (Γ * Δ) := by
  obtain ⟨K, ρ, f, a1, a2, a3⟩ := h1
  obtain ⟨K', ρ', f', b1, b2, b3⟩ := h2
  refine ⟨K + K', min ρ ρ', f * f', lt_min a1 b1, (a2.mono (Metric.ball_subset_ball (min_le_left _ _))).mul (b2.mono (Metric.ball_subset_ball (min_le_right _ _))), fun x hx hxn => ?_⟩
  simp only [Pi.mul_apply]
  rw [a3 x hx (lt_of_lt_of_le hxn (min_le_left _ _)), b3 x hx (lt_of_lt_of_le hxn (min_le_right _ _))]; ring

def HasLocalGammaFactorData (v : Pl k) (S : Finset (Pl k)) (a : Sys k) (D : ℂ → ℤ) : Prop := Bd S a → ∃ (Γ Γ' bR bL : ℂ → ℂ) (N : ℕ), Differentiable ℂ bR ∧ bR (1 / 2) ≠ 0 ∧ IsMeromorphicAtZero Γ ∧ IsMeromorphicAtZero Γ' ∧ HasGammaDivisor (√(q v) : ℂ)⁻¹ Γ D ∧
  ∀ M T χ e ζ, N ≤ M → IsTwistingIdeleClassCharacter v S T M χ e ζ → ‖ζ‖ = 1 → ∃ E₁ E₂ E₃ op j j' σ, EntireGlobalIntegrals v (S ∪ T) a e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ

theorem Pk_zero_zero (v : Pl k) (S : Finset (Pl k)) : HasLocalGammaFactorData v S 0 0 := fun _ =>
  ⟨1, 1, 1, 1, 0, differentiable_const _, one_ne_zero, Hl_one_fun, Hl_one_fun, hasGammaDivisor_one_zero _, fun _ _ _ _ _ _ _ _ => ⟨_, _, _, _, _, _, _, Ev_zero _ _ _ _⟩⟩

theorem Pk_add_add (hB : ArchimedeanModels.TwistedEulerProductConvergence) {v : Pl k} {S : Finset (Pl k)} {a b : Sys k} {D E : ℂ → ℤ} (h1 : HasLocalGammaFactorData v S a D) (h2 : HasLocalGammaFactorData v S b E) : HasLocalGammaFactorData v S (a + b) (D + E) := by
  intro hb
  obtain ⟨Γ, Γ', bR, bL, N, a1, a2, a3, a4, a5, a6⟩ := h1 hb.left
  obtain ⟨Δ, Δ', cR, cL, N', b1, b2, b3, b4, b5, b6⟩ := h2 hb.right
  refine ⟨Γ * Δ, Γ' * Δ', bR * cR, bL * cL, N + N', a1.mul b1, mul_ne_zero a2 b2, Hl_mul_of_Hl a3 b3, Hl_mul_of_Hl a4 b4, hasGammaDivisor_mul a5 b5, fun M T χ e ζ hM hT hζ => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, p⟩ := a6 M T χ e ζ (by omega) hT hζ
  obtain ⟨_, _, _, _, _, _, _, p'⟩ := b6 M T χ e ζ (by omega) hT hζ
  obtain ⟨σ, h⟩ := Ev_add hB (hb.mono Finset.subset_union_left) (norm_twistValue_eq_one hT) p p'
  exact ⟨_, _, _, _, _, _, σ, h⟩

theorem Pk_sum_sum (hB : ArchimedeanModels.TwistedEulerProductConvergence) {v : Pl k} {S : Finset (Pl k)} {ι : Type} (s : Finset ι) (a : ι → Sys k) (D : ι → ℂ → ℤ) (h : ∀ i, HasLocalGammaFactorData v S (a i) (D i)) : HasLocalGammaFactorData v S (∑ i ∈ s, a i) (∑ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Pk_zero_zero v S
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact Pk_add_add hB (h x) ih

variable [AdeleTopologyProperties k]
def IsIsobaricWithPoleOrders (v : Pl k) (S : Finset (Pl k)) (a : Sys k) (D : ℂ → ℤ) : Prop := ∃ (Y : RealIsobaricSum k) (o : Fin Y.r → ℂ → ℤ), (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (a u)) ∧ (∀ i, HasRationalZetaIntegral v (Y.f i) (o i)) ∧
  ∀ t : ℂ, ∑ i, o i (t * (q v ^ Y.x i : ℝ)) = D t

theorem Is_add {v : Pl k} {S : Finset (Pl k)} {a b : Sys k} {D E : ℂ → ℤ} (h1 : IsIsobaricWithPoleOrders v S a D) (h2 : IsIsobaricWithPoleOrders v S b E) : IsIsobaricWithPoleOrders v S (a + b) (D + E) := by
  obtain ⟨Y, o, a1, a2, a3⟩ := h1
  obtain ⟨Y', o', b1, b2, b3⟩ := h2
  refine ⟨⟨Y.r + Y'.r, Fin.append Y.f Y'.f, Fin.append Y.x Y'.x⟩, Fin.append o o', fun u hu => ?_, fun l => ?_, fun t => ?_⟩
  · obtain ⟨c, hc, e⟩ := a1 u hu
    obtain ⟨c', hc', e'⟩ := b1 u hu
    refine ⟨Fin.append c c', fun l => ?_, ?_⟩
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · show Sat u (Fin.append Y.f Y'.f (Fin.castAdd _ l)).φ _
        rw [Fin.append_left, Fin.append_left]; exact hc l
      · show Sat u (Fin.append Y.f Y'.f (Fin.natAdd _ l)).φ _
        rw [Fin.append_right, Fin.append_right]; exact hc' l
    · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply]
      rw [e, e']
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa using a2 l
    · simpa using b2 l
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply]
    rw [a3, b3]

theorem Is_zero (v : Pl k) (S : Finset (Pl k)) : IsIsobaricWithPoleOrders v S 0 0 :=
  ⟨⟨0, Fin.elim0, Fin.elim0⟩, Fin.elim0, fun _ _ => ⟨Fin.elim0, fun l => l.elim0, by simp⟩, fun l => l.elim0, fun t => by simp⟩

theorem Is_sum {v : Pl k} {S : Finset (Pl k)} {ι : Type} (s : Finset ι) (a : ι → Sys k) (D : ι → ℂ → ℤ) (h : ∀ i, IsIsobaricWithPoleOrders v S (a i) (D i)) : IsIsobaricWithPoleOrders v S (∑ i ∈ s, a i) (∑ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Is_zero v S
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact Is_add (h x) ih

theorem Is_congr {v : Pl k} {S : Finset (Pl k)} {a b : Sys k} {D E : ℂ → ℤ} (h : IsIsobaricWithPoleOrders v S a D) (e : ∀ u ∉ S, a u = b u) (e' : ∀ t, D t = E t) : IsIsobaricWithPoleOrders v S b E := by
  obtain ⟨Y, o, a1, a2, a3⟩ := h
  exact ⟨Y, o, fun u hu => e u hu ▸ a1 u hu, a2, fun t => (a3 t).trans (e' t)⟩

end GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_b
