import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitSlices
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.UnitriangularIntegral
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedVector
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem splitQuotientMeasure_eq {G : Glob F k} (Q : QS G) (h : SplitAdditiveCharactersUnramified G Q) : Q.splitQuotientMeasure = Q.D.dx := by
  have u : ‖(2 : Q.x.K) * Q.dv‖ = 1 := unit_two_d Q.e Q.deg1 Q.D Q.Dy _ Q.psiF h.1 h.2
  rw [QS.splitQuotientMeasure, u, Real.one_rpow, ENNReal.ofReal_one, one_smul]

theorem expo (q : ℕ) (hq : 1 < (q : ℝ)) (m : ℕ) {c : ℤ} {μ ν : Fin (m + 1) → ℤ} (hc : ∀ i, μ i = ν i + c) :
    ∏ i : Fin (m + 1), ((q : ℂ) ^ (-((((m : ℤ) - 2 * i.val) * (μ i + ν i)) : ℤ) : ℂ)) ^ (1 / 2 : ℂ) =
      (q : ℂ) ^ (∑ i : Fin (m + 1), -(((m : ℤ) - 2 * i.val) * μ i)) := by
  have q0 : (0 : ℝ) < q := by linarith
  have z : ∑ i : Fin (m + 1), ((m : ℤ) - 2 * i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (m : ℤ) - 2 * (i : ℤ))]
    clear hc μ ν
    suffices H : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((m : ℤ) - 2 * (i : ℤ)) = n * (m - n + 1) by
      rw [H]; push_cast; ring
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have e : ∀ i : Fin (m + 1), ((q : ℂ) ^ (-((((m : ℤ) - 2 * i.val) * (μ i + ν i)) : ℤ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((((q : ℝ) ^ (-((((m : ℤ) - 2 * i.val) * (μ i + ν i)) : ℤ))) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    intro i
    rw [Complex.ofReal_cpow (zpow_nonneg q0.le _), Complex.ofReal_zpow, Complex.ofReal_natCast]
    norm_num [← Complex.cpow_intCast, Complex.cpow_neg]
  simp only [e]
  rw [← Complex.ofReal_prod, Real.finsetProd_rpow _ _ (fun i _ => zpow_nonneg q0.le _)]
  have p : ∀ t : Finset (Fin (m + 1)), ∀ g : Fin (m + 1) → ℤ, ∏ i ∈ t, (q : ℝ) ^ g i = (q : ℝ) ^ (∑ i ∈ t, g i) := by
    intro t g
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ q0.ne']
  have s : ∑ i : Fin (m + 1), -(((m : ℤ) - 2 * i.val) * (μ i + ν i)) =
      2 * ∑ i : Fin (m + 1), -(((m : ℤ) - 2 * i.val) * μ i) := by
    have : ∀ i : Fin (m + 1), -(((m : ℤ) - 2 * i.val) * (μ i + ν i)) =
        2 * -(((m : ℤ) - 2 * i.val) * μ i) + c * ((m : ℤ) - 2 * i.val) := fun i => by
      rw [hc i]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, z, mul_zero, add_zero]
  rw [p, s, ← Real.rpow_intCast, ← Real.rpow_mul q0.le]
  generalize (∑ i : Fin (m + 1), -(((m : ℤ) - 2 * i.val) * μ i)) = E
  rw [show (((2 * E : ℤ) : ℝ) * (1 / 2)) = (E : ℝ) by push_cast; ring, Real.rpow_intCast, Complex.ofReal_zpow,
    Complex.ofReal_natCast]

theorem main : SplitUnramifiedWhittakerValue (F := F) (k := k) := by
  intro G Q m _ _ hU ω hω Φ₀
  have qe := splitQuotientMeasure_eq Q hU
  have hn : m + 1 ≠ 0 := Nat.succ_ne_zero m
  refine ⟨fun g₁ g₂ h₁ h₂ k₁ k₂ => ?_, fun μ ν g₁ g₂ e1 e2 => ?_⟩
  · obtain ⟨a, a'⟩ := IsIntegralUnitMatrix₂.of_gl k₁
    obtain ⟨b, b'⟩ := IsIntegralUnitMatrix₂.of_gl k₂
    simp only [QS.SplitWhittakerOfTestFunction]
    congr 1
    funext t
    congr 1
    rw [Units.val_mul, Units.val_mul, Matrix.mul_inv_rev, ← Matrix.coe_units_inv h₁,
      show (h₁⁻¹).val * (g₁.val)⁻¹ * (Q.uT t)⁻¹ * (g₂.val * h₂.val) =
        (h₁⁻¹).val * ((g₁.val)⁻¹ * (Q.uT t)⁻¹ * g₂.val) * h₂.val by simp only [Matrix.mul_assoc]]
    exact sphericalIndicator_biinvariant hn hω a' b a b' (Units.mul_inv h₁) (Units.mul_inv h₂) _
  · simp only [QS.SplitWhittakerOfTestFunction, qe]
    by_cases hc : ∃ c : ℤ, ∀ i, μ i = ν i + c
    · obtain ⟨c, hc⟩ := hc
      have f : ∀ b : QL.Tri (m + 1) → Q.x.K, Φ₀ ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) * conj (Q.splitUnipotentCharacter b) =
          (ω Q.D.ϖ : ℂ) ^ (-c) *
          (if ∀ p, ‖b p‖ ≤ (Q.x.q : ℝ) ^ (μ p.1.2 - μ p.1.1) then
            conj (Q.D.ψ (∑ p : QL.Tri (m + 1), if p.1.1.val + 1 = p.1.2.val then b p else 0) : ℂ) else 0) := by
        intro b
        obtain ⟨e, u⟩ := inv_mul_inv_unitriangular_mul_eq_inv Q.D μ ν g₁ g₂ e1 e2 b
        rw [show Φ₀ ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) = sphericalIndicator ω ((g₁.val)⁻¹ * (uM b)⁻¹ * g₂.val) from rfl, e,
          phi_const Q.D hn hω hc b u]
        split_ifs <;> simp [QS.splitUnipotentCharacter]
      simp only [f]
      rw [integral_const_mul, main_int Q.D hU.1 μ]
      have ant : Antitone μ ↔ Antitone ν := by
        constructor <;> intro h i j l <;> have := h l <;> have := hc i <;> have := hc j <;> linarith
      by_cases ha : Antitone μ
      · have H : Antitone μ ∧ Antitone ν ∧ ∃ c : ℤ, ∀ i, μ i = ν i + c := ⟨ha, ant.1 ha, c, hc⟩
        rw [if_pos ha, dif_pos H, expo _ (q1 _) m hc]
        have : H.2.2.choose = c := by linarith [H.2.2.choose_spec 0, hc 0]
        rw [this]
      · rw [if_neg ha, mul_zero, dif_neg fun H => ha H.1]
    · have f : ∀ b : QL.Tri (m + 1) → Q.x.K, Φ₀ ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) * conj (Q.splitUnipotentCharacter b) = 0 := by
        intro b
        obtain ⟨e, u⟩ := inv_mul_inv_unitriangular_mul_eq_inv Q.D μ ν g₁ g₂ e1 e2 b
        rw [show Φ₀ ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) = sphericalIndicator ω ((g₁.val)⁻¹ * (uM b)⁻¹ * g₂.val) from rfl, e,
          phi_none Q.D hn hω hc b u, zero_mul]
      simp only [f, integral_zero]
      rw [dif_neg fun H => hc H.2.2]

end ArtinGaloisProofs.SplitUnramifiedVector

namespace ArtinGalois.EllipticWhittakerLocal
theorem splitUnramifiedWhittakerClaim_holds {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] :
    SplitUnramifiedWhittakerClaim (F := F) (k := k) := ArtinGaloisProofs.SplitUnramifiedVector.main

end ArtinGalois.EllipticWhittakerLocal
