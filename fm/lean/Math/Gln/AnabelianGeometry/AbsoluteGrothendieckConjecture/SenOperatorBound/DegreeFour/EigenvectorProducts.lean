import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DegreeFour.ProductValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DegreeFour.PolynomialChain
namespace AbsoluteGrothendieck.SenOperatorTraceBound.De
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R : ℕ}

theorem eigenvalue_mul_ev1_eq_zero_of_rt_eq_zero (hGR : DerivationOnGradedPieces p) (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hD : IsDer p Θ)
    (z : W0 R 4 → ℂ_[p]) (e : ℂ_[p]) (hz : IsLowWeightEigenvectorModLength3 p Θ z e) (χ : Fin R → ℂ_[p]) (hχ : rt p Θ χ = 0) :
    e * ev1 p z χ = 0 := by
  obtain ⟨-, -, h1, -⟩ := hGR R Θ hD
  have a := h1 z χ hz.2.1
  have hTz : tt p Θ z = e • z + (tt p Θ z - e • z) := by abel
  rw [hTz, ev1_add_left, ev1_smul_left, ev1_eq_zero_of_low_two p (low_of_le_of_low p (by norm_num) hz.2.2), hχ] at a
  simpa [ev1] using a

theorem fallingFactorialFour_tt_sub_four_mul0_eq_ev2_th3 (hGR : DerivationOnGradedPieces p) (hQL : FallingFactorialRaisesLength p) (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hS : Str p Θ)
    (φ ψ η ω : Fin R → ℂ_[p]) (hφ : rt p Θ φ = 0) (hψ : rt p Θ ψ = 0) (hη : rt p Θ η = η)
    (hω : rt p Θ ω = 0) (z z' : W0 R 4 → ℂ_[p]) (e e' : ℂ_[p]) (hz : IsLowWeightEigenvectorModLength3 p Θ z e)
    (hz' : IsLowWeightEigenvectorModLength3 p Θ z' e') :
    ev4 p ((SenFallingFactorialFour p Θ * (tt p Θ - 4)) (truncMul z z')) φ ψ η ω =
      -3 * (ev2 p (truncMul z z') (th3 p Θ φ ψ η) ω + ev2 p (truncMul z z') φ (th3 p Θ ψ η ω)) := by
  obtain ⟨-, hLow, -, -, h3, h4⟩ := hGR R Θ hS.1
  obtain ⟨-, -, -, -, q5, -⟩ := hQL hGR R Θ hS
  have wφ := eigenvalue_mul_ev1_eq_zero_of_rt_eq_zero p hGR Θ hS.1 z e hz φ hφ
  have wω := eigenvalue_mul_ev1_eq_zero_of_rt_eq_zero p hGR Θ hS.1 z' e' hz' ω hω
  have hz1 := hz.2.1
  have hz'1 := hz'.2.1
  have hs := hz.2.2
  have hs' := hz'.2.2
  have hTz : tt p Θ z = e • z + (tt p Θ z - e • z) := by abel
  have hTz' : tt p Θ z' = e' • z' + (tt p Θ z' - e' • z') := by abel
  have c3 : ev3 p (SenFallingFactorialFour p Θ z) φ ψ η = (e * (e - 1) * (e - 2) * (e - 3)) * ev3 p z φ ψ η +
      (e * (e - 2) * (e - 3)) * ev3 p (tt p Θ z - e • z) φ ψ η :=
    apply_fallingFactorial_four_eq (tt p Θ) (Low p 3) (cubicPartLinearForm p φ ψ η) (fun _ _ => low_add_of_low p) (fun a _ => low_smul_of_low p a)
      (hLow 3) (fun x hx => by
        rw [ev3L_apply, ev3L_apply, h3 x φ ψ η hx, hφ, hψ, hη]; simp [ev3])
      z _ e hTz hs
  have c3' : ev3 p (SenFallingFactorialFour p Θ z') ψ η ω = (e' * (e' - 1) * (e' - 2) * (e' - 3)) * ev3 p z' ψ η ω +
      (e' * (e' - 2) * (e' - 3)) * ev3 p (tt p Θ z' - e' • z') ψ η ω :=
    apply_fallingFactorial_four_eq (tt p Θ) (Low p 3) (cubicPartLinearForm p ψ η ω) (fun _ _ => low_add_of_low p) (fun a _ => low_smul_of_low p a)
      (hLow 3) (fun x hx => by
        rw [ev3L_apply, ev3L_apply, h3 x ψ η ω hx, hψ, hη, hω]; simp [ev3])
      z' _ e' hTz' hs'
  have hTu : tt p Θ (truncMul z z') = (e + e') • truncMul z z' +
      (truncMul (tt p Θ z - e • z) z' + truncMul z (tt p Θ z' - e' • z')) := by
    rw [hS.1.1 z z']
    conv_lhs => rw [hTz, hTz']
    rw [add_truncMul, smul_truncMul, truncMul_add, truncMul_smul, add_smul]
    abel
  have hν : Low p 4 (truncMul (tt p Θ z - e • z) z' + truncMul z (tt p Θ z' - e' • z')) :=
    low_add_of_low p (low_add_mul0 p hs hz'1) (low_add_mul0 p hz1 hs')
  have c5 : ev4 p ((SenFallingFactorialFour p Θ * (tt p Θ - 4)) (truncMul z z')) φ ψ η ω =
      ((e + e') * ((e + e') - 1) * ((e + e') - 2) * ((e + e') - 3) * ((e + e') - 4)) *
        ev4 p (truncMul z z') φ ψ η ω + ((e + e') * ((e + e') - 2) * ((e + e') - 3) * ((e + e') - 4)) *
        ev4 p (truncMul (tt p Θ z - e • z) z' + truncMul z (tt p Θ z' - e' • z')) φ ψ η ω :=
    apply_fallingFactorial_five_eq (tt p Θ) (Low p 4) (quarticPartLinearForm p φ ψ η ω) (fun _ _ => low_add_of_low p)
      (fun a _ => low_smul_of_low p a) (hLow 4) (fun x hx => by
        rw [ev4L_apply, ev4L_apply, h4 x φ ψ η ω hx, hφ, hψ, hη, hω]; simp [ev4])
      _ _ _ hTu hν
  rw [c5, ← ev4L_apply p φ ψ η ω (_ + _), map_add, ev4L_apply, ev4L_apply,
    ev4_mul31 p hs hz'1, ev4_mul13 p hz1 hs', ev2_mul0_eq_ev1_mul_ev1 p hz1 hz'1, ev2_mul0_eq_ev1_mul_ev1 p hz1 hz'1,
    ← q5 z φ ψ η hz1, ← q5 z' ψ η ω hz'1, c3, c3']
  rcases hz.1 with rfl | rfl <;> rcases hz'.1 with rfl | rfl
  · ring
  · have hB : ev1 p z' ω = 0 := by simpa using wω
    rw [hB]; ring
  · have hC : ev1 p z φ = 0 := by simpa using wφ
    rw [hC]; ring
  · have hB : ev1 p z' ω = 0 := by simpa using wω
    have hC : ev1 p z φ = 0 := by simpa using wφ
    rw [hB, hC]; ring

end
end AbsoluteGrothendieck.SenOperatorTraceBound.De
