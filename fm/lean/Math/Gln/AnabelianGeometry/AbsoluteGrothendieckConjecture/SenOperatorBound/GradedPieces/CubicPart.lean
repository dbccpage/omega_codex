import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.GradedPieces.LengthFiltration
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {R : ℕ} (Θ : W0 R 4 → W0 R 4 → ℂ_[p])
open Submodule

theorem ev1_smul (c : ℂ_[p]) (x : W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    ev1 p (c • x) φ = c * ev1 p x φ := by
  simp [ev1, Finset.mul_sum, mul_assoc]

theorem ev3_smul (c : ℂ_[p]) (x : W0 R 4 → ℂ_[p]) (φ ψ χ : Fin R → ℂ_[p]) :
    ev3 p (c • x) φ ψ χ = c * ev3 p x φ ψ χ := by
  simp [ev3, Finset.mul_sum, mul_assoc]

theorem ev1_of_low_two (y : W0 R 4 → ℂ_[p]) (hy : Low p 2 y) (φ : Fin R → ℂ_[p]) : ev1 p y φ = 0 := by
  simp [ev1, hy (s1 _) (by simp)]

theorem ev3_eq_zero_of_low_four (y : W0 R 4 → ℂ_[p]) (hy : Low p 4 y) (φ ψ χ : Fin R → ℂ_[p]) :
    ev3 p y φ ψ χ = 0 := by
  simp [ev3, hy (s3 _ _ _) (by simp)]

theorem ev1_rt_eq_eigenvalue_mul (hD : IsDer p Θ) {z : W0 R 4 → ℂ_[p]} {e : ℂ_[p]} (hz : IsLowWeightEigenvectorModLength3 p Θ z e) (ψ : Fin R → ℂ_[p]) :
    ev1 p z (rt p Θ ψ) = e * ev1 p z ψ := by
  rw [← ev1_tt_of_low_one p Θ hD z hz.2.1]
  have h : tt p Θ z = (tt p Θ z - e • z) + e • z := by abel
  rw [h, ev1_add, ev1_smul, ev1_of_low_two p _ (gr_low_mono p (by norm_num) _ hz.2.2), zero_add]

theorem rt_rt_eq_rt (hS : Str p Θ) (φ : Fin R → ℂ_[p]) : rt p Θ (rt p Θ φ) = rt p Θ φ := by
  set v := rt p Θ (rt p Θ φ) - rt p Θ φ with hv
  let L : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun a => ∑ i, a i * v i
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum, mul_assoc] }
  have hk : span ℂ_[p] {a : Fin R → ℂ_[p] | ∃ z e, IsLowWeightEigenvectorModLength3 p Θ z e ∧ a = fun i => z (s1 i)} ≤
      LinearMap.ker L := by
    refine span_le.mpr ?_
    rintro a ⟨z, e, hz, rfl⟩
    show ∑ i, z (s1 i) * v i = 0
    have h1 : ∑ i, z (s1 i) * v i = ev1 p z (rt p Θ (rt p Θ φ)) - ev1 p z (rt p Θ φ) := by
      simp [hv, ev1, mul_sub, Finset.sum_sub_distrib]
    rw [h1, ev1_rt_eq_eigenvalue_mul p Θ hS.1 hz, ev1_rt_eq_eigenvalue_mul p Θ hS.1 hz]
    rcases hz.1 with rfl | rfl <;> simp
  rw [hS.2] at hk
  funext j
  have h := hk (mem_top (x := Pi.single j 1))
  have h2 : L (Pi.single j 1) = v j := by simp [L, Pi.single_apply]
  rw [LinearMap.mem_ker, h2, hv] at h
  exact sub_eq_zero.mp (by simpa using h)

theorem th3_eq_ev3_senFallingFactorialFour_letter (φ ψ χ : Fin R → ℂ_[p]) (i : Fin R) :
    th3 p Θ φ ψ χ i = ev3 p (SenFallingFactorialFour p Θ (gr_X p i)) φ ψ χ := rfl

theorem ev3_senFallingFactorialFour_eq_ev1_th3 (hS : Str p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 1 y) (φ ψ χ : Fin R → ℂ_[p]) :
    ev3 p (SenFallingFactorialFour p Θ y) φ ψ χ = ev1 p y (th3 p Θ φ ψ χ) := by
  have h2 : Low p 2 (y - ∑ i, y (s1 i) • gr_X p i) := by
    rintro ⟨_ | ⟨j, _ | ⟨k, l⟩⟩, hl⟩ hw
    · simp [gr_X, show y emptyWord = 0 from hy emptyWord (by simp)]
    · simp [gr_X, Finset.sum_apply]
    · simp at hw
  have hdec : y = ∑ i, y (s1 i) • gr_X p i + (y - ∑ i, y (s1 i) • gr_X p i) := by abel
  conv_lhs => rw [hdec]
  rw [map_add, ev3_add, ev3_eq_zero_of_low_four p _ (low_four_senFallingFactorialFour_of_low_two p Θ hS _ h2), add_zero, map_sum, ev3_sum]
  simp only [map_smul, ev3_smul, ← th3_eq_ev3_senFallingFactorialFour_letter, ev1]

theorem rt_th3_leibniz (hS : Str p Θ) (φ ψ χ : Fin R → ℂ_[p]) :
    rt p Θ (th3 p Θ φ ψ χ) =
      th3 p Θ (rt p Θ φ) ψ χ + th3 p Θ φ (rt p Θ ψ) χ + th3 p Θ φ ψ (rt p Θ χ) := by
  funext j
  have h1 : rt p Θ (th3 p Θ φ ψ χ) j = ev3 p (SenFallingFactorialFour p Θ (tt p Θ (gr_X p j))) φ ψ χ := by
    rw [ev3_senFallingFactorialFour_eq_ev1_th3 p Θ hS _ (low_one_tt p Θ hS.1 _)]
    simp only [rt, ev1, tt_letter_apply_s1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hc : SenFallingFactorialFour p Θ (tt p Θ (gr_X p j)) = tt p Θ (SenFallingFactorialFour p Θ (gr_X p j)) :=
    (LinearMap.congr_fun (commute_tt_senFallingFactorialFour p Θ).eq (gr_X p j)).symm
  rw [h1, hc, ev3_tt_of_low_three p Θ hS.1 _ (low_three_senFallingFactorialFour_of_low_one p Θ hS _ (gr_low_X p j))]
  rfl

end

theorem fallingFactorialRaisesLength_holds : FallingFactorialRaisesLength p := fun _ _ Θ hS =>
  ⟨rt_rt_eq_rt p Θ hS, low_three_senFallingFactorialFour_of_low_one p Θ hS, low_four_senFallingFactorialFour_of_low_two p Θ hS, fallingFactorialFive_eq_zero_of_low_three p Θ hS,
    fun y φ ψ χ hy => ev3_senFallingFactorialFour_eq_ev1_th3 p Θ hS y hy φ ψ χ, rt_th3_leibniz p Θ hS⟩

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
