import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DegreeFour.EigenvectorProducts
namespace AbsoluteGrothendieck.SenOperatorTraceBound.De
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section

theorem lengthFourPart_holds₂ (p : ℕ) [Fact p.Prime] : LengthFourPart p := by
  intro hGR hQL R Θ hS φ ψ η ω hφ hψ hη hω y hy
  let L : (W0 R 4 → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := quarticPartLinearForm p φ ψ η ω ∘ₗ (SenFallingFactorialFour p Θ * (tt p Θ - 4)) +
    (3 : ℂ_[p]) • (quadraticPartLinearForm p (th3 p Θ φ ψ η) ω + quadraticPartLinearForm p φ (th3 p Θ ψ η ω))
  have hL : ∀ x, L x = ev4 p ((SenFallingFactorialFour p Θ * (tt p Θ - 4)) x) φ ψ η ω +
      3 * (ev2 p x (th3 p Θ φ ψ η) ω + ev2 p x φ (th3 p Θ ψ η ω)) := fun x => rfl
  suffices h : L y = 0 by
    rw [hL] at h
    linear_combination h
  let M := Submodule.span ℂ_[p] {z : W0 R 4 → ℂ_[p] | ∃ e, IsLowWeightEigenvectorModLength3 p Θ z e}
  have hM : ∀ Z ∈ M, ∀ Z' ∈ M, L (truncMul Z Z') = 0 := by
    intro Z hZ Z' hZ'
    induction hZ using Submodule.span_induction with
    | mem z hz =>
      induction hZ' using Submodule.span_induction with
      | mem z' hz' =>
        obtain ⟨e, he⟩ := hz
        obtain ⟨e', he'⟩ := hz'
        rw [hL, fallingFactorialFour_tt_sub_four_mul0_eq_ev2_th3 p hGR hQL Θ hS φ ψ η ω hφ hψ hη hω z z' e e' he he']
        ring
      | zero => rw [truncMul_zero, map_zero]
      | add a b _ _ ha hb => rw [truncMul_add, map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [truncMul_smul, map_smul, ha, smul_zero]
    | zero => rw [zero_truncMul, map_zero]
    | add a b _ _ ha hb => rw [add_truncMul, map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_truncMul, map_smul, ha, smul_zero]
  have hM0 : ∀ Z ∈ M, Z emptyWord = 0 := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨e, he⟩ := hz
      exact he.2.1 _ (by simp)
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  let lin : (W0 R 4 → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) :=
    LinearMap.pi fun i => LinearMap.proj (s1 i)
  have hmap : Submodule.map lin M = ⊤ := by
    rw [Submodule.map_span, ← hS.2]
    congr 1
    ext a
    constructor
    · rintro ⟨z, ⟨e, he⟩, rfl⟩
      exact ⟨z, e, he, rfl⟩
    · rintro ⟨z, e, he, rfl⟩
      exact ⟨z, ⟨e, he⟩, rfl⟩
  have hZ : ∀ i, ∃ Z ∈ M, ∀ a, Z (s1 a) = if a = i then 1 else 0 := by
    intro i
    have : (fun a => if a = i then (1 : ℂ_[p]) else 0) ∈ Submodule.map lin M := by
      rw [hmap]; trivial
    obtain ⟨Z, hZM, hZe⟩ := this
    exact ⟨Z, hZM, fun a => congrFun hZe a⟩
  choose Z hZM hZs using hZ
  have h0 : ∀ i, Z i emptyWord = 0 := fun i => hM0 _ (hZM i)
  let y3 := y - ∑ i, ∑ j, y (s2 i j) • truncMul (Z i) (Z j)
  have hy3 : Low p 3 y3 := by
    rintro ⟨w, hw⟩ hl
    simp only at hl
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
    · have e1 : (⟨[], hw⟩ : W0 R 4) = emptyWord := rfl
      rw [e1]
      simp [y3, Finset.sum_apply, truncMul_emptyWord, h0, hy emptyWord (by simp)]
    · have e1 : (⟨[a], hw⟩ : W0 R 4) = s1 a := rfl
      rw [e1]
      simp [y3, Finset.sum_apply, mul0_apply_s1, h0, hy (s1 a) (by simp)]
    · have e1 : (⟨[a, b], hw⟩ : W0 R 4) = s2 a b := rfl
      rw [e1]
      simp [y3, Finset.sum_apply, mul0_apply_s2, h0, hZs]
    · simp only [List.length_cons] at hl
      omega
  have hLy3 : L y3 = 0 := by
    obtain ⟨-, -, -, q4, -, -⟩ := hQL hGR R Θ hS
    rw [hL, q4 y3 hy3, ev2_eq_zero_of_low_three p hy3, ev2_eq_zero_of_low_three p hy3]
    simp [ev4]
  have hy' : y = y3 + ∑ i, ∑ j, y (s2 i j) • truncMul (Z i) (Z j) := by simp [y3]
  rw [hy', map_add, hLy3, map_sum, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, hM _ (hZM i) _ (hZM j), smul_zero]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.De
