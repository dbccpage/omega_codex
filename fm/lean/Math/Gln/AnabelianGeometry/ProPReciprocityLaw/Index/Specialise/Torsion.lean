import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Nulls
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Hull

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Specialise
open Matrix Family MumfordTateTateForms.LG

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem exists_riemannForm_eq (x y : Fin (g + g) → ℤ) (a b : ℝ) :
    ∃ k : ℤ, (fun i => x i * a) ⬝ᵥ riemannForm ℝ g *ᵥ (fun i => y i * b) = k * a * b := by
  use ∑ i, (x (Fin.castAdd g i) * y (Fin.natAdd g i) - x (Fin.natAdd g i) * y (Fin.castAdd g i))
  rw [Series.riemannForm_apply, ← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

variable (g) in
theorem exists_finite_labels (hN : N ≠ 0) : ∃ s : Set (Fin (g + g) → ℤ), s.Finite ∧
    ∀ m : Fin (g + g) → ℤ, ∃ m' ∈ s, ∀ Ω, IsPeriodMatrix Ω →
      coord Ω (fun i => m i / N) = coord Ω fun i => m' i / N := by
  have pos : (0 : ℤ) < 4 * N ^ 2 := by positivity
  refine ⟨_, Set.finite_Icc 0 fun _ => (4 * N ^ 2 : ℤ), fun m => ⟨fun i => m i % (4 * N ^ 2),
    ⟨fun _ => Int.emod_nonneg _ pos.ne', fun _ => (Int.emod_lt_of_pos _ pos).le⟩, fun Ω h => ?_⟩⟩
  suffices H : ∀ r q : Fin (g + g) → ℤ,
      coord Ω (fun i => (r i + 4 * N ^ 2 * q i : ℤ) / N) = coord Ω fun i => r i / N by
    rw [← H (fun i => m i % (4 * N ^ 2)) fun i => m i / (4 * N ^ 2)]
    simp only [Int.emod_add_mul_ediv]
  intro r q
  ext β
  have H := LevelRing.B.per4 (LevelRing.stk.facts g).toFacts (Ω := Ω) h β (fun i => r i * (N : ℝ)⁻¹) (N • q)
  obtain ⟨k, hk⟩ := exists_riemannForm_eq r q (N : ℝ)⁻¹ (4 * N)
  rw [show MumfordTateTateForms.zr (4 • N • q) = fun i => q i * (4 * N : ℝ) from funext fun i => by simp [MumfordTateTateForms.zr]; ring,
    MumfordTateTateForms.RealAlternatingForm, standardRiemannForm_eq_riemannForm, hk, MumfordTateTateForms.ee, Complex.exp_eq_one_iff.2 ⟨2 * k, by push_cast; field⟩, one_mul,
    x0_eq_coord, x0_eq_coord] at H
  exact (congrArg (coord Ω · β) (funext fun i => by push_cast [Pi.add_apply]; field)).trans H

theorem theta_pow_four (h : IsPeriodMatrix Ω) (x : Fin (g + g) → ℝ) :
    ∃ (q : (Fin (g + g) → Fin 2) → ℚ) (β : _ → Quarter g),
      theta Ω x ^ 4 = ∑ η, q η * (coord Ω (x + x) (β η) * null Ω (β η) ^ 3) := by
  let β (η : Fin (g + g) → Fin 2) : Quarter g := fun i => ⟨2 * η i, by omega⟩
  refine ⟨fun η => (-1) ^ (MumfordTateTateForms.fs (LevelRing.iz η) ⬝ᵥ MumfordTateTateForms.sn (LevelRing.iz η)) / 2 ^ g, β,
    mul_left_cancel₀ (pow_ne_zero g two_ne_zero) ?_⟩
  have H := LevelRing.rieRow_of g Ω h fun _ => x
  have e : LevelRing.hd (fun _ => x) = ![x + x, 0, 0, 0] := funext fun k => by
    fin_cases k <;> simp [LevelRing.hd]
    module
  rw [Fin.prod_const, e] at H
  rw [← thetaConstant_eq_theta, H, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  have e : MumfordTateTateForms.tr (MumfordTateTateForms.rr 2 (LevelRing.iz η)) (MumfordTateTateForms.thetaConstantWithChar Ω) = MumfordTateTateForms.X0 Ω (β η) :=
    congrArg (MumfordTateTateForms.tr · _) (funext fun i => by simp [MumfordTateTateForms.rr, LevelRing.iz, MumfordTateTateForms.ch, β]; ring)
  simp [e, x0_eq_coord, Fin.prod_univ_four, null]
  field

theorem valuation_coord_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
    (hv : ∀ c, IsAlgebraic ℚ c → v c ≤ 1) (h : IsPeriodMatrix Ω) {B : Γ} (hB : ∀ β, v (null Ω β) ≤ B)
    (hN : N ≠ 0) (m : Fin (g + g) → ℤ) (β : Quarter g) :
    v (coord Ω (fun i => m i / (4 * N : ℕ)) β) ≤ B := by
  obtain ⟨s, fin, hs⟩ := exists_finite_labels g (mul_ne_zero four_ne_zero hN)
  obtain ⟨m₀, -, max⟩ := s.exists_max_image (fun m => v (theta Ω fun i => m i / (4 * N : ℕ))) fin
    ((hs 0).imp fun _ => And.left)
  obtain ⟨q, δ, e⟩ := theta_pow_four h fun i => m₀ i / (4 * N : ℕ)
  generalize theta Ω (fun i => m₀ i / (4 * N : ℕ)) = z at max e
  have le (m : Fin (g + g) → ℤ) (β) : v (coord Ω (fun i => m i / (4 * N : ℕ)) β) ≤ v z := by
    obtain ⟨m', hm', e⟩ := hs fun i => m i + N * (β i : ℕ)
    have zero (x) : coord Ω x 0 = theta Ω x := by rw [← x0_eq_coord, LevelRing.B.thetaChar_zero_eq_theta, thetaConstant_eq_theta]
    rw [coord, map_mul]
    refine mul_le_of_le_one_of_le (hv _ ?_) (le_of_eq_of_le ?_ (max m' hm'))
    · obtain ⟨k, hk⟩ := exists_riemannForm_eq (fun i => (β i : ℕ)) m 4⁻¹ ((4 * N : ℕ) : ℝ)⁻¹
      simp only [Int.cast_natCast, ← div_eq_mul_inv] at hk
      rw [hk]
      convert ((Complex.isIntegral_exp_rat_mul_pi_mul_I (k / 4 / (4 * N))).tower_top (A := ℚ)).isAlgebraic
        using 2
      push_cast
      ring
    · rw [← zero fun i => m' i / (4 * N : ℕ), ← e Ω h, zero]
      congr 2
      exact funext fun i => by push_cast [Pi.add_apply]; field
  have H : v (z ^ 4) ≤ v z * B ^ 3 := by
    rw [e]
    refine v.map_sum_le fun η _ => ?_
    rw [map_mul, map_mul, map_pow]
    refine mul_le_of_le_one_of_le (hv _ (isAlgebraic_algebraMap (q η)))
      (mul_le_mul' ?_ (pow_le_pow_left' (hB _) _))
    simpa only [Pi.add_def, Int.cast_add, add_div] using le (m₀ + m₀) (δ η)
  rw [map_pow, pow_succ'] at H
  refine (le m β).trans (not_lt.1 fun lt => H.not_gt ?_)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt zero_le three_ne_zero) (lt_of_le_of_lt zero_le lt)

theorem torsionPoint_div_mem_hull (h : IsPeriodMatrix Ω) {G : Set ℂ} (hG : moduli Ω ⊆ G) (hN : N ≠ 0)
    {β₀ : Quarter g} (h₀ : null Ω β₀ ≠ 0) (m : Fin (g + g) → ℤ) (β : Quarter g) :
    torsionPoint Ω N m β / null Ω β₀ ∈ hull G := mem_hull_of_forall fun V hV => by
  have mem (c : ℂ) : c / null Ω β₀ ∈ V ↔ V.valuation c ≤ V.valuation (null Ω β₀) := by
    rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (V.valuation.pos_iff.2 h₀)]
  rw [mem, torsionPoint]
  convert valuation_coord_le V.valuation (fun c k => V.valuation_le_one ⟨c, hV c (mem_hull_of_isAlgebraic k)⟩)
    h (fun β => (mem _).1 (hV _ (subset_hull (hG ⟨β, β₀, rfl⟩)))) hN (32 * m ·) β using 3
  exact funext fun i => by push_cast; ring

end MainClauses.AnabelianReciprocity.ProP.Index.Specialise
