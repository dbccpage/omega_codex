import Mathlib

open Matrix
open scoped InnerProductSpace

namespace Science.PsdCompletion

variable {𝕜 n E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype n]

theorem exists_isometry_of_gram_eq [FiniteDimensional 𝕜 E] {u w : n → E} (h : gram 𝕜 u = gram 𝕜 w) :
    ∃ Q : E →ₗᵢ[𝕜] E, ∀ a, Q (u a) = w a := by
  classical
  replace h (a b) : ⟪u a, u b⟫_𝕜 = ⟪w a, w b⟫_𝕜 := congrFun₂ h a b
  set Lu := Fintype.linearCombination 𝕜 u with hLu
  set Lw := Fintype.linearCombination 𝕜 w with hLw
  have hn (x) : ‖Lw x‖ = ‖Lu x‖ := by
    have : ⟪Lw x, Lw x⟫_𝕜 = ⟪Lu x, Lu x⟫_𝕜 := by
      simp only [hLu, hLw, Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, h]
    rw [@norm_eq_sqrt_re_inner 𝕜, @norm_eq_sqrt_re_inner 𝕜 _ _ _ _ (Lu x), this]
  obtain ⟨s, hs⟩ := Lu.rangeRestrict.exists_rightInverse_of_surjective Lu.range_rangeRestrict
  have hs' (y : LinearMap.range Lu) : Lu (s y) = y := congrArg Subtype.val (LinearMap.congr_fun hs y)
  let f : LinearMap.range Lu →ₗᵢ[𝕜] E := ⟨Lw ∘ₗ s, fun y => by rw [LinearMap.comp_apply, hn, hs']; rfl⟩
  refine ⟨f.extend, fun a => ?_⟩
  have e1 : Lu (Pi.single a 1) = u a := by simp [hLu]
  have e2 : Lw (Pi.single a 1) = w a := by simp [hLw]
  refine (f.extend_apply ⟨u a, _, e1⟩).trans ?_
  change Lw (s ⟨u a, _, e1⟩) = w a
  rw [← e2, ← sub_eq_zero, ← map_sub, ← norm_eq_zero, hn, map_sub, hs', e1]
  simp

end Science.PsdCompletion

namespace Science.UnitaryFactors

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

theorem exists_unitary_mul_of_gram_eq [DecidableEq m] {X Y : Matrix m n 𝕜} (h : Xᴴ * X = Yᴴ * Y) :
    ∃ U ∈ unitaryGroup m 𝕜, Y = U * X := by
  have g (Z : Matrix m n 𝕜) : gram 𝕜 (fun j => (WithLp.toLp 2 (Z.col j) : EuclideanSpace 𝕜 m)) = Zᴴ * Z := by
    ext i j
    simp [PiLp.inner_apply, mul_apply, mul_comm]
  obtain ⟨Q, hQ⟩ := PsdCompletion.exists_isometry_of_gram_eq ((g X).trans (h.trans (g Y).symm))
  obtain ⟨U, hU⟩ := (toEuclideanLin (𝕜 := 𝕜) (m := m) (n := m)).surjective Q.toLinearMap
  refine ⟨U, mem_unitaryGroup_iff'.2 (toEuclideanLin.injective ?_), ?_⟩
  · rw [star_eq_conjTranspose, toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint, hU, toLpLin_one]
    exact LinearMap.ext fun x => ext_inner_left 𝕜 fun y => by simp
  · ext i j
    have := congrArg (· i) ((LinearMap.congr_fun hU _).trans (hQ j))
    exact this.symm

end Science.UnitaryFactors
