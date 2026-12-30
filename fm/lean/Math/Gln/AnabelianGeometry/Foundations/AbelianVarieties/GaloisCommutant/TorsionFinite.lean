import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.TorsionFiniteness₂

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix

variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n]

theorem norm_mulVec_le_one (D : Matrix n n ℚ_[l]) (w : n → ℚ_[l]) (hD : ∀ i j, ‖D i j‖ ≤ 1)
    (hw : ∀ j, ‖w j‖ ≤ 1) : ∀ i, ‖(D *ᵥ w) i‖ ≤ 1 := by
  intro i
  let a : n → ℤ_[l] := fun j => ⟨D i j, hD i j⟩
  let b : n → ℤ_[l] := fun j => ⟨w j, hw j⟩
  let d : ℤ_[l] := ∑ j, a j * b j
  have hd : (d : ℚ_[l]) = (D *ᵥ w) i := by
    simp [d, a, b, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => rfl
  rw [← hd]
  exact d.2

theorem boundM (M : Matrix n n ℚ_[l]) : ∃ N : ℕ, ∀ i j, ‖(l : ℚ_[l]) ^ N * M i j‖ ≤ 1 := by
  let f : n × n → ℚ_[l] := fun q => M q.1 q.2
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖f‖ hl1
  refine ⟨N, fun i j => ?_⟩
  have h1 : ‖M i j‖ ≤ ‖f‖ := norm_le_pi_norm f (i, j)
  have hpos : (0 : ℝ) < (l : ℝ) ^ N := pow_pos (by linarith) N
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ hpos, mul_one]
  exact (h1.trans hN.le)

theorem torFin {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (m : ℕ)
    (hm : Finite (T.TorsionQuotient m)) : {y : ThetaQuotientGroup T | m • y = 0}.Finite := by
  let f : T.TorsionQuotient m →+ ThetaQuotientGroup T := QuotientAddGroup.map _ _ (T.TorsionPreimageSubgroup m).subtype (fun x hx => hx)
  refine (Set.finite_range f).subset ?_
  intro y hy
  obtain ⟨A, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hA : A ∈ T.TorsionPreimageSubgroup m := by
    show m • A ∈ T.Λ
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact hy
  exact ⟨QuotientAddGroup.mk ⟨A, hA⟩, rfl⟩

end PadicSections.G.TorsionFiniteness₂
