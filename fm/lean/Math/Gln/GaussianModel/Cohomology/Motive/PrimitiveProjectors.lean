import Gln.GaussianModel.Cohomology.Motive.PairingNondegeneracy
import Gln.GaussianModel.Cohomology.CommutingProjectors.Main
import Gln.GaussianModel.Cohomology.Spreading.Main
import Gln.GaussianModel.Cohomology.Variety.Components
import Gln.GaussianModel.Cohomology.Variety.Bertini
import Gln.GaussianModel.Cohomology.Variety.SubschemeClass
namespace GaussianCohomology.Motive
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace
variable {k R : Type} [Field k] [Infinite k] [OpField R] [Algebra k R] {T X : Variety k} [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth]

theorem primitive_nonneg [IsHard (lin R)] {m : ℕ} {g : X.G} {x : ClassSpace X R} (hd : X.PureDim (2 * m)) (hg : X.Ample g) (z : logLine g * x = 0) :
    0 ≤ (-1) ^ m * x ⬝ x := by
  have := (isCov_primitive (φ := x ⊠ x) hd hg (by simp [z])).nonneg x
  obtain h | h := eq_or_ne (x ⬝ x) 0
  · simp [h]
  · exact nonneg_of_mul_nonneg_left (by simpa [mul_assoc] using this) (mul_self_pos.2 h)

theorem _root_.GaussianCohomology.IsProj.primitive [IsHard (lin R)] [AlgClosed R] {e : CorrespondenceSpace X X R} {m : ℕ} {g : X.G} (he : IsProj e) (hd : X.PureDim (2 * m))
    (hg : X.Ample g) (z : mult (logLine g) ⊚ e = 0) :
    ∃ (n : ℕ) (x : Fin n → ClassSpace X R), (∀ i j, x i ⬝ x j = if i = j then (-1) ^ m else 0) ∧ e = (-1 : ℝ) ^ m • ∑ i, x i ⊠ x i :=
  have ⟨n, x, _, h⟩ := he.exists_squares (ε := (-1) ^ m) (by simp [← mul_pow]) (by simpa [he.symm, he.idem] using isCov_primitive hd hg z)
  ⟨n, x, h⟩

variable (R) in
theorem hyperplane {d : ℕ} (h : X.PureDim (d + 1)) : ∃ (g : X.G) (Y : Variety k) (_ : Y.Projective) (_ : Y.IsSmooth) (i : Map Y X) (_ : i.Linear),
    X.Ample g ∧ Y.PureDim d ∧ push i 1 ∣ (logLine g : ClassSpace X R) := by
  obtain ⟨_, v⟩ := X.exists_veryAmple
  obtain ⟨f, rfl, t⟩ := v.exists_transversal
  refine ⟨f.deg, _, inferInstance, t.isSmooth, X.cutMap _, inferInstance, v.polarises.ample, t.pureDim h, ?_⟩
  rw [← pull_one (X.cutMap (.span {f.val})), push_pull_divisor (Map.cuts_cutMap _) t.regularSeq]
  exact dvd_logLine _

variable (R X) in
theorem components : ∑ c : X.Component, push (X.cutMap c.1.ideal) 1 = (1 : ClassSpace X R) := by
  rw [← ord_O, ← (isAdditive_ord R).sum_components]
  exact Finset.sum_congr rfl fun c _ => push_cutMap_one R _

theorem logLine_dim_zero (h : X.PureDim 0) (g : X.G) : (logLine g : ClassSpace X R) = 0 := by
  simpa [logLine] using congr($(chern_pow (R := R) g (n := 1) (Nat.lt_succ_of_le (ciSup_le' h.dim_le))) 1)

end GaussianCohomology.Motive
