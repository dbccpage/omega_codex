import Mathlib
noncomputable section
open Matrix
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
variable {k n W : Type} [Field k] [Finite k] [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem char_real (f : AddChar ℝ k) (t : ℝ) : f t = 1 := by
  obtain ⟨u, e⟩ := f.val_isUnit (t / Nat.card kˣ)
  rw [← mul_div_cancel₀ t (Nat.cast_ne_zero.2 (Nat.card_pos (α := kˣ)).ne'), ← nsmul_eq_mul, f.map_nsmul_eq_pow, ← e,
    ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]

theorem char_matrix (F : Matrix n n ℝ →* k) {M : Matrix n n ℝ} (h : 0 < M.det) : F M = 1 := by
  rcases isEmpty_or_nonempty n with _ | ⟨⟨o⟩⟩
  · rw [Subsingleton.elim M 1, map_one]
  refine diagonal_transvection_induction (F · = 1) M (fun D e => ?_) (fun t => ?_) fun A B a b => by simp [a, b]
  · let G := F.comp (diagonalRingHom n ℝ).toMonoidHom
    let ψ := G.comp (MonoidHom.mulSingle (fun _ => ℝ) o)
    have sw (A : Matrix n n ℝ) (e : n ≃ n) : F (A.submatrix e e) = F A := by
      conv_lhs => rw [← mul_one A, ← submatrix_mul_equiv _ _ _ (.refl n), map_mul, mul_comm, ← map_mul, submatrix_mul_equiv]
      simp
    have : G D = ψ M.det := by
      conv_lhs => rw [← Finset.univ_prod_mulSingle D, map_prod]
      rw [← e, det_diagonal, map_prod]
      refine Finset.prod_congr rfl fun i _ => (sw (diagonal _) (.swap i o)).symm.trans ?_
      rw [submatrix_diagonal_equiv]
      exact congrArg G (by simp [Pi.mulSingle_comp_equiv])
    rw [← Real.exp_log h] at this
    exact this.trans (char_real ⟨fun t => ψ t.exp, by simp, by simp [Real.exp_add]⟩ _)
  · exact char_real ⟨fun c => F (transvection t.i t.j c), by simp, fun a b => by
      rw [← map_mul, transvection_mul_transvection_same _ _ t.hij]⟩ t.c

theorem char_pos (χ : (Module.End ℝ W)ˣ →* kˣ) {g : (Module.End ℝ W)ˣ} (h : 0 < LinearMap.det g.val) : χ g = 1 := by
  classical
  let F : Module.End ℝ W →* k := ⟨⟨fun a => if u : IsUnit a then χ u.unit else 0, by simp⟩, fun a b => by
    by_cases u : IsUnit a <;> by_cases v : IsUnit b <;> simp [u, v, IsUnit.mul_iff]
    rw [← Units.val_mul, ← map_mul]; congr 2; ext1; rfl⟩
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ W)
  simpa [F] using char_matrix (F.comp e.symm.toMonoidHom) (M := e g) (h.trans_eq (LinearMap.det_toMatrix _ _).symm)

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
