import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.TestVector

namespace ArtinSoluble.P.Boundary
open Phase
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  (B : Boundary p C)

theorem ultraC (_ : Boundary p C) : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)

theorem norm_prime_eq_inv₈ (_ : Boundary p C) : ‖(p : C)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] _),
    norm_algebraMap', Padic.norm_p]

instance ultraT : IsUltrametricDist B.T := by
  have := B.ultraC
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  rw [← B.norm_sharp, show B.sharp (x + y) = B.sharp (x + y) - B.sharp x - B.sharp y + (B.sharp x + B.sharp y) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((B.sharp_add x y).trans ?_) ?_)
  · exact mul_le_of_le_one_left (by positivity) (Nat.cast_inv_le_one p)
  · simpa only [B.norm_sharp] using IsUltrametricDist.norm_add_le_max (B.sharp x) (B.sharp y)

theorem teichmuller_apply (n : ℕ) (x : B.T) : B.tm n x = B.sharp ((B.fr⁻¹ ^ n) x) := rfl

theorem norm_teichmuller_pow (n : ℕ) (x : B.T) : ‖B.tm n x‖ ^ p ^ n = ‖x‖ := by
  have h (y : B.T) : ‖B.fr⁻¹ y‖ ^ p = ‖y‖ := by
    rw [← B.norm_sharp, ← norm_pow, ← B.sharp_fr, B.norm_ς, B.norm_sharp]
    exact congrArg _ (B.fr.apply_symm_apply y)
  rw [teichmuller_apply, B.norm_sharp]
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, pow_mul, ← h x, ← ih (B.fr⁻¹ x)]; rfl

noncomputable def teich (n : ℕ) : Teich p B.T C where
  tm := B.tm n
  e := ((p ^ n : ℕ) : ℝ)⁻¹
  e_pos := by have := hp.1.pos; positivity
  normTeichmuller₂ x := by rw [← B.norm_teichmuller_pow n x, Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero _ hp.1.ne_zero)]
  ε := (p : ℝ)⁻¹
  ε_pos := by have := hp.1.pos; positivity
  ε_lt := inv_lt_one_of_one_lt₀ (mod_cast hp.1.one_lt)
  norm_p := B.norm_prime_eq_inv₈.le
  add x y := by simpa only [teichmuller_apply, map_add, B.norm_sharp] using B.sharp_add _ _

end ArtinSoluble.P.Boundary
