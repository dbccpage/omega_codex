import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.AmbientsPlaces

open Matrix
open scoped Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.NodeJetData
open HeightLimitLattices
open MumfordTateTateForms.N (mx)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {I L C R S : Type} [CommRing R] [CommRing S]
theorem bin_mul {w : ℕ} (y y' : R) (a : ℕ) (b : Fin w) :
    ∑ g : Fin w, (((g : ℕ).choose a : R) * y ^ (g - a : ℕ)) * (((b : ℕ).choose g : R) * y' ^ (b - g : ℕ)) = ((b : ℕ).choose a : R) * (y + y') ^ (b - a : ℕ) := by
  have := congrArg (Polynomial.coeff · a) (add_pow (Polynomial.X + Polynomial.C y) (Polynomial.C y') b)
  simp only [add_assoc, ← map_add, ← map_pow, Polynomial.finset_sum_coeff, ← map_natCast (Polynomial.C : R →+* _), mul_assoc, ← map_mul,
    Polynomial.coeff_mul_C, Polynomial.coeff_X_add_C_pow] at this
  rw [mul_comm, this, Fin.sum_univ_eq_sum_range fun g => ((g.choose a : R) * y ^ (g - a)) * (((b : ℕ).choose g : R) * y' ^ (b - g : ℕ))]
  refine (Finset.sum_subset (Finset.range_mono b.2) fun g _ h => ?_).symm.trans (Finset.sum_congr rfl fun _ _ => by ring)
  simp [Nat.choose_eq_zero_of_lt (show (b : ℕ) < g by simpa using h)]
variable [Fintype I] [DecidableEq I]
def bn (w : ℕ) (y : I → R) : Matrix (I → Fin w) (I → Fin w) R := fun α β => ∏ u, ((β u : ℕ).choose (α u) : R) * y u ^ (β u - α u : ℕ)
theorem binomialMatrix_mul (w : ℕ) (y y' : I → R) (α β) : ∑ γ, bn w y α γ * bn w y' γ β = bn w (y + y') α β := by
  simp only [bn, Pi.add_apply, ← bin_mul, Finset.prod_univ_sum, Fintype.piFinset_univ, ← Finset.prod_mul_distrib]
omit [DecidableEq I] in
theorem binomialMatrix_self (w : ℕ) (y : I → R) (α) : bn w y α α = 1 := by simp [bn]
omit [DecidableEq I] in
theorem binomialMatrix_zero_of_ne {w : ℕ} {α β} (e : α ≠ β) : bn w (0 : I → R) α β = 0 := by
  obtain ⟨u, h⟩ := Function.ne_iff.1 e
  refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h | h
  · rw [Pi.zero_apply, zero_pow (by omega), mul_zero]
  · simp [Nat.choose_eq_zero_of_lt h]
theorem one_mem' {d : AddSubgroup R} (o : 1 ∈ d) (y z : I) : (1 : Matrix I I R) y z ∈ d := by rw [Matrix.one_apply]; split_ifs; exacts [o, zero_mem _]
theorem aff_unit {h : Aff I C R} (u : IsUnit h.a) : IsUnit h := by
  have : h = (Aff.tr h.b).1 * Aff.lin h.a := Aff.ext (by simp [Aff.tr, Aff.lin]) (by simp [Aff.tr, Aff.lin])
  exact this ▸ (Aff.tr _).isUnit.mul (u.map Aff.lin)
variable [Fintype L] [DecidableEq L] (e : I → L)
def ae (h : Aff I C R) : Aff L C R := ⟨1 + mx R e * (h.a - 1) * (mx R e)ᵀ, mx R e * h.b⟩
theorem ae_one : ae e (1 : Aff I C R) = 1 := Aff.ext (by simp [ae]) (by simp [ae])
theorem ae_a (h : Aff I C R) (y z) : (ae e h).a y z = (1 : Matrix L L R) y z + ∑ a, ∑ b, if y = e a ∧ z = e b then (h.a - 1) a b else 0 := by
  simp only [ae, Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_apply, mx, transpose_apply, Finset.mul_sum, ite_and]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp)
theorem ae_b (h : Aff I C R) (y s) : (ae e h).b y s = ∑ a, if y = e a then h.b a s else 0 := by
  simp only [ae, Matrix.mul_apply, mx]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
theorem ae_map (f : R →+* S) (h : Aff I C R) : Aff.map f (ae e h) = ae e (Aff.map f h) := Aff.ext (Matrix.ext fun y z => by
    rw [ae_a]; change f _ = _; rw [ae_a]; simp only [map_add, map_sum, apply_ite f, Matrix.sub_apply, Matrix.one_apply, map_sub, map_one, map_zero]; rfl)
  (Matrix.ext fun y z => by rw [ae_b]; change f _ = _; rw [ae_b]; simp only [map_sum, apply_ite f, map_zero]; rfl)
theorem ae_mem {d : AddSubgroup R} (o : 1 ∈ d) {h : Aff I C R} (a : ∀ y z, h.a y z ∈ d) (b : ∀ y s, h.b y s ∈ d) (y) :
    (∀ z, (ae e h).a y z ∈ d) ∧ ∀ s, (ae e h).b y s ∈ d :=
  ⟨fun z => ae_a e h y z ▸ add_mem (one_mem' o _ _) (sum_mem fun _ _ => sum_mem fun _ _ => by split_ifs; exacts [sub_mem (a _ _) (one_mem' o _ _), zero_mem _]),
    fun s => ae_b e h y s ▸ sum_mem fun _ _ => by split_ifs; exacts [b _ _, zero_mem _]⟩
variable {e} (i : e.Injective)
include i
theorem mxT : (mx R e)ᵀ * mx R e = 1 := by ext x y; simp [Matrix.mul_apply, mx, Matrix.one_apply, i.eq_iff, eq_comm]
theorem ae_mul (h h' : Aff I C R) : ae e (h * h') = ae e h * ae e h' := by
  have t : ∀ {C : Type} (M : Matrix I C R), (mx R e)ᵀ * (mx R e * M) = M := fun M => by rw [← Matrix.mul_assoc, mxT i, Matrix.one_mul]
  refine Aff.ext ?_ ?_ <;> simp only [ae, Aff.mul_a, Aff.mul_b, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, t,
    Matrix.one_mul, Matrix.mul_one] <;> abel

end TranscendenceDegreeOne.E.NodeJetData
