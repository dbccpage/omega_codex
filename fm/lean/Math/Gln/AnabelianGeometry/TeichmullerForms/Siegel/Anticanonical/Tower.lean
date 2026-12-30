import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Anticanonical.GroupAlgebra

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical
open Matrix

variable {p : ℕ} [hp : Fact p.Prime] {n : Type}

def torsion (j : n → ZMod (p ^ 2)) : n → ℚ_[p] := fun i => (j i).val / p ^ 2

@[simp] theorem torsion_zero : torsion (0 : n → ZMod (p ^ 2)) = 0 := by ext; simp [torsion]

omit hp in
theorem sq_nsmul_eq_zero (j : n → ZMod (p ^ 2)) : p ^ 2 • j = 0 := by
  ext i
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem norm_intCast_div_le_one_iff (m : ℤ) : ‖(m / p ^ 2 : ℚ_[p])‖ ≤ 1 ↔ (m : ZMod (p ^ 2)) = 0 := by
  have := hp.out.pos
  rw [norm_div, Padic.norm_p_pow, div_le_one (by positivity), Padic.norm_int_le_pow_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

theorem norm_torsion_apply_le_one_iff (j : n → ZMod (p ^ 2)) (i : n) : ‖torsion j i‖ ≤ 1 ↔ j i = 0 := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, torsion] using norm_intCast_div_le_one_iff (p := p) (j i).val

variable [Fintype n]

theorem norm_torsion_le (j : n → ZMod (p ^ 2)) : ‖torsion j‖ ≤ p ^ 2 :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [torsion, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)

theorem norm_torsion_sub_le (l j : n → ZMod (p ^ 2)) : ‖torsion (l - j) - (torsion l - torsion j)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    have h := norm_intCast_div_le_one_iff (p := p) ((l i - j i).val - ((l i).val - (j i).val))
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self, iff_true, sub_div] at h
    exact h

section ring
variable {R : Type*} [CommRing R]

def IsPeriodic (T : (n → ℚ_[p]) → (n → ℚ_[p]) → R) : Prop := ∀ a b m, ‖m‖ ≤ 1 → T (a + m) b = T a b

variable [DecidableEq n]

structure IsTower (ψ : ℚ_[p] → R) (T : ℕ → (n → ℚ_[p]) → (n → ℚ_[p]) → R) : Prop where
  periodic : ∀ k, IsPeriodic (T k)
  add_right : ∀ k a b m, ‖m‖ ≤ 1 → T k a (b + m) = ψ (a ⬝ᵥ m) * T k a b
  succ : ∀ k a b, T (k + 1) a b = ∑ j : n → ZMod p, T k (fun i => ((j i).val + a i) / p) ((p : ℚ_[p]) • b)

def convolve (T U : (n → ℚ_[p]) → (n → ℚ_[p]) → R) (a b a' b' : n → ℚ_[p]) : R :=
  ∑ j, T (a + torsion j) b * U (a' - torsion j) b'

def schroeterDefect (T F : (n → ℚ_[p]) → (n → ℚ_[p]) → R) (a b a' b' : n → ℚ_[p]) : R :=
  convolve F T a b a' ((p : ℚ_[p]) ^ 2 • b') - convolve T F a ((p : ℚ_[p]) ^ 2 • b) a' b'

variable {ψ : ℚ_[p] → R} {T : ℕ → (n → ℚ_[p]) → (n → ℚ_[p]) → R}

theorem IsTower.map {S : Type*} [CommRing S] {ψ' : ℚ_[p] → S} (h : IsTower ψ T) (f : R →+ S)
    (hf : ∀ t x, f (ψ t * x) = ψ' t * f x) : IsTower ψ' fun k a b => f (T k a b) where
  periodic k a b m hm := congrArg f (h.periodic k a b m hm)
  add_right k a b m hm := by rw [h.add_right k a b m hm, hf]
  succ k a b := by rw [h.succ, map_sum]

theorem IsTower.sum_torsion (h : IsTower ψ T) (k : ℕ) (a b : n → ℚ_[p]) :
    ∑ j, T k (a + torsion j) ((p : ℚ_[p]) ^ 2 • b) = T (k + 2) ((p : ℚ_[p]) ^ 2 • a) b := by
  have h0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let f (j : n → ZMod (p ^ 2)) : (n → ZMod p) × (n → ZMod p) := (fun i => (j i).val, fun i => ((j i).val / p : ℕ))
  have hf (j i) : (j i).val = ((f j).1 i).val + p * ((f j).2 i).val := by
    simp only [f, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ((j i).val_lt.trans_eq (sq p))), Nat.mod_add_div]
  simp only [h.succ, ← Fintype.sum_prod_type', smul_smul, ← sq]
  refine Fintype.sum_bijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨fun j l e => funext fun i => ZMod.val_injective _ (by rw [hf j, hf l, e]), by simp [sq, mul_pow]⟩) _ _ fun j => ?_
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, torsion, hf j i, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

end ring

variable {K : Type*} [NormedField K] {T F : (n → ℚ_[p]) → (n → ℚ_[p]) → K}

theorem IsPeriodic.pow (h : IsPeriodic T) (k : ℕ) : IsPeriodic (T ^ k) := fun a b m hm => by simp [h a b m hm]

variable [DecidableEq n]

def coset (T : (n → ℚ_[p]) → (n → ℚ_[p]) → K) (a b : n → ℚ_[p]) : AddMonoidAlgebra K (n → ZMod (p ^ 2)) :=
  ofFun fun j => T (a + torsion j) b

@[simp] theorem coeff_coset (a b j) : (coset T a b).coeff j = T (a + torsion j) b := rfl

theorem coeff_coset_mul (hF : IsPeriodic F) (a b a' b' l) :
    (coset T a b * coset F a' b').coeff l = convolve T F a b (a' + torsion l) b' := by
  rw [coeff_mul_eq_sum]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← hF _ _ _ (norm_torsion_sub_le l j), coeff_coset]
  congr 1
  abel

theorem schroeterDefect_eq_coeff (hT : IsPeriodic T) (hF : IsPeriodic F) (a b a' b' l) :
    schroeterDefect T F a b (a' + torsion l) b' =
      (coset F a b * coset T a' ((p : ℚ_[p]) ^ 2 • b') - coset T a ((p : ℚ_[p]) ^ 2 • b) * coset F a' b').coeff l := by
  simp [coeff_coset_mul, hT, hF, schroeterDefect]

theorem coset_mul_eq (hT : IsPeriodic T) (hF : IsPeriodic F) (h : schroeterDefect T F = 0) (a b a' b') :
    coset F a b * coset T a' ((p : ℚ_[p]) ^ 2 • b') = coset T a ((p : ℚ_[p]) ^ 2 • b) * coset F a' b' := by
  rw [← sub_eq_zero]
  ext l
  rw [← schroeterDefect_eq_coeff hT hF, h]
  rfl

theorem sum_coeff_mul {J : Type*} [Fintype J] [AddCommGroup J] (x y : AddMonoidAlgebra K J) :
    ∑ j, (x * y).coeff j = (∑ j, x.coeff j) * ∑ j, y.coeff j := by
  simp only [coeff_mul_eq_sum]
  rw [Finset.sum_comm, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => (Equiv.subRight j).sum_comp fun l => x.coeff j * y.coeff l

end MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical
