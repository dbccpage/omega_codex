import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Defs

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [Field Cp] [CharZero Cp]

def binomialPolynomial (Cp : Type) [Field Cp] (k : ℕ) : Polynomial Cp :=
  Polynomial.C ((k.factorial : Cp)⁻¹) * descPochhammer Cp k

theorem map_choose_eq_eval_binomialPolynomial (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) (k : ℕ) :
    ι (Ring.choose a k) = (binomialPolynomial Cp k).eval (ι a) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose a k
  have h2 : ι ((descPochhammer ℤ k).smeval a) = (descPochhammer Cp k).eval (ι a) := by
    rw [← Polynomial.aeval_eq_smeval, ← descPochhammer_map (Int.castRingHom Cp),
      Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  rw [h1, nsmul_eq_mul, map_mul, map_natCast] at h2
  have hk : (k.factorial : Cp) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [binomialPolynomial, Polynomial.eval_mul, Polynomial.eval_C, ← h2, ← mul_assoc,
    inv_mul_cancel₀ hk, one_mul]

def polyBinomialSeries (q : Polynomial Cp) : MvPowerSeries (Fin 1) (Polynomial Cp) :=
  fun I => (binomialPolynomial Cp (I 0)).comp q

theorem coeff_map_polyBinomialSeries (q : Polynomial Cp) (x : Cp) (I : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff I (MvPowerSeries.map (Polynomial.evalRingHom x) (polyBinomialSeries q)) =
      (binomialPolynomial Cp (I 0)).eval (q.eval x) := by
  rw [MvPowerSeries.coeff_map]
  show Polynomial.eval x ((binomialPolynomial Cp (I 0)).comp q) = _
  rw [Polynomial.eval_comp]

theorem map_polyBinomialSeries_eq_padicBinomialSeries (ι : ℤ_[p] →+* Cp) (q : Polynomial Cp) (x : Cp) (c : ℤ_[p])
    (h : q.eval x = ι c) :
    MvPowerSeries.map (Polynomial.evalRingHom x) (polyBinomialSeries q) = padicBinomialSeries₂ ι c := by
  ext I
  rw [coeff_map_polyBinomialSeries, coeff_padicBinomialSeries, map_choose_eq_eval_binomialPolynomial, h]

theorem map_evalRingHom_map_C (f : MvPowerSeries (Fin 1) Cp) (x : Cp) :
    MvPowerSeries.map (Polynomial.evalRingHom x) (MvPowerSeries.map Polynomial.C f) = f := by
  ext I
  simp [MvPowerSeries.coeff_map]

theorem ext_of_map_evalRingHom_natCast (Φ Ψ : MvPowerSeries (Fin 1) (Polynomial Cp))
    (h : ∀ n : ℕ, MvPowerSeries.map (Polynomial.evalRingHom (n : Cp)) Φ =
      MvPowerSeries.map (Polynomial.evalRingHom (n : Cp)) Ψ) : Φ = Ψ := by
  refine MvPowerSeries.ext fun I => ?_
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : Cp)) Nat.cast_injective
  intro n
  have := congrArg (MvPowerSeries.coeff I) (h n)
  simpa [MvPowerSeries.coeff_map] using this

theorem finOne_eq_single_iff (I : Fin 1 →₀ ℕ) (m : ℕ) : I = Finsupp.single 0 m ↔ I 0 = m := by
  constructor
  · rintro rfl
    simp
  · intro h
    refine Finsupp.ext fun i => ?_
    fin_cases i
    simp [h]

theorem padicBinomialSeries_natCast_eq_pow (ι : ℤ_[p] →+* Cp) (n : ℕ) :
    padicBinomialSeries₂ ι (n : ℤ_[p]) = (1 + MvPowerSeries.X 0) ^ n := by
  ext I
  rw [coeff_padicBinomialSeries, Ring.choose_natCast, map_natCast, add_comm, add_pow, map_sum]
  simp only [one_pow, mul_one, ← map_natCast (MvPowerSeries.C (σ := Fin 1) (R := Cp)),
    MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X_pow, finOne_eq_single_iff, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem padicBinomialSeries_natCast_add (ι : ℤ_[p] →+* Cp) (n m : ℕ) :
    padicBinomialSeries₂ ι ((n : ℤ_[p]) + m) = padicBinomialSeries₂ ι n * padicBinomialSeries₂ ι m := by
  rw [← Nat.cast_add, padicBinomialSeries_natCast_eq_pow, padicBinomialSeries_natCast_eq_pow, padicBinomialSeries_natCast_eq_pow, pow_add]

theorem add_natLeft (ι : ℤ_[p] →+* Cp) (n : ℕ) (b : ℤ_[p]) :
    padicBinomialSeries₂ ι ((n : ℤ_[p]) + b) = padicBinomialSeries₂ ι n * padicBinomialSeries₂ ι b := by
  have key : MvPowerSeries.map Polynomial.C (padicBinomialSeries₂ ι (n : ℤ_[p])) * polyBinomialSeries Polynomial.X =
      polyBinomialSeries (Polynomial.X + Polynomial.C (n : Cp)) := by
    apply ext_of_map_evalRingHom_natCast
    intro m
    rw [map_mul, map_evalRingHom_map_C, map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ (m : ℤ_[p]) (by simp),
      map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ ((n : ℤ_[p]) + m) (by simp [add_comm]), padicBinomialSeries_natCast_add]
  have := congrArg (MvPowerSeries.map (Polynomial.evalRingHom (ι b))) key
  rwa [map_mul, map_evalRingHom_map_C, map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ b (by simp),
    map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ ((n : ℤ_[p]) + b) (by simp [add_comm]), eq_comm] at this

theorem padicBinomialSeries_add_eq_mul (ι : ℤ_[p] →+* Cp) (a b : ℤ_[p]) :
    padicBinomialSeries₂ ι (a + b) = padicBinomialSeries₂ ι a * padicBinomialSeries₂ ι b := by
  have key : polyBinomialSeries Polynomial.X * MvPowerSeries.map Polynomial.C (padicBinomialSeries₂ ι b) =
      polyBinomialSeries (Polynomial.X + Polynomial.C (ι b)) := by
    apply ext_of_map_evalRingHom_natCast
    intro m
    rw [map_mul, map_evalRingHom_map_C, map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ (m : ℤ_[p]) (by simp),
      map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ ((m : ℤ_[p]) + b) (by simp), add_natLeft]
  have := congrArg (MvPowerSeries.map (Polynomial.evalRingHom (ι a))) key
  rwa [map_mul, map_evalRingHom_map_C, map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ a (by simp),
    map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ (a + b) (by simp), eq_comm] at this

theorem padicBinomialSeries_zero_eq_one (ι : ℤ_[p] →+* Cp) : padicBinomialSeries₂ ι 0 = 1 := by
  simpa using padicBinomialSeries_natCast_eq_pow ι 0

theorem padicBinomialSeries_pow (ι : ℤ_[p] →+* Cp) (b : ℤ_[p]) (n : ℕ) :
    padicBinomialSeries₂ ι b ^ n = padicBinomialSeries₂ ι ((n : ℤ_[p]) * b) := by
  induction n with
  | zero => simp [padicBinomialSeries_zero_eq_one]
  | succ n ih =>
    rw [pow_succ, ih, ← padicBinomialSeries_add_eq_mul]
    congr 1
    push_cast
    ring

theorem constantCoeff_padicBinomialSeries_eq_one (ι : ℤ_[p] →+* Cp) (b : ℤ_[p]) :
    MvPowerSeries.constantCoeff (padicBinomialSeries₂ ι b) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_padicBinomialSeries]
  simp

theorem hasSubst_padicBinomialSeries_sub_one (ι : ℤ_[p] →+* Cp) (b : ℤ_[p]) :
    MvPowerSeries.HasSubst (fun _ : Fin 1 => padicBinomialSeries₂ ι b - 1) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp [constantCoeff_padicBinomialSeries_eq_one])

theorem subst_padicBinomialSeries_natCast (ι : ℤ_[p] →+* Cp) (n : ℕ) (b : ℤ_[p]) :
    MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ ι b - 1) (padicBinomialSeries₂ ι (n : ℤ_[p])) =
      padicBinomialSeries₂ ι ((n : ℤ_[p]) * b) := by
  rw [padicBinomialSeries_natCast_eq_pow, ← MvPowerSeries.coe_substAlgHom (hasSubst_padicBinomialSeries_sub_one ι b), map_pow, map_add,
    map_one, MvPowerSeries.substAlgHom_X, add_sub_cancel, padicBinomialSeries_pow]

theorem subst_padicBinomialSeries (ι : ℤ_[p] →+* Cp) (a b : ℤ_[p]) :
    MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ ι b - 1) (padicBinomialSeries₂ ι a) = padicBinomialSeries₂ ι (a * b) := by
  have hg : MvPowerSeries.HasSubst
      (fun _ : Fin 1 => MvPowerSeries.map Polynomial.C (padicBinomialSeries₂ ι b - 1)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp [constantCoeff_padicBinomialSeries_eq_one])
  have key : MvPowerSeries.subst (fun _ : Fin 1 => MvPowerSeries.map Polynomial.C (padicBinomialSeries₂ ι b - 1))
      (polyBinomialSeries (Polynomial.X : Polynomial Cp)) =
        polyBinomialSeries (Polynomial.X * Polynomial.C (ι b)) := by
    apply ext_of_map_evalRingHom_natCast
    intro m
    rw [MvPowerSeries.map_subst hg, map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ (m : ℤ_[p]) (by simp),
      map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ ((m : ℤ_[p]) * b) (by simp; ring)]
    simp only [map_evalRingHom_map_C]
    exact subst_padicBinomialSeries_natCast ι m b
  have := congrArg (MvPowerSeries.map (Polynomial.evalRingHom (ι a))) key
  rw [MvPowerSeries.map_subst hg, map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ a (by simp),
    map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ (a * b) (by simp; ring)] at this
  simpa only [map_evalRingHom_map_C] using this

theorem map_bin7 (ι : ℤ_[p] →+* Cp) (s : Cp →+* Cp) (hs : ∀ x, s (ι x) = ι x)
    (b : ℤ_[p]) : MvPowerSeries.map s (padicBinomialSeries₂ ι b) = padicBinomialSeries₂ ι b := by
  ext I
  simp [MvPowerSeries.coeff_map, coeff_padicBinomialSeries, hs]

theorem map_subst_padicBinomialSeries_sub_one (ι : ℤ_[p] →+* Cp) (s : Cp →+* Cp) (hs : ∀ x, s (ι x) = ι x)
    (b : ℤ_[p]) (f : MvPowerSeries (Fin 1) Cp) :
    MvPowerSeries.map s (MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ ι b - 1) f) =
      MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ ι b - 1) (MvPowerSeries.map s f) := by
  rw [MvPowerSeries.map_subst (hasSubst_padicBinomialSeries_sub_one ι b)]
  simp only [map_sub, map_one, map_bin7 ι s hs]

theorem map_subst_equiv (ι : ℤ_[p] →+* Cp) (s : Cp ≃+* Cp) (hs : ∀ x, s (ι x) = ι x)
    (b : ℤ_[p]) (f : MvPowerSeries (Fin 1) Cp) :
    MvPowerSeries.map (s : Cp →+* Cp) (MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ ι b - 1) f) =
      MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ ι b - 1) (MvPowerSeries.map (s : Cp →+* Cp) f) :=
  map_subst_padicBinomialSeries_sub_one ι (s : Cp →+* Cp) hs b f

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp
