import Gln.ArtinConjecture.GaloisFields.RealGroups.TorusWeightVector.FiniteAveraging
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
noncomputable section
namespace ArtinGaloisProofs.OnePlaceTorusProjection

variable {n : ℕ}

theorem circleUnit_add (x y : ℝ) : cu (x + y) = cu x * cu y := by
  apply Units.ext; simp only [circleUnit_val_eq_exp, Units.val_mul, ← Complex.exp_add]; congr 1; push_cast; ring

theorem cu_neg_eq_inv (x : ℝ) : cu (-x) = (cu x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← circleUnit_add, neg_add_cancel]
  apply Units.ext; simp [circleUnit_val_eq_exp]

theorem isT_eq {t : GL (Fin n) ℂ} (ht : IsUnitaryTorusElement t) : ∃ θ : Fin n → ℝ, t = dg (fun a => cu (θ a)) := by
  refine ⟨fun a => Complex.arg (t.val a a) / (2 * Real.pi), ?_⟩
  apply Units.ext
  ext i j
  rw [diagonalUnit_val₈]
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, circleUnit_val_eq_exp]
    have h1 := Complex.norm_mul_exp_arg_mul_I (t.val i i)
    rw [diag_norm ht.1 ht.2 i] at h1
    rw [← h1]
    simp only [Complex.ofReal_one, one_mul]
    congr 1
    have : Real.pi ≠ 0 := Real.pi_pos.ne'
    push_cast; field_simp

  · rw [diagonal_apply_ne _ h, ht.2 i j h]

theorem continuous_diagonalUnit_circleUnit : Continuous (fun θ : Fin n → ℝ => dg (fun a => cu (θ a))) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun θ : Fin n → ℝ => (dg (fun a => cu (θ a))).val
    simp only [diagonalUnit_val₈, circleUnit_val_eq_exp]
    exact Continuous.matrix_diagonal (continuous_pi fun a => by fun_prop)
  · have e : ∀ θ : Fin n → ℝ, ((dg (fun a => cu (θ a)))⁻¹ : GL (Fin n) ℂ) = dg (fun a => cu (-θ a)) := by
      intro θ; rw [← map_inv]; congr 1; funext a; rw [cu_neg_eq_inv]; rfl
    simp only [e, diagonalUnit_val₈, circleUnit_val_eq_exp]
    exact Continuous.matrix_diagonal (continuous_pi fun a => by fun_prop)

theorem avg (Y : Submodule ℂ (GL (Fin n) ℂ → ℂ)) [FiniteDimensional ℂ Y] (hc : ∀ f ∈ Y, Continuous f)
    (k : Fin n → ℤ) (hY : ∀ t : GL (Fin n) ℂ, IsUnitaryTorusElement t → ∀ f ∈ Y, SymplecticTransfer.rt t f ∈ Y)
    (ℓ : (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ t : GL (Fin n) ℂ, IsUnitaryTorusElement t → ∀ f ∈ Y, ℓ (SymplecticTransfer.rt t f) = (∏ a, (t.val a a) ^ (k a)) * ℓ f)
    (h0 : ∃ f ∈ Y, ℓ f ≠ 0) :
    ∃ y ∈ Y, y ≠ 0 ∧ ∀ t : GL (Fin n) ℂ, IsUnitaryTorusElement t → SymplecticTransfer.rt t y = (∏ a, (t.val a a) ^ (k a)) • y := by
  obtain ⟨f0, hf0, hℓ0⟩ := h0
  have hfd : ∀ m, FiniteDimensional ℂ (TorsionEigenspace Y k m) := fun m => Submodule.finiteDimensional_of_le (torsionEigenspace_le Y k m)
  let r : ℕ → ℕ := fun e => Module.finrank ℂ (TorsionEigenspace Y k e.factorial)
  obtain ⟨e0, he⟩ := Nat.sInf_mem (Set.range_nonempty r)
  have he0 : ∀ e, r e0 ≤ r e := fun e => he ▸ Nat.sInf_le (Set.mem_range_self e)
  have hstab : ∀ e : ℕ, TorsionEigenspace Y k e0.factorial ≤ TorsionEigenspace Y k e.factorial := by
    intro e
    rcases le_total e e0 with h | h
    · exact Vm_factorial_antitone Y k h
    · haveI := hfd e0.factorial
      exact (Submodule.eq_of_le_of_finrank_le (Vm_factorial_antitone Y k h) (he0 e)).ge
  haveI : NeZero e0.factorial := ⟨Nat.factorial_ne_zero _⟩
  set y0 := TorsionAverage₂ k e0.factorial f0 with hyp523
  have hy0 : y0 ∈ TorsionEigenspace Y k e0.factorial := Am_mem Y k _ hY f0 hf0
  have hℓy : ℓ y0 ≠ 0 := by
    rw [hyp523, Am_ell Y k _ ℓ hℓ f0 hf0]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hℓ0
  have hrat : ∀ q : Fin n → ℚ, SymplecticTransfer.rt (dg (fun a => cu (q a))) y0 = chi k (fun a => cu (q a)) • y0 := by
    intro q
    have hd : ∀ a, (q a).den ∣ (∑ b, (q b).den).factorial := fun a =>
      Nat.dvd_factorial (q a).pos (Finset.single_le_sum (f := fun b => (q b).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    choose c hc using hd
    have hz := (hstab (∑ b, (q b).den) hy0).2 (fun a => (q a).num * c a)
    have e : (fun a => cu ((q a : ℚ) : ℝ)) =
        (fun a => cu ((((q a).num * c a : ℤ) : ℝ) / ((∑ b, (q b).den).factorial : ℕ))) := by
      funext a; congr 1
      rw [hc a, Rat.cast_def]; push_cast
      have h1 : ((q a).den : ℝ) ≠ 0 := by exact_mod_cast (q a).pos.ne'
      have h2 : (c a : ℝ) ≠ 0 := by
        intro h; have : c a = 0 := by exact_mod_cast h
        have := hc a; rw [‹c a = 0›, mul_zero] at this; exact Nat.factorial_ne_zero _ this
      field_simp
    rw [e]; exact hz
  have hall : ∀ θ : Fin n → ℝ, SymplecticTransfer.rt (dg (fun a => cu (θ a))) y0 = chi k (fun a => cu (θ a)) • y0 := by
    intro θ
    funext g
    have hdense : DenseRange (Pi.map (fun (_ : Fin n) (x : ℚ) => (x : ℝ))) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    have c1 : Continuous (fun θ : Fin n → ℝ => y0 (g * dg (fun a => cu (θ a)))) :=
      (hc y0 (torsionEigenspace_le _ _ _ hy0)).comp (continuous_const.mul continuous_diagonalUnit_circleUnit)
    have c2 : Continuous (fun θ : Fin n → ℝ => chi k (fun a => cu (θ a)) * y0 g) := by
      refine Continuous.mul ?_ continuous_const
      unfold chi
      refine continuous_finsetProd _ fun a _ => ?_
      exact Continuous.zpow₀ (by simp only [circleUnit_val_eq_exp]; fun_prop) _ (fun x => Or.inl (Units.ne_zero _))
    have := hdense.equalizer c1 c2 (funext fun q => by
      have h := congrFun (hrat q) g
      exact h)
    exact congrFun this θ
  refine ⟨y0, torsionEigenspace_le _ _ _ hy0, fun h => hℓy (by rw [h, map_zero]), fun t ht => ?_⟩
  obtain ⟨θ, rfl⟩ := isT_eq ht
  rw [prod_diagonalUnit_zpow_eq_chi]; exact hall θ

end ArtinGaloisProofs.OnePlaceTorusProjection
