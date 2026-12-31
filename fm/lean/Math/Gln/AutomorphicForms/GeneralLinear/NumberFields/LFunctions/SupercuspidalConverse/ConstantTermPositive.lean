import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Steps

open AddMonoidAlgebra Equiv
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.Converse
namespace Alternant
variable {m : ℕ}

abbrev R (m : ℕ) := AddMonoidAlgebra ℝ (Fin m → ℤ)
def pm (σ : Perm (Fin m)) : (Fin m → ℤ) ≃+ (Fin m → ℤ) where
  toFun l := l ∘ σ
  invFun l := l ∘ σ.symm
  left_inv l := by funext i; simp
  right_inv l := by funext i; simp
  map_add' _ _ := rfl
abbrev T (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) : R m ≃ₐ[ℝ] R m := domCongr ℝ ℝ e
abbrev bar : R m ≃ₐ[ℝ] R m := T (AddEquiv.neg _)
def P (m h : ℕ) : R m := ∏ κ ∈ box m h, (1 - single κ 1)
def sg (σ : Perm (Fin m)) : ℝ := (Perm.sign σ : ℤ)
def a (m : ℕ) : R m := ∑ σ : Perm (Fin m), single (rho m ∘ σ) (sg σ)

theorem mem_box {h : ℕ} {κ} : κ ∈ box m h ↔ (∀ i, |κ i| ≤ h) ∧ (∃ i, κ i ≠ 0) ∧ ∑ i, κ i = 0 := by
  simp [box, abs_le, funext_iff]

theorem T_P {h : ℕ} (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) (he : ∀ κ, κ ∈ box m h ↔ e κ ∈ box m h) : T e (P m h) = P m h := by
  rw [P, map_prod]
  exact Finset.prod_equiv e.toEquiv he fun κ _ => by simp

theorem perm_P_eq_self (h : ℕ) (σ : Perm (Fin m)) : T (pm σ) (P m h) = P m h := T_P _ fun κ => by
  rw [mem_box, mem_box, ← σ.forall_congr_right, ← σ.exists_congr_right, ← Equiv.sum_comp σ]; rfl

theorem bar_P (h : ℕ) : bar (P m h) = P m h := T_P _ fun κ => by simp [mem_box]

theorem permSign_mul (σ τ : Perm (Fin m)) : sg (σ * τ) = sg σ * sg τ := by simp [sg]
theorem permSign_mul_self (σ : Perm (Fin m)) : sg σ * sg σ = 1 := by
  rw [sg, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

theorem perm_a_eq_sign_smul (τ : Perm (Fin m)) : T (pm τ) (a m) = sg τ • a m := by
  rw [a, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  rw [domCongr_single, smul_single, Equiv.coe_mulRight, permSign_mul, smul_eq_mul, mul_left_comm, permSign_mul_self, mul_one]; rfl

theorem coeff_perm_comp (σ : Perm (Fin m)) (f : R m) (l) : (T (pm σ) f).coeff (l ∘ σ) = f.coeff l := by
  rw [coeff_domCongr]; exact congrArg _ ((pm σ).symm_apply_apply l)

theorem a_alt (σ : Perm (Fin m)) (l) : (a m).coeff (l ∘ σ) = sg σ * (a m).coeff l := by
  rw [← coeff_perm_comp σ (a m) l, perm_a_eq_sign_smul, coeff_smul_apply, smul_eq_mul, ← mul_assoc, permSign_mul_self, one_mul]

theorem a_anti (l : Fin m → ℤ) (hl : Antitone l) : (a m).coeff (l + rho m) = if l = 0 then 1 else 0 := by
  rw [a, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single 1]
  · simp [Finsupp.single_apply, sg]
  · intro σ _ ne
    rw [coeff_single, Finsupp.single_apply, ite_eq_right fun e => ne ((Perm.monotone_iff σ).1 fun i j ij => ?_)]
    have := congrFun e i
    have := congrFun e j
    have := hl ij
    simp only [rho, Function.comp, Pi.add_apply, Fin.le_def] at *
    omega
  · simp

theorem deg (h : ℕ) : ∀ κ ∈ (P m h ^ 2).coeff.support, ∑ i, κ i = 0 := by
  have mul : ∀ f g : R m, (∀ κ ∈ f.coeff.support, ∑ i, κ i = 0) → (∀ κ ∈ g.coeff.support, ∑ i, κ i = 0) → ∀ κ ∈ (f * g).coeff.support, ∑ i, κ i = 0 := fun f g hf hg κ hκ => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset f g hκ)
    simp [Finset.sum_add_distrib, hf x hx, hg y hy]
  have : ∀ κ ∈ (P m h).coeff.support, ∑ i, κ i = 0 := by
    refine Finset.prod_induction _ (fun f : R m => ∀ κ ∈ f.coeff.support, ∑ i, κ i = 0) mul (fun κ hκ => ?_) fun l hl κ hκ => ?_
    · obtain rfl : κ = 0 := by rw [AddMonoidAlgebra.one_def] at hκ; simpa [Finsupp.single_apply, eq_comm] using hκ
      simp
    · by_cases e : l = κ
      · exact e ▸ (mem_box.1 hl).2.2
      · obtain rfl : κ = 0 := by simpa [AddMonoidAlgebra.one_def, Finsupp.single_apply, eq_comm, e, Ne.symm e] using hκ
        simp
  rw [sq]; exact mul _ _ this this

theorem P_ne (h : ℕ) : P m h ≠ 0 := Finset.prod_ne_zero_iff.2 fun κ hκ e => by
  have : κ ≠ 0 := (Finset.mem_filter.1 hκ).2.1
  simpa [AddMonoidAlgebra.one_def, Finsupp.single_apply, this] using congrArg (fun f : R m => f.coeff 0) e

theorem a_ne : a m ≠ 0 := fun e => by simpa [e] using a_anti (m := m) 0 antitone_const

theorem sq_pos {f : R m} (hf : f ≠ 0) : 0 < (f * bar f).coeff 0 := by
  rw [coeff_mul_apply_left]
  refine Finset.sum_pos (fun κ hκ => ?_) (Finsupp.support_nonempty_iff.2 fun e => hf (by ext; simp [e]))
  simpa using Finsupp.mem_support_iff.1 hκ

theorem pos (h : ℕ) : 0 < (P m h ^ 2).coeff.sum fun κ c => c * (a m).coeff (rho m + κ) := by
  have e : ((P m h ^ 2).coeff.sum fun κ c => c * (a m).coeff (rho m + κ)) = (P m h ^ 2 * (single (rho m) 1 * bar (a m))).coeff 0 := by
    rw [coeff_mul_apply_left]
    refine Finsupp.sum_congr fun κ _ => ?_
    simp [coeff_single_mul_apply, add_comm]
  have c : ∀ σ : Perm (Fin m), (P m h ^ 2 * (single (rho m ∘ σ) (sg σ) * bar (a m))).coeff 0 = (P m h ^ 2 * (single (rho m) 1 * bar (a m))).coeff 0 := fun σ => by
    have b : T (pm σ) (bar (a m)) = sg σ • bar (a m) := by
      rw [← map_smul, ← perm_a_eq_sign_smul]; ext l; simp only [coeff_domCongr]; rfl
    rw [← coeff_perm_comp σ (P m h ^ 2 * (single (rho m) 1 * bar (a m))), map_mul, map_mul, map_pow, perm_P_eq_self, b, domCongr_single, mul_smul_comm, ← smul_mul_assoc, smul_single,
      smul_eq_mul, mul_one]
    rfl
  have p := sq_pos (mul_ne_zero (P_ne (m := m) h) a_ne)
  rw [map_mul, bar_P, mul_mul_mul_comm, ← sq] at p
  nth_rw 1 [a] at p
  rw [Finset.sum_mul, Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_congr rfl fun σ _ => c σ, Finset.sum_const, nsmul_eq_mul] at p
  rw [e]
  exact (mul_pos_iff_of_pos_left (by positivity)).1 p

def mon (α : Fin m → ℂ) (h : ∀ i, α i ≠ 0) : Multiplicative (Fin m → ℤ) →* ℂ where
  toFun κ := ∏ i, α i ^ κ.toAdd i
  map_one' := by simp
  map_mul' x y := by simp [zpow_add₀ (h _), Finset.prod_mul_distrib]

end Alternant
open Alternant

theorem s_alt : St_alt := fun m h => by
  refine ⟨(P m h ^ 2).coeff.mapRange (↑) Complex.ofReal_zero, fun l => (a m).coeff l, ⟨fun σ κ => ?_, fun κ hκ => deg h κ (Finsupp.support_mapRange hκ)⟩,
    fun α hα => ?_, fun σ l => by simp [a_alt, sg], fun l hl => by simp only [a_anti l hl]; split_ifs <;> simp, _, pos (m := m) h, ?_⟩
  · rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← coeff_perm_comp σ _ κ, map_pow, perm_P_eq_self]
  · have e := lift_apply (mon α hα) (P m h ^ 2)
    rw [val, Finsupp.sum_mapRange_index (by simp)]
    refine Eq.trans (Eq.trans rfl e.symm) ?_
    simp [P, PP, mon]
  · rw [Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum]

end GeneralLinearForms.Converse
