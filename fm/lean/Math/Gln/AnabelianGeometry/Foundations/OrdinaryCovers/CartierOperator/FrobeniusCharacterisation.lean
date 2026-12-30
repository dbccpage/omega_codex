import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

namespace DlogFrobeniusDerivation

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem differential_pow_charP {q : ℕ} [CharP F q] (g : F) : dd (k := k) (g ^ q) = 0 := by
  rw [dd, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]

theorem dd_frobenius_decomposition {q : ℕ} [CharP F q] (t : F) (g : Fin q → F) :
    dd (k := k) (∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) =
      (∑ j : Fin q, ((j : ℕ) : F) * g j ^ q * t ^ ((j : ℕ) - 1)) • dd (k := k) t := by
  rw [Finset.sum_smul, dd, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : KaehlerDifferential.D k F (g j ^ q) = 0 := differential_pow_charP (k := k) (g j)
  rw [Derivation.leibniz, h0, smul_zero, add_zero, Derivation.leibniz_pow,
    ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul]
  congr 1
  ring

theorem dlog_one : dlog (k := k) (1 : F) = 0 := by
  simp [dlog]

theorem dlog_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    dlog (k := k) (a * b) = dlog (k := k) a + dlog (k := k) b := by
  simp only [dlog, dd, Derivation.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2
  all_goals field_simp

theorem dlog_pow {a : F} (ha : a ≠ 0) (n : ℕ) : dlog (k := k) (a ^ n) = n • dlog (k := k) a := by
  induction n with
  | zero => rw [pow_zero, dlog_one, zero_smul]
  | succ n ih => rw [pow_succ, dlog_mul (pow_ne_zero _ ha) ha, ih, succ_nsmul]

theorem dlog_inv {a : F} (ha : a ≠ 0) : dlog (k := k) a⁻¹ = -dlog (k := k) a := by
  have h := dlog_mul (k := k) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, dlog_one] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h.symm

theorem dlog_zpow {a : F} (ha : a ≠ 0) (n : ℤ) : dlog (k := k) (a ^ n) = n • dlog (k := k) a := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, dlog_pow ha, natCast_zsmul]
  · rw [zpow_negSucc, dlog_inv (pow_ne_zero _ ha), dlog_pow ha, negSucc_zsmul]

end DlogFrobeniusDerivation

theorem dlogProdZPowUnconditional_holds (q : ℕ) : DlogProdZPowUnconditional.{u} q := by
  intro k F _ _ _ _ _ _ _ s f n hf
  have key : ∀ S : Finset (Fin s), dlog (k := k) (∏ i ∈ S, f i ^ n i) = ∑ i ∈ S, n i • dlog (k := k) (f i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, DlogFrobeniusDerivation.dlog_one]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        DlogFrobeniusDerivation.dlog_mul (zpow_ne_zero _ (hf i)) (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hf j)),
        DlogFrobeniusDerivation.dlog_zpow (hf i), ih]
  exact key Finset.univ

theorem cartierFixesDlogUnconditional_holds (q : ℕ) : CartierFixesDlogUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq _ C hC f hf
  obtain ⟨n, hn⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have e : (f⁻¹) ^ q * f ^ (q - 1) = f⁻¹ := by
    rw [hn, Nat.add_sub_cancel, pow_succ, inv_pow]
    field_simp
  have key : dlog (k := k) f = (f⁻¹) ^ q • (f ^ (q - 1) • dd (k := k) f) := by
    rw [smul_smul, e, dlog]
  conv_lhs => rw [key, hC.semi, hC.log]
  rfl

theorem formsSpannedByDUniformizerImplication_holds (q : ℕ) : FormsSpannedByDUniformizerImplication.{u} q := by
  intro hF k F _ _ _ _ _ hq hfun V t ht ω
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have htop : (⊤ : Submodule F (KaehlerDifferential k F)) ≤ Submodule.span F {dd (k := k) t} := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := hF k F hq hfun V t ht f
    change dd (k := k) f ∈ _
    rw [hg, DlogFrobeniusDerivation.dd_frobenius_decomposition]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.1 (htop Submodule.mem_top : ω ∈ _)
  exact ⟨h, hh.symm⟩

theorem cartierTopCoeffFormulaUnconditional_holds (q : ℕ) : CartierTopCoeffFormulaUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq _ C hC t g j hj
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have : Fact q.Prime := ⟨hq⟩
  have term : ∀ i : Fin q, C ((g i ^ q * t ^ (i : ℕ)) • dd (k := k) t) =
      g i • C (t ^ (i : ℕ) • dd (k := k) t) := by
    intro i; rw [mul_smul, hC.semi]
  rw [Finset.sum_smul, map_sum, Finset.sum_congr rfl (fun i _ => term i)]
  rw [Finset.sum_eq_single j]
  · rw [hj, hC.log]
  · intro i _ hij
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    have hi : (i : ℕ) + 1 < q := by have := i.isLt; omega
    have hne : ((((i : ℕ) + 1 : ℕ)) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F q]
      intro hd
      have := Nat.le_of_dvd (Nat.succ_pos _) hd
      omega
    set c : F := ((((i : ℕ) + 1 : ℕ)) : F)⁻¹ with hcdef
    have hcq : c ^ q = c := by
      rw [hcdef, inv_pow, ← frobenius_def, map_natCast]
    have hc1 : c * ((((i : ℕ) + 1 : ℕ)) : F) = 1 := inv_mul_cancel₀ hne
    have e : t ^ (i : ℕ) • dd (k := k) t = c ^ q • dd (k := k) (t ^ ((i : ℕ) + 1)) := by
      rw [hcq]
      simp only [dd]
      rw [Derivation.leibniz_pow, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul F,
        smul_smul, hc1, one_smul]
    rw [e, hC.semi, hC.exact, smul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

end Z
end PadicSections
