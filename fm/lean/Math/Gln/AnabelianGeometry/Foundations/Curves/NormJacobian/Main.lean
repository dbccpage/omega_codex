import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.Linearisation
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.JacobiFormula
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.NormVanishingOrder
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.DifferentialNonzero
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.TracePoleBound
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.TaylorMultiplicity
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.KernelLocalRegularity

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem trace_coe_congr_intermediateField {k F : Type} [Field k] [Field F] [Algebra k F]
    (K1 K2 : IntermediateField k F) (h : K1 = K2) (x : F) :
    ((Algebra.trace K1 F x : K1) : F) = ((Algebra.trace K2 F x : K2) : F) := by
  subst h; rfl

theorem adjoin_sub_algebraMap_eq_adjoin {k F : Type} [Field k] [Field F] [Algebra k F] (t : F) (a : k) :
    IntermediateField.adjoin k ({t - algebraMap k F a} : Set F) =
      IntermediateField.adjoin k ({t} : Set F) := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.2 (sub_algebraMap_mem_adjoin t a)
  · apply IntermediateField.adjoin_simple_le_iff.2
    have h := add_mem (IntermediateField.mem_adjoin_simple_self k (t - algebraMap k F a))
      (IntermediateField.algebraMap_mem (IntermediateField.adjoin k ({t - algebraMap k F a} : Set F)) a)
    rwa [sub_add_cancel] at h

theorem norm_equations_jacobian_nondegenerate : HasseJacobianNonvanishing := by
  intro k Fb _ _ _ _ hF tb htb hfin hsep n g s hn W ta Gb fb hta hW hG hfbL hli hdiv hdim Th hTh
  classical
  set K' := IntermediateField.adjoin k ({tb} : Set Fb)
  set p0 := Th.map (MvPolynomial.eval (0 : Fin s → k))
  have hf0 : fb 0 ≠ 0 := hli.ne_zero 0
  have hp0 : aeval tb p0 = ((Algebra.norm K' (fb 0) : K') : Fb) := by
    have e := hTh 0
    have hf : AffineFunctionFamily fb (0 : Fin s → k) = fb 0 := by simp [AffineFunctionFamily]
    rw [hf] at e
    rw [aeval_def]; exact e
  have hmul : ∀ i, ∃ q : k[X], p0 = (X - C (ta i)) ^ n * q ∧ q.eval (ta i) ≠ 0 ∧
      (∀ j < n, (hasseDeriv j p0).eval (ta i) = 0) ∧ (hasseDeriv n p0).eval (ta i) = q.eval (ta i) := by
    intro i
    obtain ⟨h0, hm⟩ := rootMultiplicity_norm_eq hF htb W ta Gb (fb 0) hta hW hG hdiv hf0 p0 hp0 i
    rw [← hm]
    exact hasseDeriv_eval_rootMultiplicity p0 h0 (ta i)
  refine ⟨fun i j hj => ?_, fun v hv => ?_⟩
  · rw [eval_hasseDerivativeEquation_eq_hasseDeriv_eval]
    obtain ⟨q, -, -, h, -⟩ := hmul i
    exact h j hj
  set u : Fin s → k := v ∘ Sum.inl
  set p1 := LineSubstFirstOrderCoeff Th u
  have hlin : ∀ i, ∀ j < n, (hasseDeriv j p1).eval (ta i) +
      v (Sum.inr i) * (((j + 1 : ℕ) : k) * (hasseDeriv (j + 1) p0).eval (ta i)) = 0 := by
    intro i j hj
    rw [← hasseDerivativeEquation_directional_derivative]
    exact hv i j hj
  set h := ∑ r : Fin s, algebraMap k Fb (u r) * fb r.succ
  have hjac := norm_family_jacobi_formula tb fb hf0 Th hTh u
  have hB := PadicSections.V.CBaseT_base k Fb hF
  have hdtb := kaehlerDifferential_D_ne_zero_of_isSeparable hB.2.2.2.2.2.2 tb
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  have hp1 : ∀ i, ∃ q1 : k[X], p1 = (X - C (ta i)) ^ (n - 1) * q1 := by
    intro i
    apply exists_eq_X_sub_C_pow_mul_of_hasseDeriv p1 (ta i) (n - 1)
    intro j hj
    have e := hlin i j (by omega)
    obtain ⟨q, -, -, h0, -⟩ := hmul i
    rw [h0 (j + 1) (by omega), mul_zero, mul_zero, add_zero] at e
    exact e
  have hh : h ∈ LSp Gb := by
    apply Submodule.sum_mem
    intro r _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hfbL r.succ)
  set x := h / fb 0
  have hpole : ∀ i, (W i).1.valuation x ≤
      (W i).1.valuation (tb - algebraMap k Fb (ta i)) ^ (-1 : ℤ) := by
    intro i
    obtain ⟨q0, hq0, hq0a, -, -⟩ := hmul i
    obtain ⟨q1, hq1⟩ := hp1 i
    have hdX : KaehlerDifferential.D k Fb (tb - algebraMap k Fb (ta i)) ≠ 0 := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact hdtb
    have hQ : (taylor (ta i) q0).eval 0 ≠ 0 := by rw [eval_zero_taylor]; exact hq0a
    refine pole_bound_of_trace_residue hF (tb - algebraMap k Fb (ta i)) hdX (W i) (hW i) x ?_
      (taylor (ta i) q1) (taylor (ta i) q0) hQ ?_
    · intro V hVW hV
      obtain ⟨t, ht⟩ := hB.2.1 V
      apply valuation_div_le_one_of_mem_lSp W Gb (fb 0) h hdiv hh V t ht
      rw [sum_single_one_apply_eq_ite W ta hta hW i V hV, if_neg (Ne.symm hVW)]
    · rw [aeval_sub_taylor, aeval_sub_taylor]
      have etr : TraceToAdjoin (k := k) (tb - algebraMap k Fb (ta i)) x =
          ((Algebra.trace K' Fb x : K') : Fb) :=
        trace_coe_congr_intermediateField _ _ (adjoin_sub_algebraMap_eq_adjoin tb (ta i)) x
      rw [etr]
      have e1 := hjac
      rw [← hp0, hq0] at e1
      change aeval tb p1 = _ at e1
      rw [hq1] at e1
      simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at e1
      have hY : tb - algebraMap k Fb (ta i) ≠ 0 := by
        intro h0; exact (ne_of_gt (valuation_sub_algebraMap_pos (W i) htb (a := ta i))) (by rw [h0, map_zero])
      have hn1 : n = n - 1 + 1 := by omega
      rw [hn1, pow_succ] at e1
      have e2 := mul_left_cancel₀ (pow_ne_zero (n - 1) hY)
        (e1.trans (by ring : _ = (tb - algebraMap k Fb (ta i)) ^ (n - 1) *
          (aeval tb q0 * ((tb - algebraMap k Fb (ta i)) *
            ((Algebra.trace K' Fb (h / fb 0) : K') : Fb)))))
      exact e2.symm
  have hregoff : ∀ V : HPlace k Fb, (∀ j, W j ≠ V) → ∀ t, IsUnif V t → V.1.valuation x ≤ 1 :=
    fun V hV t ht => valuation_div_le_one_of_mem_lSp W Gb (fb 0) h hdiv hh V t ht (sum_single_one_apply_eq_zero_of_ne W V hV)
  have hxL := mem_lSp_sum_single_of_regular_off W ta hta hW x hpole hregoff
  have hnn : (0 : HDiv k Fb) ≤ ∑ i, Finsupp.single (W i) (1 : ℤ) :=
    Finset.sum_nonneg (fun i _ => Finsupp.single_nonneg.2 zero_le_one)
  have h1L : (1 : Fb) ∈ LSp (∑ i, Finsupp.single (W i) (1 : ℤ)) :=
    mem_of_InL (one_InL hnn)
  have hne : (⟨1, h1L⟩ : LSp (∑ i, Finsupp.single (W i) (1 : ℤ))) ≠ 0 := by
    intro h0; exact one_ne_zero (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hdim ⟨x, hxL⟩
  have hcx : c • (1 : Fb) = x := congrArg Subtype.val hc
  have hhc : h = c • fb 0 := by
    have e : x * fb 0 = h := div_mul_cancel₀ h hf0
    rw [← e, ← hcx, smul_mul_assoc, one_mul]
  have hsum : ∑ i, (Fin.cons (-c) u : Fin (s + 1) → k) i • fb i = 0 := by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have e : ∑ r : Fin s, u r • fb r.succ = h := by
      apply Finset.sum_congr rfl; intro r _; rw [Algebra.smul_def]
    rw [e, hhc, neg_smul, neg_add_cancel]
  have hlc := Fintype.linearIndependent_iff.1 hli _ hsum
  have hu0 : ∀ r, u r = 0 := fun r => by simpa using hlc r.succ
  have hh0 : h = 0 := by simp [h, hu0]
  have hp10 : p1 = 0 := by
    by_contra hne1
    apply htb
    refine ⟨p1, hne1, ?_⟩
    rw [hjac]
    change _ * ((Algebra.trace K' Fb (h / fb 0) : K') : Fb) = 0
    rw [hh0, zero_div, map_zero]
    simp
  have hw0 : ∀ i, v (Sum.inr i) = 0 := by
    intro i
    have e := hlin i (n - 1) (by omega)
    rw [hp10, map_zero, eval_zero, zero_add, Nat.sub_add_cancel (by omega)] at e
    obtain ⟨q, -, hqa, -, hn'⟩ := hmul i
    rw [hn'] at e
    rcases mul_eq_zero.1 e with h0 | h0
    · exact h0
    · exfalso
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact hn h1
      · exact hqa h1
  funext y
  cases y with
  | inl r => exact hu0 r
  | inr i => exact hw0 i

end G
end PadicSections
