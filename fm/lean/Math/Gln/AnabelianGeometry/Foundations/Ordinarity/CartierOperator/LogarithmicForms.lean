import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.CartierOperator.JacobsonFormula
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusUniformizerDifferential

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O Polynomial

theorem CartierLogarithmicForms.iter_neg {F : Type u} (f : F → F) [Neg F] (hf : ∀ y, f (-y) = -f y) :
    ∀ (n : ℕ) (y : F), f^[n] (-y) = -(f^[n] y) := by
  intro n
  induction n with
  | zero => intro y; rfl
  | succ n ih => intro y; rw [Function.iterate_succ_apply', ih, hf, Function.iterate_succ_apply']

theorem dlogOfCartierFixedImplication_holds (q : ℕ) : DlogOfCartierFixedImplication.{u} q := by
  intro hP hF hDU hS hDt hCC k F _ _ _ _ _ hq hfun Cr hC ω hω
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨V, t, ht⟩ := hP k F hq hfun
  have hs : ∀ h : F, ∃ p : F[X], DerivativeKernelFrobenius.phi q t p = h := by
    intro h
    obtain ⟨g, hg⟩ := hF k F hq hfun V t ht h
    exact ⟨_, by rw [DerivativeKernelFrobenius.phi_sum, hg]⟩
  choose P hP' using hs
  have hU := hDU k F hq hfun V t ht
  have wd : ∀ a b : F[X], DerivativeKernelFrobenius.phi q t a = DerivativeKernelFrobenius.phi q t b →
      DerivativeKernelFrobenius.phi q t (derivative a) = DerivativeKernelFrobenius.phi q t (derivative b) := by
    intro a b hab
    have h := DerivativeKernelFrobenius.ker_deriv q hq.ne_zero t hU (a - b) (by rw [map_sub, hab, sub_self])
    rw [derivative_sub, map_sub, sub_eq_zero] at h
    exact h
  let δf : F → F := fun h => DerivativeKernelFrobenius.phi q t (derivative (P h))
  have key : ∀ p : F[X], δf (DerivativeKernelFrobenius.phi q t p) = DerivativeKernelFrobenius.phi q t (derivative p) :=
    fun p => wd _ _ (hP' _)
  have hadd : ∀ a b : F, δf (a + b) = δf a + δf b := by
    intro a b
    have h := key (P a + P b)
    rw [map_add, hP', hP'] at h
    rw [h, derivative_add, map_add]
  have hmul : ∀ a b : F, δf (a * b) = a * δf b + b * δf a := by
    intro a b
    have h := key (P a * P b)
    rw [map_mul, hP', hP'] at h
    rw [h, derivative_mul, map_add, map_mul, map_mul, hP', hP']
    ring
  have hsmul : ∀ (c : k) (a : F), δf (c • a) = c • δf a := by
    intro c a
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hq.pos
    have hc : DerivativeKernelFrobenius.phi q t (C (algebraMap k F c')) = algebraMap k F c := by
      simp [DerivativeKernelFrobenius.phi, frobenius_def, ← map_pow, hc']
    have h := key (C (algebraMap k F c') * P a)
    rw [map_mul, hc, hP', ← Algebra.smul_def] at h
    rw [h, derivative_C_mul, map_mul, hc, ← Algebra.smul_def]
  let L : F →ₗ[k] F := { toFun := δf, map_add' := hadd, map_smul' := hsmul }
  let δ : Derivation k F F := Derivation.mk' L (fun a b => by
    change δf (a * b) = a • δf b + b • δf a
    rw [smul_eq_mul, smul_eq_mul]; exact hmul a b)
  have hδt : δ t = 1 := by
    change δf t = 1
    have h := key X
    rw [DerivativeKernelFrobenius.phi, coe_eval₂RingHom, eval₂_X, derivative_X, eval₂_one] at h
    exact h
  have keyδ : ∀ p : F[X], δ (DerivativeKernelFrobenius.phi q t p) = DerivativeKernelFrobenius.phi q t (derivative p) := key
  have hiter : ∀ (n : ℕ) (p : F[X]), (⇑δ)^[n] (DerivativeKernelFrobenius.phi q t p) = DerivativeKernelFrobenius.phi q t (derivative^[n] p) := by
    intro n
    induction n with
    | zero => intro p; rfl
    | succ n ih => intro p; rw [Function.iterate_succ_apply', ih, keyδ, ← Function.iterate_succ_apply' derivative]
  have hdd : ∀ f : F, dd (k := k) f = δ f • dd (k := k) t := by
    intro f
    obtain ⟨h, hh⟩ := hS k F hq hfun V t ht (dd (k := k) f)
    have e := congrArg (Derivation.liftKaehlerDifferential δ) hh
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D,
      hδt, smul_eq_mul, mul_one] at e
    rw [hh, e]
  have hlt : q - 1 < q := by have := hq.pos; omega
  obtain ⟨a, rfl⟩ := hS k F hq hfun V t ht ω
  obtain ⟨g, hg⟩ := hF k F hq hfun V t ht a
  have hCa := hCC k F hq hfun Cr hC t g ⟨q - 1, hlt⟩ rfl
  rw [← hg, hω] at hCa
  have hgj : g ⟨q - 1, hlt⟩ = a := smul_left_injective F (hDt k F hq hfun V t ht) hCa.symm
  have hw : (((q - 1).factorial : ℕ) : F) = -1 := by
    have := congrArg (ZMod.castHom (dvd_refl q) F) (ZMod.wilsons_lemma (p := q))
    rw [map_natCast, map_neg, map_one] at this
    exact this
  have hDa : (⇑δ)^[q - 1] a = -a ^ q := by
    have ha : a = DerivativeKernelFrobenius.phi q t (∑ i : Fin q, C (g i) * X ^ (i : ℕ)) := by rw [DerivativeKernelFrobenius.phi_sum, hg]
    conv_lhs => rw [ha]
    rw [hiter, iterate_derivative_sum, map_sum, Finset.sum_eq_single ⟨q - 1, hlt⟩]
    · rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul]
      simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      simp [DerivativeKernelFrobenius.phi, frobenius_def, hw, hgj]
    · intro i _ hij
      have hi : (i : ℕ) < q - 1 := by
        have := i.isLt
        have : (i : ℕ) ≠ q - 1 := fun h => hij (Fin.ext h)
        omega
      rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul,
        Nat.descFactorial_eq_zero_iff_lt.2 hi]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT : (fun g : F => δ g + (-a) * g)^[q] 1 = 0 := by
    rw [JacobsonFormula.iter_q δ (-a) q hq, CartierLogarithmicForms.iter_neg (⇑δ) (fun y => map_neg δ y), hDa, neg_pow,
      neg_one_pow_char F q]
    ring
  classical
  have hex : ∃ n, (fun g : F => δ g + (-a) * g)^[n] 1 = 0 := ⟨q, hT⟩
  have hn := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h; rw [h] at hn; exact one_ne_zero hn
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hfm : (fun g : F => δ g + (-a) * g)^[m] 1 ≠ 0 := Nat.find_min hex (by omega)
  refine ⟨(fun g : F => δ g + (-a) * g)^[m] 1, hfm, ?_⟩
  rw [hm, Function.iterate_succ_apply'] at hn
  set f := (fun g : F => δ g + (-a) * g)^[m] 1 with hfdef
  have hδf : δ f = a * f := by linear_combination hn
  rw [dlog, hdd f, smul_smul, hδf]
  congr 1
  field_simp

end Z
end PadicSections
