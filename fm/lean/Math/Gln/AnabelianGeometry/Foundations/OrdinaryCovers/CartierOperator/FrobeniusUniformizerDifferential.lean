import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O Polynomial

namespace DerivativeKernelFrobenius

variable {F : Type u} [Field F]

noncomputable def phi (q : ℕ) [ExpChar F q] (t : F) : F[X] →+* F := eval₂RingHom (frobenius F q) t

theorem phi_sum (q : ℕ) [ExpChar F q] (t : F) (g : Fin q → F) :
    phi q t (∑ j : Fin q, C (g j) * X ^ (j : ℕ)) = ∑ j : Fin q, g j ^ q * t ^ (j : ℕ) := by
  simp [phi, frobenius_def]

theorem ker_deriv (q : ℕ) [ExpChar F q] [CharP F q] (hq0 : q ≠ 0) (t : F)
    (hU : ∀ g g' : Fin q → F, ∑ j : Fin q, g j ^ q * t ^ (j : ℕ) = ∑ j : Fin q, g' j ^ q * t ^ (j : ℕ) → g = g')
    (p : F[X]) (hp : phi q t p = 0) : phi q t (derivative p) = 0 := by
  set m : F[X] := X ^ q - C t with hmdef
  have hm : m.Monic := monic_X_pow_sub_C t hq0
  have hmdeg : m.natDegree = q := natDegree_X_pow_sub_C
  have hm1 : m ≠ 1 := fun h => by rw [h, natDegree_one] at hmdeg; exact hq0 hmdeg.symm
  have hφm : phi q t m = 0 := by simp [phi, hmdef, frobenius_def]
  have hr : (p %ₘ m).natDegree < q := hmdeg ▸ natDegree_modByMonic_lt p hm hm1
  have hdiv := modByMonic_add_div p m
  have hφr : phi q t (p %ₘ m) = 0 := by
    have h := congrArg (phi q t) hdiv
    rw [map_add, map_mul, hφm, zero_mul, add_zero, hp] at h
    exact h
  have hr0 : p %ₘ m = 0 := by
    have e : phi q t (p %ₘ m) = ∑ j : Fin q, ((p %ₘ m).coeff j) ^ q * t ^ (j : ℕ) := by
      rw [phi, coe_eval₂RingHom, eval₂_eq_sum_range' _ hr,
        ← Fin.sum_univ_eq_sum_range (fun i => frobenius F q ((p %ₘ m).coeff i) * t ^ i)]
      simp [frobenius_def]
    have h := hU (fun j => (p %ₘ m).coeff j) 0 (by rw [← e, hφr]; simp [zero_pow hq0])
    ext i
    by_cases hi : i < q
    · exact congrFun h ⟨i, hi⟩
    · rw [coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hp' : p = m * (p /ₘ m) := by
    calc p = p %ₘ m + m * (p /ₘ m) := hdiv.symm
      _ = m * (p /ₘ m) := by rw [hr0, zero_add]
  have hdm : derivative m = 0 := by
    simp [hmdef, derivative_X_pow, CharP.cast_eq_zero]
  rw [hp', derivative_mul, hdm, zero_mul, zero_add, map_mul, hφm, zero_mul]

end DerivativeKernelFrobenius

theorem dUniformizerNeZeroImplication_holds (q : ℕ) : DUniformizerNeZeroImplication.{u} q := by
  intro hF hDU k F _ _ _ _ _ hq hfun V t ht
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have : Fact q.Prime := ⟨hq⟩
  have hs : ∀ h : F, ∃ p : F[X], DerivativeKernelFrobenius.phi q t p = h := by
    intro h
    obtain ⟨g, hg⟩ := hF k F hq hfun V t ht h
    exact ⟨_, by rw [DerivativeKernelFrobenius.phi_sum, hg]⟩
  choose P hP using hs
  have hU := hDU k F hq hfun V t ht
  have wd : ∀ a b : F[X], DerivativeKernelFrobenius.phi q t a = DerivativeKernelFrobenius.phi q t b →
      DerivativeKernelFrobenius.phi q t (derivative a) = DerivativeKernelFrobenius.phi q t (derivative b) := by
    intro a b hab
    have h := DerivativeKernelFrobenius.ker_deriv q hq.ne_zero t hU (a - b) (by rw [map_sub, hab, sub_self])
    rw [derivative_sub, map_sub, sub_eq_zero] at h
    exact h
  let δf : F → F := fun h => DerivativeKernelFrobenius.phi q t (derivative (P h))
  have key : ∀ p : F[X], δf (DerivativeKernelFrobenius.phi q t p) = DerivativeKernelFrobenius.phi q t (derivative p) :=
    fun p => wd _ _ (hP _)
  have hadd : ∀ a b : F, δf (a + b) = δf a + δf b := by
    intro a b
    have h := key (P a + P b)
    rw [map_add, hP, hP] at h
    rw [h, derivative_add, map_add]
  have hmul : ∀ a b : F, δf (a * b) = a * δf b + b * δf a := by
    intro a b
    have h := key (P a * P b)
    rw [map_mul, hP, hP] at h
    rw [h, derivative_mul, map_add, map_mul, map_mul, hP, hP]
    ring
  have hsmul : ∀ (c : k) (a : F), δf (c • a) = c • δf a := by
    intro c a
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hq.pos
    have hc : DerivativeKernelFrobenius.phi q t (C (algebraMap k F c')) = algebraMap k F c := by
      simp [DerivativeKernelFrobenius.phi, frobenius_def, ← map_pow, hc']
    have h := key (C (algebraMap k F c') * P a)
    rw [map_mul, hc, hP, ← Algebra.smul_def] at h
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
  intro h0
  have h1 := Derivation.liftKaehlerDifferential_comp_D δ t
  rw [show KaehlerDifferential.D k F t = 0 from h0, map_zero, hδt] at h1
  exact zero_ne_one h1

end Z
end PadicSections
