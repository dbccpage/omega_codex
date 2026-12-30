import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.OperatorStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.PowerFrobenius
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.PowerDivisor

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem smul_cartier_iterate {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier q C) (N : ℕ) (a : F)
    (η : KaehlerDifferential k F) : a • (⇑C)^[N] η = (⇑C)^[N] (a ^ (q ^ N) • η) := by
  induction N generalizing a with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hC.semi, ih, ← pow_mul,
      ← pow_succ']

theorem map_iterate_comm_of_comm {k F : Type u} [Field k] [Field F] [Algebra k F]
    (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (h : ∀ ω, P (C ω) = C (P ω)) (N : ℕ)
    (ω : KaehlerDifferential k F) : P ((⇑C)^[N] ω) = (⇑C)^[N] (P ω) := by
  induction N generalizing ω with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h]

theorem twistedCartier_iterate_eq {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]
    (m : FrobeniusModel q k F) (C P : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (hC : IsCartier q C) (hP : IsAutActionOnForms m.pi P) (h : ∀ ω, P (C ω) = C (P ω)) (a : F) (n : ℕ)
    (ω : KaehlerDifferential k F) :
    (TwistedCartierOperator C P m.s a)^[n] ω = (⇑C)^[m.s * n] ((⇑P)^[n] (m.powFn a n • ω)) := by
  induction n with
  | zero => simp [FrobeniusModel.powFn]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold TwistedCartierOperator
    have hb : a ^ (q ^ (m.s * n)) • (⇑P)^[n] (m.powFn a n • ω) =
        (⇑P)^[n] (((⇑m.pi.σ.symm)^[n] a ^ (m.Q ^ n) * m.powFn a n) • ω) := by
      rw [mul_smul, iterate_smul_of_isAutActionOnForms m.pi P hP n ((⇑m.pi.σ.symm)^[n] a ^ (m.Q ^ n)),
        ← pow_symm_apply_eq_iterate, map_pow, RingEquiv.apply_symm_apply]
      congr 2
      show q ^ (m.s * n) = (q ^ m.s) ^ n
      rw [pow_mul]
    rw [smul_cartier_iterate C hC, map_iterate_comm_of_comm C P h, hb, ← Function.iterate_add_apply,
      ← Function.iterate_succ_apply' (⇑P)]
    have e : m.powFn a (n + 1) = m.powFn a n * (⇑m.pi.σ.symm)^[n] a ^ m.Q ^ n :=
      Finset.prod_range_succ _ _
    rw [e, mul_comm (m.powFn a n), Nat.mul_succ, add_comm]

theorem twistedCartierPowOfComm_holds (q : ℕ) : TwistedCartierPowOfComm.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m hCa hPC C P hC hP P₁ hP₁ i hi P' hP' hPP' a ω
  have h : ∀ ω, P (C ω) = C (P ω) := hPC k F hq hk hF g hg hg2 hgq m hCa C hC m.pi P P₁ hP hP₁
  rw [twistedCartier_iterate_eq m C P hC hP h a i ω]
  unfold TwistedCartierOperator
  rw [hPP']
  rfl

end O
end PadicSections
