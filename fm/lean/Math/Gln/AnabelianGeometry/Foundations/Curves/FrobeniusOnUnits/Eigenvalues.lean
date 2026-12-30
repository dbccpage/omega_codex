import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnUnits.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnUnits.DivisibleDivisor

noncomputable section

namespace PadicSections
namespace G

open B

theorem frobenius_units_eigenvalue_holds : FrobeniusUnitCokernelBounded := by
  intro k F _ _ _ hk hF q s hq hs ho S' hfin hS' l hl hlk
  have : IsAlgClosed k := hk
  obtain ⟨m, hm1, hm⟩ := exists_iterate_push_eq_of_finite s S' hfin hS'
  obtain ⟨E, hE⟩ := exists_pow_mem_of_isDivOf_pow_nsmul hk hF s hq hs ho hl hlk S'
  have hp := ringChar_prime_of_frobenius s hq hs
  obtain ⟨d, hd1, rfl⟩ := hq
  have hq1 : 1 < ringChar k ^ d := Nat.one_lt_pow (by omega) hp.one_lt
  have hK0 : (ringChar k ^ d) ^ m - 1 ≠ 0 := by
    have := Nat.one_lt_pow (by omega : m ≠ 0) hq1
    omega
  obtain ⟨a, r, hr, hKr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hK0 l hl.ne_one
  refine ⟨a + E, fun c f hf => ?_⟩
  set q := ringChar k ^ d with hq_def
  set n := l ^ c with harderNarasimhan_def
  have hfU : f ∈ unitsDivisibleOff S' n := hf
  have hUs : ∀ x ∈ unitsDivisibleOff S' n, autUnitsMap s x ∈ unitsDivisibleOff S' n :=
    fun x hx => autUnitsMap_mem_unitsDivisibleOff s S' hS' n hx
  obtain ⟨P, hP, hPe⟩ := exists_pow_mul_inv_eq_telescope (autUnitsMap s) (unitsDivisibleOff S' n) hUs q hfU m
  obtain ⟨D1, hD1⟩ := exists_isDivOf_mul_inv_iterate_nsmul s S' hS' hm hf (n := n)
  have hh := hE c _ D1 hD1
  set h := f * ((autUnitsMap s)^[m] f)⁻¹ with hh_def
  have hTP : powMulInvAutUnits s q P = f ^ (q ^ m - 1) * h := by
    rw [powMulInvAutUnits_apply, hPe, hh_def, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hK : f ^ ((q ^ m - 1) * l ^ E) ∈ twistImageSupPowers s q S' n := by
    have e : f ^ ((q ^ m - 1) * l ^ E) = (powMulInvAutUnits s q P) ^ (l ^ E) * (h ^ (l ^ E))⁻¹ := by
      rw [hTP, mul_pow, pow_mul]; group
    rw [e]
    exact (twistImageSupPowers s q S' n).mul_mem
      ((twistImageSupPowers s q S' n).pow_mem (twistImageSupPowers_T s q S' n hP) _)
      ((twistImageSupPowers s q S' n).inv_mem hh)
  have h1 : f ^ (l ^ (a + E) * r) ∈ twistImageSupPowers s q S' n := by
    have e : l ^ (a + E) * r = (q ^ m - 1) * l ^ E := by rw [hKr, pow_add]; ring
    rw [e]; exact hK
  have hcop : Nat.Coprime r n :=
    Nat.Coprime.pow_right c ((Nat.Prime.coprime_iff_not_dvd hl).2 hr).symm
  have h2 := twistImageSupPowers_pow s q S' n f
  have h3 := pow_mem_of_coprime_pow_mem (twistImageSupPowers s q S' n) hcop h1 h2
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.1 h3
  obtain ⟨g, hg, rfl⟩ := hy
  obtain ⟨w, rfl⟩ := hz
  refine ⟨g, hg, autUnitsMap s g, autUnitsMap_mem_unitsDivisibleOff s S' hS' n hg, rfl, (w : F), ?_⟩
  have := congrArg (fun u : Fˣ => (u : F)) hyz
  simp only [powMulInvAutUnits_apply, powMonoidHom_apply, Units.val_mul, Units.val_pow_eq_pow_val] at this
  rw [← this]

end G
end PadicSections

end
