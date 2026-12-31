import Gln.ArtinConjecture.GaloisFields.NumberFields.MarkedLimitPrimes.InertiaSequences
import Gln.ArtinConjecture.GaloisFields.NumberFields.DecompositionGroups.FrobeniusWeilElement
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.MarkedLimitPrimes
open ArtinSoluble Filter Topology NumberField
open scoped Pointwise

theorem frob_pow_mk {v : QPlace} {φ : GQ} (hφ : v.IsFrob φ) (k : ℕ) (x : AlgebraicIntegers₃) :
    Ideal.Quotient.mk v.ideal ((φ⁻¹) ^ k • x) = Ideal.Quotient.mk v.ideal x ^ (v.char ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (hφ _), map_pow, ih, ← pow_mul, pow_succ]

theorem act_frob_inertia {v : QPlace} {φ s : GQ} (hφ : v.IsFrob φ) (hs : s ∈ v.I) (r : ℕ) (x : AlgebraicIntegers₃) :
    (φ ^ r * s)⁻¹ • x - x ^ (v.char ^ r) ∈ v.ideal := by
  refine Ideal.Quotient.eq.1 ?_
  rw [mul_inv_rev, mul_smul, ← inv_pow]
  have h : s⁻¹ ∈ v.I := inv_mem hs
  rw [Ideal.Quotient.eq.2 (h _), frob_pow_mk hφ, map_pow]

theorem frob_rel {v : QPlace} {φ y : GQ} (hφ : v.IsFrob φ) (f : ℕ)
    (hy : ∀ x : AlgebraicIntegers₃, y⁻¹ • x - x ^ (v.char ^ f) ∈ v.ideal) : (φ ^ f)⁻¹ * y ∈ v.I := by
  intro x
  refine Ideal.Quotient.eq.1 ?_
  rw [mul_smul, ← inv_pow, frob_pow_mk hφ]
  have := Ideal.Quotient.eq.2 (hy (y • x))
  rw [inv_smul_smul, map_pow] at this
  exact this.symm

theorem natCast_mem_under (Fd : DworkFamily.St.Fld) [NumberField Fd] (v : QPlace) :
    ((v.char : 𝓞 Fd)) ∈ v.ideal.under (𝓞 Fd) := by
  show algebraMap (𝓞 Fd) AlgebraicIntegers₃ (v.char : 𝓞 Fd) ∈ v.ideal
  rw [map_natCast]; exact v.char_mem

theorem under_ne_bot (Fd : DworkFamily.St.Fld) [NumberField Fd] (v : QPlace) : v.ideal.under (𝓞 Fd) ≠ ⊥ := by
  intro h
  have hm := natCast_mem_under Fd v
  rw [h, Ideal.mem_bot] at hm
  exact v.char_prime.ne_zero (by exact_mod_cast hm)

theorem resCard (Fd : DworkFamily.St.Fld) [NumberField Fd] (v : QPlace) :
    ∃ f, 0 < f ∧ Nat.card (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd)) = v.char ^ f := by
  haveI := v.isMaximal
  haveI hQ : (v.ideal.under (𝓞 Fd)).IsMaximal := Ideal.IsMaximal.under _ _
  letI := Ideal.Quotient.field (v.ideal.under (𝓞 Fd))
  haveI : Finite (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot Fd v)
  letI := Fintype.ofFinite (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd))
  haveI : CharP (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd)) v.char := (CharP.charP_iff_prime_eq_zero v.char_prime).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (v.ideal.under (𝓞 Fd)))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (natCast_mem_under Fd v))
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd)) v.char
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem resCard_le (Fd : DworkFamily.St.Fld) [NumberField Fd] (v : QPlace) (r : ℕ) (hr : 0 < r)
    (h : ∀ x : 𝓞 Fd, algebraMap (𝓞 Fd) AlgebraicIntegers₃ x ^ (v.char ^ r) - algebraMap (𝓞 Fd) AlgebraicIntegers₃ x ∈ v.ideal) :
    Nat.card (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd)) ≤ v.char ^ r := by
  haveI := v.isMaximal
  haveI hQ : (v.ideal.under (𝓞 Fd)).IsMaximal := Ideal.IsMaximal.under _ _
  letI := Ideal.Quotient.field (v.ideal.under (𝓞 Fd))
  haveI : Finite (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot Fd v)
  letI := Fintype.ofFinite (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd))
  have hfr : ∀ a : 𝓞 Fd ⧸ v.ideal.under (𝓞 Fd), a ^ (v.char ^ r) = a := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_pow]
    refine Ideal.Quotient.eq.2 ?_
    show algebraMap (𝓞 Fd) AlgebraicIntegers₃ (x ^ (v.char ^ r) - x) ∈ v.ideal
    rw [map_sub, map_pow]; exact h x
  classical
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd))ˣ)
  have ho : orderOf γ = Fintype.card (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd))ˣ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card]
  have hl : 1 < v.char ^ r := Nat.one_lt_pow hr.ne' v.char_prime.one_lt
  have hpow : γ ^ (v.char ^ r - 1) = 1 := by
    have e : γ ^ (v.char ^ r) = γ := Units.ext (by push_cast; exact hfr _)
    have : γ ^ (v.char ^ r - 1) * γ = 1 * γ := by
      rw [← pow_succ, Nat.sub_add_cancel hl.le, e, one_mul]
    exact mul_right_cancel this
  have hd := orderOf_dvd_of_pow_eq_one hpow
  rw [ho, Fintype.card_units] at hd
  have := Nat.le_of_dvd (by omega) hd
  have hc : 0 < Fintype.card (𝓞 Fd ⧸ v.ideal.under (𝓞 Fd)) := Fintype.card_pos
  rw [Nat.card_eq_fintype_card]
  omega

end ArtinGaloisProofs.MarkedLimitPrimes
