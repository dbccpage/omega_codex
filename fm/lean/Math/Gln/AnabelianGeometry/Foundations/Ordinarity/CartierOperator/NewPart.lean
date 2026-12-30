import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem cyclicCoverForms_new_eq {k F E : Type u} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] {l : ℕ} (c : CycCov (k := k) (F := F) l E) :
    c.new = NewFormsIndexPart c (Finset.Ioo 0 l) := by
  unfold CycCov.new NewFormsIndexPart
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.mem_Ioo, and_assoc]

theorem exists_mul_mod_eq_of_mem_Ioo_prime {q l : ℕ} (hq : q.Prime) (hl : l.Prime) (hne : l ≠ q) :
    ∀ j ∈ Finset.Ioo 0 l, ∃ j' ∈ Finset.Ioo 0 l, q * j' % l = j := by
  intro j hj
  rw [Finset.mem_Ioo] at hj
  have : NeZero l := ⟨hl.ne_zero⟩
  have hcop : q.Coprime l := (Nat.coprime_primes hq hl).2 hne.symm
  let j' : ℕ := ((j : ZMod l) * (q : ZMod l)⁻¹).val
  have hmod : q * j' % l = j := by
    have h1 : ((q * j' : ℕ) : ZMod l) = (j : ZMod l) := by
      push_cast
      simp only [j', ZMod.natCast_val, ZMod.cast_id', id]
      rw [mul_comm (j : ZMod l), ← mul_assoc, ZMod.coe_mul_inv_eq_one q hcop, one_mul]
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [h1, Nat.mod_eq_of_lt hj.2]
  refine ⟨j', Finset.mem_Ioo.2 ⟨?_, ZMod.val_lt _⟩, hmod⟩
  rcases Nat.eq_zero_or_pos j' with h0 | h0
  · rw [h0, mul_zero, Nat.zero_mod] at hmod
    omega
  · exact h0

theorem cartierNewFormsOfIndexPart_holds (q : ℕ) : CartierNewFormsOfIndexPart.{u} q := by
  intro hG k F E _ _ _ _ _ _ _ _ _ hq hF hE l hl hne c C hC
  have hcop : l.Coprime q := (Nat.coprime_primes hl hq).2 hne
  have hJ : ∀ j ∈ Finset.Ioo 0 l, 0 < j ∧ j < l := fun j hj => Finset.mem_Ioo.1 hj
  obtain ⟨h1, h2⟩ := hG k F E hq hF hE l hl.pos hcop c (Finset.Ioo 0 l) hJ
    (exists_mul_mod_eq_of_mem_Ioo_prime hq hl hne) C hC
  rw [cyclicCoverForms_new_eq c]
  refine ⟨h1, fun hI => h2 ?_⟩
  intro CF hCF j hj ω hω hCω
  obtain ⟨hj0, hjl⟩ := Finset.mem_Ioo.1 hj
  refine hI CF hCF (j : ℤ) ?_ ((j : ℤ) • c.D) (by rw [sub_self]; exact AddSubgroup.zero_mem _) ω hω hCω
  intro hd
  have := Nat.le_of_dvd hj0 (Int.natCast_dvd_natCast.1 hd)
  omega

theorem formPullbackInjPrimeOfCoprime_holds (q : ℕ) : FormPullbackInjPrimeOfCoprime.{u} q := by
  intro hG k F E _ _ _ _ _ _ _ _ _ hq hF hE l hl hne hdeg
  exact hG k F E hq hF hE l hl.pos ((Nat.coprime_primes hl hq).2 hne) hdeg

end Z
end PadicSections
