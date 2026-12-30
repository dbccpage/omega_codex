import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.TorsionInjection

namespace PadicSections
namespace Z

private def NsmulAddHom {A : Type} [AddCommGroup A] (n : ℕ) : A →+ A where
  toFun x := n • x
  map_zero' := smul_zero n
  map_add' x y := smul_add n x y

private theorem card_torsion_eq_card_ker_nsmul {A : Type} [AddCommGroup A] (n : ℕ) :
    Nat.card {x : A | n • x = 0} = Nat.card (NsmulAddHom (A := A) n).ker :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [AddMonoidHom.mem_ker]; rfl)

private theorem card_torsion_mul_of_divisible {A : Type} [AddCommGroup A] (a b : ℕ)
    (hb : ∀ x : A, ∃ y : A, b • y = x) :
    Nat.card {x : A | (a * b) • x = 0} =
      Nat.card {x : A | a • x = 0} * Nat.card {x : A | b • x = 0} := by
  classical
  rw [card_torsion_eq_card_ker_nsmul, card_torsion_eq_card_ker_nsmul, card_torsion_eq_card_ker_nsmul]
  let K := (NsmulAddHom (A := A) (a * b)).ker
  let Ka := (NsmulAddHom (A := A) a).ker
  let Kb := (NsmulAddHom (A := A) b).ker
  let g : K →+ Ka :=
    { toFun := fun x => ⟨b • (x : A), by
        have hx : (a * b) • (x : A) = 0 := AddMonoidHom.mem_ker.1 x.2
        refine AddMonoidHom.mem_ker.2 ?_
        show a • (b • (x : A)) = 0
        rw [← mul_smul]; exact hx⟩
      map_zero' := Subtype.ext (smul_zero b)
      map_add' := fun x y => Subtype.ext (smul_add b (x : A) (y : A)) }
  have hg : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := hb z
    have hz' : a • (b • y) = 0 := AddMonoidHom.mem_ker.1 hz
    refine ⟨⟨y, AddMonoidHom.mem_ker.2 ?_⟩, rfl⟩
    show (a * b) • y = 0
    rw [mul_smul]; exact hz'
  let e2 : g.ker ≃ Kb :=
    { toFun := fun x => ⟨((x : K) : A), AddMonoidHom.mem_ker.2
        (congrArg Subtype.val (AddMonoidHom.mem_ker.1 x.2))⟩
      invFun := fun y => ⟨⟨(y : A), AddMonoidHom.mem_ker.2 (by
        have hy : b • (y : A) = 0 := AddMonoidHom.mem_ker.1 y.2
        show (a * b) • (y : A) = 0
        rw [mul_smul, hy, smul_zero])⟩,
        AddMonoidHom.mem_ker.2 (Subtype.ext (AddMonoidHom.mem_ker.1 y.2))⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
    Nat.card_congr e2]

private theorem pos_coprime_of_mul_coprime {a b p : ℕ} (hN : 1 ≤ a * b) (hcop : (a * b).Coprime p) :
    1 ≤ a ∧ a.Coprime p ∧ 1 ≤ b ∧ b.Coprime p := by
  refine ⟨Nat.pos_of_ne_zero ?_, Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hcop,
    Nat.pos_of_ne_zero ?_, Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) hcop⟩
  · rintro rfl; simp at hN
  · rintro rfl; simp at hN

private theorem ne_prime_of_coprime {l p : ℕ} (hp : p.Prime) (hcop : l.Coprime p) : l ≠ p := by
  rintro rfl
  have h1 : l = 1 := by simpa [Nat.Coprime] using hcop
  exact hp.one_lt.ne' h1

theorem divisibleCoprimeOfDivisiblePrime_holds : PadicSections.K.DivisibleCoprimeOfDivisiblePrime := by
  intro A _ p hp hdiv N
  induction N using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro _ _ x; exact ⟨x, one_smul ℕ x⟩
  | prime l hl =>
    intro _ hcop x
    exact hdiv l hl (ne_prime_of_coprime hp hcop) x
  | mul a b iha ihb =>
    intro hN hcop x
    obtain ⟨ha, hca, hb, hcb⟩ := pos_coprime_of_mul_coprime hN hcop
    obtain ⟨z, hz⟩ := iha ha hca x
    obtain ⟨y, hy⟩ := ihb hb hcb z
    exact ⟨y, by rw [mul_smul, hy, hz]⟩

theorem torsionCountCoprimeOfPrime_holds : PadicSections.K.TorsionCountCoprimeOfPrime := by
  intro A _ p d hp hl N
  have hdiv : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : A, ∃ y : A, l • y = x :=
    fun l h1 h2 => (hl l h1 h2).1
  induction N using Nat.recOnMul with
  | zero => intro h; omega
  | one =>
    intro _ _
    have hs : {x : A | (1 : ℕ) • x = 0} = {0} := by ext x; simp
    rw [hs]
    exact ⟨Set.finite_singleton 0, by simp⟩
  | prime l hl' =>
    intro _ hcop
    exact (hl l hl' (ne_prime_of_coprime hp hcop)).2
  | mul a b iha ihb =>
    intro hN hcop
    obtain ⟨ha, hca, hb, hcb⟩ := pos_coprime_of_mul_coprime hN hcop
    obtain ⟨fa, ca⟩ := iha ha hca
    obtain ⟨fb, cb⟩ := ihb hb hcb
    refine ⟨PadicSections.K.finite_torsion_mul a b fa fb, ?_⟩
    rw [card_torsion_mul_of_divisible a b (fun x => divisibleCoprimeOfDivisiblePrime_holds A p hp hdiv b hb hcb x), ca, cb, mul_pow]

end Z
end PadicSections
