import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.AlgebraicNumbersStatements

namespace PadicSections
namespace K

private theorem RC0Grp_step {A : Type} [AddCommGroup A] (T : ℕ → AddSubgroup A)
    (hT : ∀ (n : ℕ) (x : A), x ∈ T n ↔ n • x = 0)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ∀ x : A, ∃ y : A, n • y = x) (a b : ℕ) (hb : 1 ≤ b) :
    Nat.card (T (a * b)) = Nat.card (T a) * Nat.card (T b) := by
  let f : T (a * b) →+ T a :=
    { toFun := fun x => ⟨b • x.1, by rw [hT, smul_smul]; exact (hT _ _).1 x.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp [smul_add]) }
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, hz⟩ := hdiv b hb y.1
    have hzT : z ∈ T (a * b) := by
      rw [hT, ← smul_smul, hz]; exact (hT _ _).1 y.2
    exact ⟨⟨z, hzT⟩, Subtype.ext hz⟩
  have hker : Nat.card f.ker = Nat.card (T b) := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, by
          rw [hT]
          have h0 : f x.1 = 0 := (AddMonoidHom.mem_ker).1 x.2
          exact congrArg Subtype.val h0⟩
        invFun := fun y => ⟨⟨y.1, by rw [hT, ← smul_smul, (hT _ _).1 y.2, smul_zero]⟩,
          (AddMonoidHom.mem_ker).2 (Subtype.ext ((hT _ _).1 y.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, hker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv]

theorem RC0Grp_main : DivisibleGroupTorsionCard := by
  intro A _ T e hT hdiv hp N
  refine Nat.recOnMul (motive := fun n => 1 ≤ n → Finite (T n) ∧ Nat.card (T n) = n ^ e)
    ?_ ?_ ?_ ?_ N
  · intro h; omega
  · intro _
    have hbot : ∀ x : T 1, x = 0 := fun x =>
      Subtype.ext (by have := (hT 1 x.1).1 x.2; simpa using this)
    have : Subsingleton (T 1) := ⟨fun x y => by rw [hbot x, hbot y]⟩
    refine ⟨inferInstance, ?_⟩
    rw [one_pow]
    exact Nat.card_unique
  · intro p hp' _; exact hp p hp'
  · intro a b iha ihb h
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at h
    have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at h
    obtain ⟨hfa, hca⟩ := iha ha
    obtain ⟨hfb, hcb⟩ := ihb hb
    have hc : Nat.card (T (a * b)) = (a * b) ^ e := by
      rw [RC0Grp_step T hT hdiv a b hb, hca, hcb, mul_pow]
    refine ⟨Nat.finite_of_card_ne_zero ?_, hc⟩
    rw [hc]
    exact pow_ne_zero _ (by positivity)

end K
end PadicSections
