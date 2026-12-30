import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes

noncomputable section

namespace PadicSections
namespace G
namespace GaussSumProductNonzero

variable {F : Type} [Field F] [Fintype F] {ψ : F → AlgebraicClosure ℚ}

lemma psi_mul_neg (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (x : F) :
    ψ x * ψ (-x) = 1 := by
  rw [← hadd, add_neg_cancel, h0]

lemma psi_ne_zero (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (x : F) : ψ x ≠ 0 := by
  intro h; have := psi_mul_neg h0 hadd x; rw [h, zero_mul] at this; exact zero_ne_one this

lemma sum_psi (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1) :
    ∑ b : F, ψ b = 0 := by
  obtain ⟨c, hc⟩ := hne
  have h : ∑ b : F, ψ b = ψ c * ∑ b : F, ψ b := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun b => by simp [hadd])).symm
  have h2 : (1 - ψ c) * ∑ b : F, ψ b = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3).symm hc
  · exact h3

lemma sum_psi_mul (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1)
    (a : F) (ha : a ≠ 0) : ∑ b : F, ψ (a * b) = 0 := by
  rw [← sum_psi h0 hadd hne]
  exact Fintype.sum_bijective _ (mulLeft_bijective₀ a ha) _ _ (fun _ => rfl)

lemma two_ne {p : ℕ} [CharP F p] (hp : p.Prime) (hp2 : p ≠ 2) : (2 : F) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff F p] at this
  rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
  · exact hp.one_lt.ne' h1
  · exact hp2 h1

lemma quad_prod (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1)
    (h2 : (2 : F) ≠ 0) :
    (∑ u : F, ψ (u ^ 2)) * (∑ v : F, ψ (-(v ^ 2))) = Fintype.card F := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have e : ∀ x : F × F, ψ (x.1 ^ 2) * ψ (-(x.2 ^ 2)) = ψ ((x.1 - x.2) * (x.1 + x.2)) := by
    intro x; rw [← hadd]; congr 1; ring
  simp_rw [e]
  let E : F × F ≃ F × F :=
    { toFun := fun x => (x.1 - x.2, x.1 + x.2)
      invFun := fun y => ((y.1 + y.2) / 2, (y.2 - y.1) / 2)
      left_inv := fun x => by ext <;> field_simp <;> ring
      right_inv := fun y => by ext <;> field_simp <;> ring }
  have : ∑ x ∈ (Finset.univ : Finset F) ×ˢ Finset.univ, ψ ((x.1 - x.2) * (x.1 + x.2)) =
      ∑ y : F × F, ψ (y.1 * y.2) := by
    rw [Finset.univ_product_univ]
    exact Fintype.sum_equiv E _ _ (fun x => rfl)
  rw [this, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : F)]
  · simp [h0]
  · intro a _ ha; exact sum_psi_mul h0 hadd hne a ha
  · intro h; exact absurd (Finset.mem_univ _) h

lemma quad_ne {p : ℕ} [CharP F p] (hp : p.Prime) (hp2 : p ≠ 2) (h0 : ψ 0 = 1)
    (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1) (t : F) :
    ∑ s : F, ψ (s ^ 2 + t * s) ≠ 0 := by
  have h2 := two_ne (F := F) hp hp2
  have e : ∑ s : F, ψ (s ^ 2 + t * s) = ψ (-(t ^ 2 / 4)) * ∑ u : F, ψ (u ^ 2) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (t / 2)) _ _ (fun s => ?_)
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    rw [← hadd]; congr 1; simp only [Equiv.coe_addRight]; field_simp; ring
  rw [e]
  refine mul_ne_zero (psi_ne_zero h0 hadd _) ?_
  intro h
  have := quad_prod h0 hadd hne h2
  rw [h, zero_mul] at this
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) this.symm

lemma gauss_ne {p : ℕ} [CharP F p] (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Fintype.card F = p ^ 2)
    {χ : F → AlgebraicClosure ℚ} (hψ : IsTraceAddChar p ψ) (hχ : IsFaithfulMulChar χ) :
    ∑ n : F, ψ (-2 * n) * χ n ≠ 0 := by
  classical
  obtain ⟨h0, hadd, hne, -⟩ := hψ
  obtain ⟨c0, c1, cmul, cfaith⟩ := hχ
  have h2 := two_ne (F := F) hp hp2
  let X : MulChar F (AlgebraicClosure ℚ) :=
    { toFun := χ
      map_one' := c1
      map_mul' := cmul
      map_nonunit' := fun a ha => by
        have : a = 0 := by
          by_contra h; exact ha (IsUnit.mk0 a h)
        rw [this, c0] }
  let Y : AddChar F (AlgebraicClosure ℚ) :=
    { toFun := fun n => ψ (-2 * n)
      map_zero_eq_one' := by simp [h0]
      map_add_eq_mul' := fun a b => by rw [← hadd]; congr 1; ring }
  have hX : X ≠ 1 := by
    have hc : 2 < Fintype.card F := by
      rw [hcard]; have := hp.two_le; nlinarith
    obtain ⟨a, ha0, ha1⟩ : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
      by_contra hno
      push Not at hno
      have : (Finset.univ : Finset F) ⊆ {0, 1} := fun a _ => by
        by_cases h : a = 0
        · simp [h]
        · simp [hno a h]
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have h3 := Finset.card_le_two (a := (0 : F)) (b := 1)
      omega
    intro hX1
    have : χ a = 1 := by
      have := congrArg (fun Z : MulChar F (AlgebraicClosure ℚ) => Z a) hX1
      rw [MulChar.one_apply (IsUnit.mk0 a ha0)] at this
      exact this
    exact ha1 (cfaith a ha0 this)
  have hY : Y ≠ 1 := by
    obtain ⟨a, ha⟩ := hne
    intro hY1
    have := congrArg (fun Z : AddChar F (AlgebraicClosure ℚ) => Z (-(a / 2))) hY1
    simp only [AddChar.one_apply] at this
    apply ha
    have e : -2 * -(a / 2) = a := by field_simp
    change ψ (-2 * -(a / 2)) = 1 at this
    rwa [e] at this
  have hcardne : ((Fintype.card F : ℕ) : AlgebraicClosure ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have := gaussSum_ne_zero_of_nontrivial hcardne hX (AddChar.IsPrimitive.of_ne_one hY)
  unfold gaussSum at this
  intro h
  exact this (by rw [← h]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _)

end GaussSumProductNonzero

theorem quadraticGaussSumProduct_ne_zero {p : ℕ} {F : Type} [Field F] [Fintype F] [CharP F p] (hp : p.Prime)
    (hp2 : p ≠ 2) (hcard : Fintype.card F = p ^ 2) {ψ χ : F → AlgebraicClosure ℚ}
    (hψ : IsTraceAddChar p ψ) (hχ : IsFaithfulMulChar χ) (t : F) : QuadraticGaussSumProduct ψ χ t ≠ 0 :=
  mul_ne_zero (GaussSumProductNonzero.quad_ne hp hp2 hψ.1 hψ.2.1 hψ.2.2.1 t) (GaussSumProductNonzero.gauss_ne hp hp2 hcard hψ hχ)

end G
end PadicSections
