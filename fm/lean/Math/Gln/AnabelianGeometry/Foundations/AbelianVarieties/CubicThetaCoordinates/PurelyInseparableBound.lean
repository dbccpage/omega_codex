import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_mul_eq_of_mem_adjoin_subring {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (R : Subring Ω)
    (hK : ∀ c : K, algebraMap K Ω c ∈ R) {φ : Ω}
    (hφ : φ ∈ IntermediateField.adjoin K (R : Set Ω)) :
    ∃ r ∈ R, ∃ r' ∈ R, r' ≠ 0 ∧ φ * r' = r := by
  let S : IntermediateField K Ω :=
    { carrier := {a | ∃ r ∈ R, ∃ r' ∈ R, r' ≠ 0 ∧ a * r' = r}
      mul_mem' := by
        rintro a b ⟨r1, h1, r1', h1', n1, e1⟩ ⟨r2, h2, r2', h2', n2, e2⟩
        exact ⟨r1 * r2, R.mul_mem h1 h2, r1' * r2', R.mul_mem h1' h2', mul_ne_zero n1 n2,
          by rw [← e1, ← e2]; ring⟩
      add_mem' := by
        rintro a b ⟨r1, h1, r1', h1', n1, e1⟩ ⟨r2, h2, r2', h2', n2, e2⟩
        exact ⟨r1 * r2' + r2 * r1', R.add_mem (R.mul_mem h1 h2') (R.mul_mem h2 h1'), r1' * r2',
          R.mul_mem h1' h2', mul_ne_zero n1 n2, by rw [← e1, ← e2]; ring⟩
      algebraMap_mem' := fun c => ⟨_, hK c, 1, R.one_mem, one_ne_zero, mul_one _⟩
      inv_mem' := by
        rintro a ⟨r, h, r', h', n, e⟩
        by_cases ha : a = 0
        · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by simp [ha]⟩
        · have hr : r ≠ 0 := by rw [← e]; exact mul_ne_zero ha n
          exact ⟨r', h', r, h, hr, by rw [← e]; field_simp⟩ }
  have hle : IntermediateField.adjoin K (R : Set Ω) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    exact ⟨y, hy, 1, R.one_mem, one_ne_zero, mul_one y⟩
  exact hle hφ

theorem exists_pow_prime_pow_mem_of_fixed (hC0 : C0) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (F E : IntermediateField K Ω) (hF : Algebra.trdeg K F < Cardinal.aleph0) (t : Finset Ω)
    (htE : ∀ α ∈ t, α ∈ E) (hE : E ≤ IntermediateField.adjoin K ((F : Set Ω) ∪ (t : Set Ω)))
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ F, σ c = c) → ∀ a ∈ E, σ a = a) :
    ∃ e : ℕ, ∀ φ ∈ E, φ ^ p ^ e ∈ F := by
  obtain ⟨-, hcl2, hcl3, hcl4⟩ := hC0 p K k Ω hp hU
  have hcK : CharP K p := hU.1
  have hcF : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have hcΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hfF : Fact p.Prime := ⟨hp⟩
  have heF : ExpChar F p := ExpChar.prime hp
  obtain ⟨L, hL, hFL, halg⟩ := hcl3 F F hF hF
  have hone : ∀ α ∈ t, ∃ n : ℕ, α ^ p ^ n ∈ F := by
    intro α hα
    have hαL : α ∈ L := (hcl2 L hL).2 α (fun σ hσ => hfix σ (fun c hc => hσ c (hFL ((le_sup_left : F ≤ F ⊔ F) hc))) α (htE α hα))
    have hA : IsAlgebraic (↥(F ⊔ F)) α := halg α hαL
    rw [sup_idem] at hA
    have hint : IsIntegral F α := hA.isIntegral
    obtain ⟨g, hg, n, hexp⟩ := (minpoly.irreducible hint).hasSeparableContraction p
    refine ⟨n, ?_⟩
    have hroot : aeval (α ^ p ^ n) g = 0 := by
      rw [← expand_aeval, hexp, minpoly.aeval]
    have hsep : IsSeparable F (α ^ p ^ n) :=
      hg.of_dvd (minpoly.dvd F _ hroot)
    apply hcl4 F _ _ hsep
    intro σ hσ
    rw [map_pow, hfix σ hσ α (htE α hα)]
  choose! n hn using hone
  refine ⟨t.sup n, ?_⟩
  let S : IntermediateField K Ω :=
    { carrier := {a | a ^ p ^ t.sup n ∈ F}
      mul_mem' := by
        intro a b ha hb
        show (a * b) ^ p ^ t.sup n ∈ F
        rw [mul_pow]; exact mul_mem ha hb
      add_mem' := by
        intro a b ha hb
        show (a + b) ^ p ^ t.sup n ∈ F
        rw [add_pow_char_pow]; exact add_mem ha hb
      algebraMap_mem' := fun c => by
        show (algebraMap K Ω c) ^ p ^ t.sup n ∈ F
        exact pow_mem (F.algebraMap_mem c) _
      inv_mem' := by
        intro a ha
        show a⁻¹ ^ p ^ t.sup n ∈ F
        rw [inv_pow]; exact inv_mem ha }
  have hle : IntermediateField.adjoin K ((F : Set Ω) ∪ (t : Set Ω)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (hy | hy)
    · exact pow_mem hy _
    · show y ^ p ^ t.sup n ∈ F
      have hle' : n y ≤ t.sup n := Finset.le_sup hy
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle'
      rw [hd, pow_add, pow_mul]
      exact pow_mem (hn y hy) _
  intro φ hφ
  exact hle (hE hφ)

end PadicSections.G.Mv
