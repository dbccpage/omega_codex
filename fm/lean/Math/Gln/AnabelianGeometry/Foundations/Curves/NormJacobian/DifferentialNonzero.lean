import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.SeparatingElement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem kaehlerD_eq_zero_of_mem_adjoin (t : F) (h0 : KaehlerDifferential.D k F t = 0) (c : F)
    (hc : c ∈ IntermediateField.adjoin k ({t} : Set F)) : KaehlerDifferential.D k F c = 0 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k c).1 hc
  have hD : ∀ p : k[X], KaehlerDifferential.D k F (aeval t p) = 0 := by
    intro p
    rw [Derivation.map_aeval, h0, smul_zero]
  by_cases hs : aeval t s = 0
  · rw [hs, div_zero, map_zero]
  have e : aeval t r / aeval t s * aeval t s = aeval t r := div_mul_cancel₀ _ hs
  have h1 := congrArg (KaehlerDifferential.D k F) e
  rw [Derivation.leibniz, hD, hD, smul_zero, zero_add] at h1
  exact (smul_eq_zero.1 h1).resolve_left hs

theorem kaehlerDifferential_D_ne_zero_of_isSeparable (hΩ : Module.finrank F (KaehlerDifferential k F) = 1) (t : F)
    [Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F] :
    KaehlerDifferential.D k F t ≠ 0 := by
  intro h0
  set K := IntermediateField.adjoin k ({t} : Set F)
  have hall : ∀ y : F, KaehlerDifferential.D k F y = 0 := by
    intro y
    obtain ⟨h1, h2⟩ := PadicSections.V.minpoly_sum_eq_zero_and_derivative_ne_zero (K := K) y
    set d := (minpoly K y).natDegree
    have hc : ∀ i, KaehlerDifferential.D k F (((minpoly K y).coeff i : K) : F) = 0 :=
      fun i => kaehlerD_eq_zero_of_mem_adjoin t h0 _ ((minpoly K y).coeff i).2
    have h3 := congrArg (KaehlerDifferential.D k F) h1
    rw [map_sum, map_zero] at h3
    have h4 : ∀ i ∈ Finset.range (d + 1),
        KaehlerDifferential.D k F ((((minpoly K y).coeff i : K) : F) * y ^ i) =
          ((((minpoly K y).coeff i : K) : F) * ((i : F) * y ^ (i - 1))) •
            KaehlerDifferential.D k F y := by
      intro i _
      rw [Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_pow, mul_smul, mul_smul,
        Nat.cast_smul_eq_nsmul]
    rw [Finset.sum_congr rfl h4, ← Finset.sum_smul, Finset.sum_range_succ'] at h3
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel] at h3
    have e : ∑ i ∈ Finset.range d, (((minpoly K y).coeff (i + 1) : K) : F) * (((i + 1 : ℕ) : F) * y ^ i) =
        ∑ i ∈ Finset.range d, (((minpoly K y).coeff (i + 1) : K) : F) * ((i + 1 : ℕ) : F) * y ^ i := by
      apply Finset.sum_congr rfl; intro i _; ring
    push_cast at h3 e h2
    rw [e] at h3
    exact (smul_eq_zero.1 h3).resolve_left h2
  have htop := KaehlerDifferential.span_range_derivation k F
  have hbot : Submodule.span F (Set.range (KaehlerDifferential.D k F)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨y, rfl⟩
    exact hall y
  rw [hbot] at htop
  have hz : ∀ z : KaehlerDifferential k F, z = 0 := fun z => by
    have hm : z ∈ (⊤ : Submodule F (KaehlerDifferential k F)) := trivial
    rw [← htop] at hm
    exact (Submodule.mem_bot F).1 hm
  have : Subsingleton (KaehlerDifferential k F) := ⟨fun a b => by rw [hz a, hz b]⟩
  rw [Module.finrank_zero_of_subsingleton] at hΩ
  exact zero_ne_one hΩ

end G
end PadicSections
