import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KummerTower.Automorphism
import Gln.AnabelianGeometry.Foundations.Curves.KummerTower.PowerBasis
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O Polynomial

theorem kummerTower_finrank_eq_pow_pred {p l a : ℕ} {k F E₁ : Type} [Field k] [IsAlgClosed k] [CharP k p]
    [Field F] [Algebra k F] [Field E₁] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁]
    (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hpl : p < l ^ a)
    (hF : IsFunField k F) (hE₁ : IsFunField k E₁) (g : E₁) (hgen : Algebra.adjoin F {g} = ⊤)
    (f : F) (hf : g ^ (l ^ (a - 1)) = algebraMap F E₁ f) (A B D : HDiv k F) (hW : IsReducedPair A B)
    (hD : IsDivOf k F f (A - B + ((l ^ a : ℕ) : ℤ) • D)) :
    Module.finrank F E₁ = l ^ (a - 1) := by
  obtain ⟨_, ha⟩ := natCast_prime_pow_ne_zero_and_one_le k hp hl hlp hpl
  have hlk : (l : k) ≠ 0 := fun h => hlp
    ((Nat.prime_dvd_prime_iff_eq hp hl).1 ((CharP.cast_eq_zero_iff k p l).1 h)).symm
  have hnk : ((l ^ (a - 1) : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hlk
  have hn1 : 1 ≤ l ^ (a - 1) := pow_pos hl.pos _
  obtain ⟨hA, hB, hAB, hA0⟩ := hW
  obtain ⟨V, hV⟩ := Finsupp.support_nonempty_iff.2 hA0
  rw [Finsupp.mem_support_iff] at hV
  have h1 := hA V
  have h2 := hB V
  have h3 := hAB V
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at h1 h2 h3
  have hAV : A V = 1 := by omega
  have hBV : B V = 0 := by omega
  have hcop : IsCoprime ((A - B + ((l ^ a : ℕ) : ℤ) • D) V) ((l ^ (a - 1) : ℕ) : ℤ) := by
    refine ⟨1, -((l : ℤ) * D V), ?_⟩
    have he : l ^ a = l * l ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hAV, hBV, he]
    push_cast
    ring
  have hg1 : IntermediateField.adjoin F ({g} : Set E₁) = ⊤ := by
    have hle : Algebra.adjoin F {g} ≤ (IntermediateField.adjoin F {g}).toSubalgebra :=
      IntermediateField.algebra_adjoin_le_adjoin F {g}
    rw [eq_top_iff]; intro z _
    have : z ∈ Algebra.adjoin F {g} := by rw [hgen]; exact Algebra.mem_top
    exact hle this
  let C : KummerCover k F (l ^ (a - 1)) f := { E := E₁, y := g, pow := hf, gen := hg1, ff := hE₁ }
  exact (kummerCoverDegree_holds k F hF (l ^ (a - 1)) f _ V hnk hn1 hD hcop C).1

theorem kummerTower_degree_holds : KummerTowerPowerBasis := by
  intro p l a k F E₁ E _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ hl hlp hpl hF hE₁ _ c hgen f hf A B D hW hD
  have hdeg := kummerTower_finrank_eq_pow_pred hp hl hlp hpl hF hE₁ c.f hgen f hf A B D hW hD
  obtain ⟨_, ha⟩ := natCast_prime_pow_ne_zero_and_one_le k hp hl hlp hpl
  letI : Algebra F E := ((algebraMap E₁ E).comp (algebraMap F E₁)).toAlgebra
  haveI : IsScalarTower F E₁ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hdE, hadj, _, _, _⟩ :=
    kummerTower_adjoin_eq_top_and_minpoly_eq ha hl.pos c.y c.f f c.pow hf hgen c.gen hdeg c.deg
  have b1 := powers_span_and_linearIndependent c.f (l ^ (a - 1)) hgen hdeg (pow_pos hl.pos _)
  have b2 := powers_span_and_linearIndependent c.y (l ^ a) hadj hdE (pow_pos hl.pos _)
  exact ⟨hdeg, b1.1, b2.1, b2.2⟩

end G
end PadicSections
