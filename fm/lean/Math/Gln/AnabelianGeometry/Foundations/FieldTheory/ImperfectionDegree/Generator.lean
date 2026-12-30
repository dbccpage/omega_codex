import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ImperfectionDegree.Part01
noncomputable section
open Classical Polynomial
namespace PadicSections.G.MvA3
namespace PthPowerFieldGenerator
open ImperfectionDegreePart01

variable {E : Type} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]

theorem fd (K : Subfield E) (b : E) (hbK : b ∈ K)
    (hb : ∀ a ∈ K, a ∈ IntermediateField.adjoin (Kp p K) ({b} : Set E)) [FiniteDimensional K E] :
    FiniteDimensional (Pw (E := E) p) E := by
  set Q := Kp p K
  have hbp : b ^ p ∈ Q := ⟨⟨b, hbK⟩, by simp [frobenius_def]⟩
  obtain ⟨-, hfm⟩ := rk_small p Q b hbp
  let P' : IntermediateField Q E := (Pw p).toIntermediateField (fun x => imperfectionDegree_lemma1 p K x.2)
  let K' : IntermediateField Q E := K.toIntermediateField (fun x => kp_le p K x.2)
  have hK' : K' = IntermediateField.adjoin Q ({b} : Set E) := by
    apply le_antisymm
    · intro a ha; exact hb a ha
    · rw [IntermediateField.adjoin_le_iff]; intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hbK
  have h1 : FiniteDimensional Q K' := by rw [hK']; exact hfm
  have h2 : FiniteDimensional K' E := ‹FiniteDimensional K E›
  have h3 : FiniteDimensional Q E := FiniteDimensional.trans Q K' E
  have h4 : FiniteDimensional P' E := FiniteDimensional.right Q P' E
  exact h4

theorem top (b : E) (hb : ∀ a : E, a ^ p ≠ b) [FiniteDimensional (Pw (E := E) p) E]
    (hr : Module.finrank (Pw (E := E) p) E ≤ p) :
    IntermediateField.adjoin (Pw (E := E) p) ({b} : Set E) = ⊤ := by
  set P := Pw (E := E) p
  have hbp : b ^ p ∈ P := ⟨b, by simp [frobenius_def]⟩
  have hirr : Irreducible (X ^ p - C (⟨b ^ p, hbp⟩ : P)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out ?_
    rintro ⟨c, ⟨a, rfl⟩⟩ hc
    have hc' : (a ^ p) ^ p = b ^ p := by
      have := congrArg Subtype.val hc
      simpa [frobenius_def] using this
    have : a ^ p = b := (frobenius E p).injective (by simpa [frobenius_def] using hc')
    exact hb a this
  have hqb : aeval b (X ^ p - C (⟨b ^ p, hbp⟩ : P)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]; exact sub_eq_zero.mpr rfl
  have hint : IsIntegral P b := ⟨_, (monic_X_pow_sub_C _ hp.out.ne_zero), by simpa [aeval_def] using hqb⟩
  have hmin : minpoly P b = X ^ p - C (⟨b ^ p, hbp⟩ : P) :=
    (minpoly.eq_of_irreducible_of_monic hirr hqb (monic_X_pow_sub_C _ hp.out.ne_zero)).symm
  have hA : Module.finrank P (IntermediateField.adjoin P ({b} : Set E)) = p := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  apply IntermediateField.eq_of_le_of_finrank_le le_top
  rw [hA, IntermediateField.finrank_top']
  exact hr

end PthPowerFieldGenerator
end PadicSections.G.MvA3
