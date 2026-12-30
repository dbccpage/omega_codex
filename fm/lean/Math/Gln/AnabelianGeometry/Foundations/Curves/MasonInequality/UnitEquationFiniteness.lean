import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MasonInequality.FinitenessLemmas

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem finite_valuations_of_degree_le (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) (V : HPlace k F)
    (M : ℕ) : {a : V.1.ValueGroup |
      ∃ x : F, x ≠ 0 ∧ UltralimitFunctionField.functionDegree₂ k F x ≤ M ∧ V.1.valuation x = a}.Finite := by
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨t, ht⟩ := hu V
  refine ((Set.finite_Icc (-(M : ℤ)) M).image (fun e : ℤ => V.1.valuation t ^ e)).subset ?_
  rintro a ⟨x, hx, hM, rfl⟩
  obtain ⟨E, hE⟩ := hdiv x hx
  have hb := DefinableFunctionsPart1.ordIs_abs_le (inferInstance : IsAlgClosed k) hF hg (V := V) (Y := x)
    (e := E V) ⟨t, ht.1, ht.2, hE V t ht⟩
  have hM' : ((UltralimitFunctionField.functionDegree₂ k F x : ℕ) : ℤ) ≤ M := by exact_mod_cast hM
  exact ⟨E V, ⟨by omega, by omega⟩, (hE V t ht).symm⟩

end

theorem unitEquationFinitenessOfMason_holds : UnitEquationFinitenessOfMason := by
  intro hMas p k F _ _ _ _ _ hp hF S
  classical
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨g, hg⟩, -, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  set M : ℕ := (2 * (g : ℤ) - 2 + S.card).toNat with hMdef
  set s := {z : F | IsSUnitAtPlaces S z ∧ IsSUnitAtPlaces S (1 - z) ∧ ¬ IsPthPower p z} with hs
  have hdeg : ∀ z ∈ s, UltralimitFunctionField.functionDegree₂ k F z ≤ M ∧ UltralimitFunctionField.functionDegree₂ k F (1 - z) ≤ M := by
    rintro z ⟨h1, h2, h3⟩
    have h3' : ¬ IsPthPower p (1 - z) := by
      rintro ⟨w, hw⟩
      apply h3
      refine ⟨1 - w, ?_⟩
      rw [sub_pow_char, one_pow, hw, sub_sub_cancel]
    have h2' : IsSUnitAtPlaces S (1 - (1 - z)) := by rw [sub_sub_cancel]; exact h1
    have a := hMas p k F hp hF g hg S z h1 h2 h3
    have b := hMas p k F hp hF g hg S (1 - z) h2 h2' h3'
    constructor
    · have : ((UltralimitFunctionField.functionDegree₂ k F z : ℕ) : ℤ) ≤ (M : ℤ) := by rw [hMdef]; omega
      exact_mod_cast this
    · have : ((UltralimitFunctionField.functionDegree₂ k F (1 - z) : ℕ) : ℤ) ≤ (M : ℤ) := by rw [hMdef]; omega
      exact_mod_cast this
  let T : (V : S) → Set (V.1.1.ValueGroup) := fun V =>
    {a | ∃ x : F, x ≠ 0 ∧ UltralimitFunctionField.functionDegree₂ k F x ≤ M ∧ V.1.1.valuation x = a}
  have hT : ∀ V : S, (T V).Finite := fun V => finite_valuations_of_degree_le hF hg V.1 M
  let φ : F → ((V : S) → V.1.1.ValueGroup) × ((V : S) → V.1.1.ValueGroup) :=
    fun z => (fun V => V.1.1.valuation z, fun V => V.1.1.valuation (1 - z))
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine ((Set.Finite.pi hT).prod (Set.Finite.pi hT)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨d1, d2⟩ := hdeg z hz
    refine ⟨fun V _ => ⟨z, hz.1.1, d1, rfl⟩, fun V _ => ⟨1 - z, hz.2.1.1, d2, rfl⟩⟩
  · rintro z hz z' hz' he
    have e1 : ∀ V ∈ S, V.1.valuation z' = V.1.valuation z := fun V hV =>
      (congrFun (congrArg Prod.fst he) ⟨V, hV⟩).symm
    have e2 : ∀ V ∈ S, V.1.valuation (1 - z') = V.1.valuation (1 - z) := fun V hV =>
      (congrFun (congrArg Prod.snd he) ⟨V, hV⟩).symm
    obtain ⟨a, ha⟩ := exists_eq_const_mul_of_valuation_eq hF hz.1 hz'.1 e1
    obtain ⟨b, hb⟩ := exists_eq_const_mul_of_valuation_eq hF hz.2.1 hz'.2.1 e2
    have key : algebraMap k F (a - b) * z = algebraMap k F (1 - b) := by
      rw [map_sub, map_sub, map_one]
      have : 1 - z' = algebraMap k F b * (1 - z) := hb
      rw [ha] at this
      linear_combination -1 * this
    by_cases hab : a = b
    · rw [hab] at ha
      rw [hab] at key
      rw [sub_self, map_zero, zero_mul] at key
      have hb1 : b = 1 := by
        have := (algebraMap k F).injective (key.symm.trans (map_zero _).symm)
        exact (sub_eq_zero.1 this).symm
      rw [ha, hb1, map_one, one_mul]
    · exfalso
      apply hz.2.2
      have hne : algebraMap k F (a - b) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 hab)
      have : z = algebraMap k F ((1 - b) / (a - b)) := by
        rw [map_div₀, ← key, mul_div_cancel_left₀ _ hne]
      rw [this]
      exact isPthPower_algebraMap hp _

end GenusZeroPrimeToP
end G
end PadicSections
