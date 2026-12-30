import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.FieldEnlargement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.DegreeOneSections

noncomputable section

open Classical

namespace PadicSections.G.CharacterTwistedTheta

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem character_mul_theta_mem_degreeOneSections (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} (hn : 2 ≤ n)
    {A : T.M} (hA : T.IsFixedOverSubfield L A) {f : T.M → Ω} (hf : f ∈ T.Sec L n A) {t : T.M} (ht : T.IsFixedOverSubfield L t)
    (η : T.M →+ Additive Ωˣ) (a : Ωˣ)
    (hfa : ∀ X, f (X + t) = (a : Ω) * ((Additive.toMul (η X) : Ωˣ) : Ω) * f X)
    (hpt : ∀ F : Finset T.M, ∃ Y, T.IsFixedOverSubfield L Y ∧ ∀ X ∈ F, f (X + Y) ≠ 0) :
    (fun X => ((Additive.toMul (η X) : Ωˣ) : Ω) * T.ϑ X) ∈ T.LevelOneThetaSections L (n • t) := by
  set u : T.M → Ω := fun X => ((Additive.toMul (η X) : Ωˣ) : Ω) with hu
  have hu0 : ∀ X, u X ≠ 0 := fun X => Units.ne_zero _
  have hua : ∀ X Y, u (X + Y) = u X * u Y := by
    intro X Y; simp only [hu, map_add, toMul_add, Units.val_mul]
  have hfx : ∀ {X Y : T.M}, T.IsFixedOverSubfield L X → T.IsFixedOverSubfield L Y → T.IsFixedOverSubfield L (X + Y) :=
    fun hX hY σ hσ => by rw [smul_add, hX σ hσ, hY σ hσ]
  have hfs : ∀ {X : T.M}, T.IsFixedOverSubfield L X → ∀ m : ℕ, T.IsFixedOverSubfield L (m • X) :=
    fun hX m σ hσ => by rw [smul_comm, hX σ hσ]
  have hf0 : T.IsFixedOverSubfield L (0 : T.M) := fun σ _ => smul_zero σ
  intro B hB E hE hEs
  rw [Fin.sum_univ_two] at hEs
  apply ThetaProductLocalRegularity.Rg_of_locally_product
  intro F
  obtain ⟨Y, hY, hYF⟩ := hpt (insert 0 F)
  have hY0 : f Y ≠ 0 := by simpa using hYF 0 (by simp)
  have hYt : T.IsFixedOverSubfield L (Y + t) := hfx hY ht
  have hfYt : f (Y + t) = (a : Ω) * ((Additive.toMul (η Y) : Ωˣ) : Ω) * f Y := hfa Y
  have hc : f Y / f (Y + t) ∈ L :=
    div_mem (ThetaSectionValuesAtFixedPoints.section_value_mem_of_isRationalPoint hS0a hp hU T hT L hL hn hA hf hY)
      (ThetaSectionValuesAtFixedPoints.section_value_mem_of_isRationalPoint hS0a hp hU T hT L hL hn hA hf hYt)
  have cS := hS0c p K k Ω hp hU h T hT L hL
  have aS := hS0a p K k Ω hp hU h T hT L hL
  have num1 := (cS.1 n A (Y + t) f hn hA hYt hf).1
  have num2 := aS.2.2.1 n _ 0 _ hn (hfx hA (hfs hYt n)) hf0 num1
  have num3 := aS.2.2.1 (n + 1) _ B _ (by omega) (hfx (hfx hA (hfs hYt n)) hf0) hB num2
  have den1 := (cS.1 n A Y f hn hA hY hf).1
  have den2 := aS.2.2.1 n _ (E 0) _ hn (hfx hA (hfs hY n)) (hE 0) den1
  have den3 := aS.2.2.1 (n + 1) _ (E 1) _ (by omega) (hfx (hfx hA (hfs hY n)) (hE 0)) (hE 1) den2
  have eA : A + n • Y + E 0 + E 1 = A + n • (Y + t) + 0 + B := by
    rw [smul_add, add_zero, add_assoc (A + n • Y) (E 0) (E 1), hEs]; abel
  rw [eA] at den3
  have hA3 : T.IsFixedOverSubfield L (A + n • (Y + t) + 0 + B) := hfx (hfx (hfx hA (hfs hYt n)) hf0) hB
  have r1 := (hS0b p K k Ω hp hU h T hT L hL (n + 1 + 1) _ _ (by omega) hA3 num3).2.2.2 _ den3
  refine ⟨_, _, _, _, r1, RegularFunctionClosure.regular_const₂ T L (T.ThetaTranslateProduct E) _ hc, ?_⟩
  intro X hX
  have hXY : f (X + Y) ≠ 0 := hYF X (Finset.mem_insert_of_mem hX)
  rw [ThetaProductLocalRegularity.dn2 T E X]
  refine ⟨fun hd => ⟨?_, hd⟩, ?_⟩
  · exact mul_ne_zero (mul_ne_zero hXY (left_ne_zero_of_mul hd)) (right_ne_zero_of_mul hd)
  · simp only [add_zero, Pi.div_apply]
    have e1 : f (X + (Y + t)) = (a : Ω) * ((Additive.toMul (η X) : Ωˣ) : Ω) *
        ((Additive.toMul (η Y) : Ωˣ) : Ω) * f (X + Y) := by
      rw [← add_assoc, hfa (X + Y), map_add, toMul_add, Units.val_mul]; ring
    have hηY : ((Additive.toMul (η Y) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    rw [e1, hfYt]
    have ha0 : (a : Ω) ≠ 0 := Units.ne_zero a
    by_cases hD : T.ϑ (X + E 0) * T.ϑ (X + E 1) = 0
    · have hD' : f (X + Y) * T.ϑ (X + E 0) * T.ϑ (X + E 1) = 0 := by
        rw [mul_assoc, hD, mul_zero]
      rw [hD, hD', div_zero, div_zero, zero_mul]
    · have h0 := left_ne_zero_of_mul hD
      have h1 := right_ne_zero_of_mul hD
      field_simp

end PadicSections.G.CharacterTwistedTheta
