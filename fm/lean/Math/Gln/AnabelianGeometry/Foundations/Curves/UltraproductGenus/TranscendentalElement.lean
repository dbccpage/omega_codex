import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.PlaceDegree

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

theorem mem_range_algebraMap_of_isAlgebraic {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed K] (a : E)
    (ha : IsAlgebraic K a) : a ∈ Set.range (algebraMap K E) := by
  have hi : IsIntegral K a := ha.isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K {a}) := IntermediateField.adjoin.finiteDimensional hi
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a}) := Algebra.IsAlgebraic.of_finite _ _
  have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin K {a})
  have : a ∈ IntermediateField.adjoin K {a} := IntermediateField.mem_adjoin_simple_self K a
  rw [h] at this
  exact IntermediateField.mem_bot.1 this

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

set_option synthInstance.maxHeartbeats 400000 in
theorem ultralimit_exists_transcendental {g : ℤ} (hs : Std (k := k) (L := L) g) (h1 : PlaceDegreeOne) (h2 : RiemannRochUpperBound)
    [IsAlgClosed (UP U k)]
    {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}
    (h4 : A4 S pl) (Pt : ∀ i, B.HPlace (k i) (L i)) (m : ℕ) (hm : g + 1 ≤ m) :
    ∃ t : S, t ∈ LSp (divLim pl (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ))) ∧ Transcendental (UP U k) t := by
  obtain ⟨hfin, d, hd, hdi, -⟩ := finrank_divLim hs h1 h2 h4 (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ))
  have h2d : 2 ≤ d := by
    obtain ⟨i, hi⟩ := hdi.exists
    have hg := ((hs i).2.2.1 (divAt (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ)) i)).2
    rw [deg_divAt hs h1, hi] at hg
    simp at hg
    omega
  by_contra hno
  push Not at hno
  have hle : LSp (divLim pl (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ))) ≤
      Submodule.span (UP U k) {(1 : S)} := by
    intro x hx
    have hx' : ¬ Transcendental (UP U k) x := fun h => hno x hx h
    rw [Transcendental, not_not] at hx'
    obtain ⟨c, hc⟩ := mem_range_algebraMap_of_isAlgebraic x hx'
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have := Submodule.finrank_mono hle
  have h1' : Module.finrank (UP U k) (Submodule.span (UP U k) {(1 : S)}) ≤ 1 := by
    have := finrank_span_le_card (R := UP U k) ({(1 : S)} : Set S)
    simpa using this
  omega

end UltralimitFunctionField
end G
end PadicSections
