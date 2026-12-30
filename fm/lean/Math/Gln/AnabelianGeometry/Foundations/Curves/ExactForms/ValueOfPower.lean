import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CoefficientMatrix
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.TruncatedDeterminant
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.DistinctOrdersModP
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem specializesTo_det {Ω : Type} [Field Ω] (sp : Sp Ω) {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n Ω) (h : ∀ i j, sp.SpecializesTo₂ (A i j) (B i j)) : sp.SpecializesTo₂ A.det B.det := by
  choose hw hρ using h
  let Aw : Matrix n n sp.w := Matrix.of fun i j => ⟨A i j, hw i j⟩
  have h1 : (sp.w.subtype.mapMatrix Aw) = A := by ext i j; rfl
  have h2 : (sp.ρ.mapMatrix Aw) = B := by ext i j; exact hρ i j
  have hdet : A.det = ((Aw.det : sp.w) : Ω) := by
    conv_lhs => rw [← h1]
    rw [← RingHom.map_det]; rfl
  refine ⟨hdet ▸ Aw.det.2, ?_⟩
  have : (⟨A.det, hdet ▸ Aw.det.2⟩ : sp.w) = Aw.det := Subtype.ext hdet
  rw [this, RingHom.map_det, h2]

theorem det_mem_and_adjugate_mem_subring {Ω : Type} [Field Ω] (S : Subring Ω) {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n Ω) (h : ∀ i j, A i j ∈ S) : A.det ∈ S ∧ ∀ i j, A.adjugate i j ∈ S := by
  let AS : Matrix n n S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have h1 : S.subtype.mapMatrix AS = A := by ext i j; rfl
  have hdet : A.det = ((AS.det : S) : Ω) := by
    conv_lhs => rw [← h1]
    rw [← RingHom.map_det]; rfl
  refine ⟨hdet ▸ AS.det.2, fun i j => ?_⟩
  have hadj : A.adjugate i j = ((AS.adjugate i j : S) : Ω) := by
    conv_lhs => rw [← h1]
    rw [← RingHom.map_adjugate]; rfl
  rw [hadj]; exact (AS.adjugate i j).2

theorem placeValue_pow_char {p : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fact p.Prime]
    {C : Cv K Ω} [CharP C.F p] (hF : B.IsFunField Ω C.F) [IsAlgClosed Ω] (V : C.CurvePlace₂) (f : C.F)
    (hf : f ∈ V.1) : C.vl V (f ^ p) = C.vl V f ^ p := by
  apply PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃
  have h := PlaceValueLinearity.valuation_sub_value_lt_one₄ C hF V f hf
  rw [map_pow, ← sub_pow_char, map_pow]
  exact pow_lt_one₀ zero_le h (Fact.out : p.Prime).ne_zero

end PadicSections.G
