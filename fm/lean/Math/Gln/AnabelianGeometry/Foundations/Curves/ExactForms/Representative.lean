import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.VanishingReduction
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem adjoin_le_adjoin_of_le_sup {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L A A' : IntermediateField K Ω) (h : A ≤ L ⊔ A') :
    IntermediateField.adjoin L (A : Set Ω) ≤ IntermediateField.adjoin L (A' : Set Ω) := by
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  have hs : L ⊔ A' ≤ (IntermediateField.adjoin L (A' : Set Ω)).restrictScalars K := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · exact (IntermediateField.adjoin L (A' : Set Ω)).algebraMap_mem ⟨y, hy⟩
    · exact IntermediateField.subset_adjoin L _ hy
  exact hs (h hx)

theorem genericClassRepresentative_holds (hJ6 : J6) (hJ5 : J5) (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) : GenericClassRepresentative := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC T Φ d η i hJd hOK a hGen Q hQ
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hUm).1
  set L := k0 K k Ω with hLdef
  set E : C.Dv := C.PlaceSumDivisor₂ Q - C.nInf (C.g : ℤ) with hEdef
  have hdp : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 :=
    fun V => PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hUm hC V
  have hE0 : E ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F E = 0
    simp only [hEdef, Cv.PlaceSumDivisor₂, Cv.nInf, map_sub, map_sum, map_zsmul, hdp]
    simp
  obtain ⟨G, -, hGpt, hGfl⟩ := hRa p K k Ω hp hUm C hC L
  have hinf : C.IsRationalPointOver L C.inf :=
    RationalSupport.pt_mono ⊥ L bot_le (hPv p K k Ω hp hUm C hC) C.inf hC.2.2.2.2.2.2.2.1
  have hEG : E ∈ G :=
    G.sub_mem (G.sum_mem fun j _ => hGpt _ (hQ.2.1 j)) (G.zsmul_mem (hGpt _ hinf) _)
  have hEfl : C.fl E ≤ L :=
    ((hGfl E hE0).1).2 ⟨0, (B.Prin Ω C.F).zero_mem, by simpa using hEG⟩
  set ia : C.Dv := (i a : C.Dv) with hiadef
  have hia0 : ia ∈ B.DegreeZeroDivisors Ω C.F := (i a).2
  set X : C.Dv := E - ia with hXdef
  have hX0 : X ∈ B.DegreeZeroDivisors Ω C.F := (B.DegreeZeroDivisors Ω C.F).sub_mem hE0 hia0
  obtain ⟨-, -, -, -, -, h1, -⟩ := hJ5 p K k Ω hp hUm C hC L E ia hE0 hia0
  obtain ⟨-, -, -, -, -, h2, -⟩ := hJ5 p K k Ω hp hUm C hC L E X hE0 hX0
  have hEX : E - X = ia := by rw [hXdef]; abel
  rw [hEX] at h2
  have hle1 : C.fl X ≤ L ⊔ C.fl ia := h1.trans (sup_le_sup_right hEfl _)
  have hle2 : C.fl ia ≤ L ⊔ C.fl X := h2.trans (sup_le_sup_right hEfl _)
  have hadj : IntermediateField.adjoin L (C.fl X : Set Ω) = IntermediateField.adjoin L (C.fl ia : Set Ω) :=
    le_antisymm (adjoin_le_adjoin_of_le_sup L _ _ hle1) (adjoin_le_adjoin_of_le_sup L _ _ hle2)
  have hGX : C.Gen L X := by
    unfold Cv.Gen
    rw [hadj]
    have hfl : T.fl a = C.fl (i a) := hJd.2.2.2.2.2.2.1 a
    unfold ThetaVarietyData.Gen at hGen
    rw [hfl] at hGen
    exact hGen
  obtain ⟨P, hP, hpr⟩ := ((hJ6 p K k Ω hp hUm C hC L hCl).2.1 X hX0).1 hGX
  refine ⟨P, hP, ?_⟩
  have he : ia - (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P) = -(X - (C.PlaceSumDivisor₂ P - C.nInf (C.g : ℤ))) := by
    rw [hXdef, hEdef]; abel
  rw [he]
  exact (B.Prin Ω C.F).neg_mem hpr

end PadicSections.G
