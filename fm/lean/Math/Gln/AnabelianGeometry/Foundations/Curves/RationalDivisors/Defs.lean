import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.SeventhCondition

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def IsDivisorDefinedOver {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (D : C.Dv) : Prop :=
  ∀ N : ℤ, C.IsSpannedOverSubfield L (B.LSp (D + C.nInf N))

theorem exists_basePointFree_family_over {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (A : C.Dv)
    (hO : C.IsSpannedOverSubfield L (B.LSp A)) (hA : 2 * (C.g : ℤ) ≤ A.deg) :
    ∃ (n : ℕ) (h : Fin n → C.F), (∀ i, h i ∈ C.FunctionSubfieldOver L ∧ h i ∈ B.LSp A) ∧
      ∀ V : C.CurvePlace₂, ∃ i, h i ∉ B.LSp (A - C.pnt V) := by
  haveI : FiniteDimensional Ω (B.LSp A) := ((hC.2.1).1 A).1
  obtain ⟨n, x, hxS, hxV⟩ := FiniteAvoidingFamily.fin_family (B.LSp A) ((B.LSp A : Set C.F) ∩ C.FunctionSubfieldOver L)
    hO.symm (fun V => B.LSp (A - C.pnt V)) (fun V => DivisorClassFieldPart01.bpf hC.1 hC.2.1 hA V)
  exact ⟨n, x, fun i => ⟨(hxS i).2, (hxS i).1⟩, hxV⟩

theorem nInf_sub {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (a b : ℤ) :
    C.nInf (a + b) - C.nInf b = C.nInf a := by
  simp only [Cv.nInf, add_smul]; abel

theorem isDivisorDefinedOver_sub (hRb : Rb) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) {D D' : C.Dv}
    (hD : IsDivisorDefinedOver C L D) (hD' : IsDivisorDefinedOver C L D') : IsDivisorDefinedOver C L (D - D') := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  intro N
  set Kk : ℤ := 2 * (C.g : ℤ) - D'.deg with hKk
  have hdeg : 2 * (C.g : ℤ) ≤ (D' + C.nInf Kk).deg := by
    rw [DivisorDegreeRank.divisor_deg_add₁₁, deg_multiple_infinity C hC.1]; omega
  obtain ⟨n, h, hh, hbp⟩ := exists_basePointFree_family_over C hC L _ (hD' Kk) hdeg
  have hR := hRb p K k Ω hp hU C hC L (D + C.nInf (N + Kk)) (D' + C.nInf Kk) n h hh hbp (hD (N + Kk))
  have e : D + C.nInf (N + Kk) - (D' + C.nInf Kk) = D - D' + C.nInf N := by
    rw [← nInf_sub C N Kk]; abel
  rw [e] at hR
  exact hR

theorem isDivisorDefinedOver_zero {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (C : Cv K Ω)
    (hC : C.IsCurveModel) (L : IntermediateField K Ω) : IsDivisorDefinedOver C L 0 := by
  intro N
  rw [zero_add]
  exact ovr_riemannRochSpace_nInf C hC L N

def DivisorsDefinedOver (hRb : Rb) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) : AddSubgroup C.Dv where
  carrier := {D | IsDivisorDefinedOver C L D}
  zero_mem' := by
    haveI : IsAlgClosed Ω := hU.2.2.1
    exact isDivisorDefinedOver_zero C hC L
  add_mem' := by
    intro D D' hD hD'
    haveI : IsAlgClosed Ω := hU.2.2.1
    have hn : IsDivisorDefinedOver C L (0 - D') := isDivisorDefinedOver_sub hRb hp hU C hC L (isDivisorDefinedOver_zero C hC L) hD'
    have := isDivisorDefinedOver_sub hRb hp hU C hC L hD hn
    simpa using this
  neg_mem' := by
    intro D hD
    haveI : IsAlgClosed Ω := hU.2.2.1
    have := isDivisorDefinedOver_sub hRb hp hU C hC L (isDivisorDefinedOver_zero C hC L) hD
    simpa using this

theorem mem_divisorsDefinedOver (hRb : Rb) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (D : C.Dv) :
    D ∈ DivisorsDefinedOver hRb hp hU C hC L ↔ IsDivisorDefinedOver C L D := Iff.rfl

end PadicSections.G.ThetaVarieties
