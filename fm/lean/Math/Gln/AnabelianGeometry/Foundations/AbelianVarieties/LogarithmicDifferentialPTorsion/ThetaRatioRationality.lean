import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaNonvanishing
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaCrossRatio
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.SpecializationOfProducts

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem WD3_of (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement) : ThetaRatiosMemPointField := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
    X i₀ hX hϑ hDn i'
  let E : IntermediateField K Ω := (k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)
  show _ ∈ E
  have hk0E : k0 K k Ω ≤ E := le_sup_left.trans le_sup_left
  have hAE : T.fl (p • a) ≤ E := le_sup_right.trans le_sup_left
  have hc0 := Products₂.c0 p K k Ω hp hU
  have hcl0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hc0.1
  have hfix := (hc0.2.1 (k0 K k Ω) hcl0).2
  have hflk : ∀ Y, T.IsFixedOverSubfield (k0 K k Ω) Y → T.fl Y ≤ E := fun Y hY =>
    (PadicSections.G.FixedIntegerCombinations.pointField_le_of_isRationalPoint T (k0 K k Ω) hfix hOK.o5f hY).trans hk0E
  have hfl : ∀ Y, T.fl Y = C.fl (i Y : C.Dv) := hJd.2.2.2.2.2.2.1
  have hMd := hC.1
  have hPt : ∀ V ∈ (C.nInf (C.g : ℤ) - C.PlaceSumDivisor₂ P).support, C.IsRationalPointOver E V := by
    intro V hV
    rw [hPv p K k Ω hp hU C hMd E V]
    intro f hf0 hfV
    by_cases hinf : V = C.inf
    · subst hinf
      have h1 := (hPv p K k Ω hp hU C hMd ⊥ C.inf).1 hMd.2.2.2.2.2.2.2.1 f hf0 hfV
      exact (bot_le : (⊥ : IntermediateField K Ω) ≤ E) h1
    · by_cases hPV : ∃ j, P j = V
      · obtain ⟨j, rfl⟩ := hPV
        have hfFL : f ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hf0)
        have h1 : C.vl (P j) f ∈ C.ptF (k0 K k Ω) (P j) :=
          IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hfFL, hfV, rfl⟩)
        exact (le_sup_right : (⨆ j, C.ptF (k0 K k Ω) (P j)) ≤ E)
          ((le_iSup (fun j => C.ptF (k0 K k Ω) (P j)) j) h1)
      · exfalso
        simp only [not_exists] at hPV
        rw [Finsupp.mem_support_iff] at hV
        apply hV
        have hne : C.inf ≠ V := fun h' => hinf h'.symm
        simp [Cv.nInf, Cv.PlaceSumDivisor₂, Finsupp.single_apply, hne, hPV]
  have hD0 : C.nInf (C.g : ℤ) - C.PlaceSumDivisor₂ P ∈ B.DegreeZeroDivisors Ω C.F := hX ▸ (i X).2
  have hXE : T.fl X ≤ E := by
    rw [hfl X, hX]
    exact (hJp p K k Ω hp hU C hMd E _ hPt).2.2 hD0
  have hX₀E : T.fl X₀ ≤ E := hflk X₀ hd.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hBE : ∀ (i'' : Fin N) (t : Fin n), T.fl (Bt i'' t.succ) ≤ E := fun i'' t =>
    hflk _ ((hd.2.2.1 i'').2.1 t.succ (by simp))
  exact ThetaCrossRatio.ratio T hOK E X X₀ ((n.succ) • a) (Bt i') (Bt i₀) (hd.2.2.1 i').1 (hd.2.2.1 i₀).1
    hXE hX₀E hAE (hBE i') (hBE i₀)

end PadicSections.G.Mv
