import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Defs
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Retraction
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical Pointwise

namespace PadicSections.G.ThetaVarieties

theorem fl_le_of_ovr {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (D : C.Dv)
    (eA : C.IsSpannedOverSubfield L (B.LSp (D + C.nInf (C.rX D))))
    (eB : C.IsSpannedOverSubfield L (B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX D) - D))) : C.fl D ≤ L := by
  have hUX : C.RiemannRochProductSpace D = Submodule.span Ω
      (((B.LSp (D + C.nInf (C.rX D)) : Set C.F) ∩ C.FunctionSubfieldOver L) *
        ((B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX D) - D) : Set C.F) ∩ C.FunctionSubfieldOver L)) := by
    rw [← Submodule.span_mul_span]
    unfold Cv.IsSpannedOverSubfield at eA eB
    rw [← eA, ← eB]; rfl
  have hdiv : (D + C.nInf (C.rX D)) + (C.nInf (3 * (C.g : ℤ) - C.rX D) - D) =
      C.nInf (3 * C.g) := by
    unfold Cv.nInf; rw [sub_smul]; abel
  unfold Cv.fl
  apply sInf_le
  show C.RiemannRochProductSpace D = Submodule.span Ω ((C.RiemannRochProductSpace D : Set C.F) ∩ C.RationalRiemannRochSpan L)
  apply le_antisymm
  · rw [hUX, Submodule.span_le]
    rintro x ⟨a, ⟨ha, haL⟩, b, ⟨hb, hbL⟩, rfl⟩
    refine Submodule.subset_span ⟨?_, ?_⟩
    · exact Submodule.subset_span ⟨a, ⟨ha, haL⟩, b, ⟨hb, hbL⟩, rfl⟩
    · refine functionsAreBaseCombinations_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC L _ ?_ (Subfield.mul_mem _ haL hbL)
      rw [← hdiv]; exact PadicSections.G.RiemannRochSpaceMul.riemannRochSpace_mul_mem ha hb
  · exact Submodule.span_le.2 Set.inter_subset_left

theorem ell_add_nInf_rX_eq_one {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (C : Cv K Ω)
    (hC : C.IsCurveModel) (X : C.Dv) (hX : X ∈ B.DegreeZeroDivisors Ω C.F) :
    C.ℓ (X + C.nInf (C.rX X)) = 1 ∧ C.rX X ≤ C.g := by
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  have hX0 : X.deg = 0 := hX
  have hinf : B.HDiv.deg (Finsupp.single C.inf (1 : ℤ)) = 1 := DivisorDegreeRank.divisor_deg_single_eq_coeff hF _ 1
  have hn : ∀ N : ℤ, (C.nInf N).deg = N := deg_multiple_infinity C hF
  have hgS : C.ℓ (X + C.nInf ((C.g : ℕ) : ℤ)) ≠ 0 := by
    have h := (hg.1 (X + C.nInf ((C.g : ℕ) : ℤ))).2
    rw [DivisorDegreeRank.divisor_deg_add₁₁, hX0, hn] at h
    unfold Cv.ℓ; omega
  have hrS : C.ℓ (X + C.nInf (C.rX X)) ≠ 0 :=
    Nat.sInf_mem (⟨C.g, hgS⟩ : Set.Nonempty {r : ℕ | C.ℓ (X + C.nInf r) ≠ 0})
  have hrg : C.rX X ≤ C.g := Nat.sInf_le hgS
  have hstep := PadicSections.K.riemann_roch_one_point_step Ω C.F hF
  have hr1 : C.ℓ (X + C.nInf (C.rX X)) ≤ 1 := by
    by_cases h0 : C.rX X = 0
    · have e : X + C.nInf (C.rX X) = (X - Finsupp.single C.inf 1) + Finsupp.single C.inf 1 := by
        rw [h0]; simp [Cv.nInf]
      have hz : Module.finrank Ω (B.LSp (X - Finsupp.single C.inf 1)) = 0 :=
        DivisorDegreeRank.finrank_riemannRochSpace_eq_zero_of_deg_neg₂ hF (by rw [DivisorDegreeRank.divisor_deg_sub₁₀, hX0, hinf]; norm_num)
      have := hstep (X - Finsupp.single C.inf 1) C.inf
      unfold Cv.ℓ; rw [e]; omega
    · have hlt : C.rX X - 1 < C.rX X := by omega
      have hz : C.ℓ (X + C.nInf ((C.rX X - 1 : ℕ) : ℤ)) = 0 := by
        by_contra hne; exact Nat.notMem_of_lt_sInf hlt hne
      have e : X + C.nInf (C.rX X) =
          (X + C.nInf ((C.rX X - 1 : ℕ) : ℤ)) + Finsupp.single C.inf 1 := by
        have : ((C.rX X : ℕ) : ℤ) = ((C.rX X - 1 : ℕ) : ℤ) + 1 := by omega
        rw [this]; simp [Cv.nInf, add_smul, add_assoc]
      have := hstep (X + C.nInf ((C.rX X - 1 : ℕ) : ℤ)) C.inf
      unfold Cv.ℓ at hz ⊢; rw [e]; omega
  exact ⟨by omega, hrg⟩

end PadicSections.G.ThetaVarieties
