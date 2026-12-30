import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPair.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem mem_degreeZero_of_mem_principal {p : ℕ} (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {y : C.Dv}
    (hy : y ∈ B.Prin Ω C.F) : y ∈ B.DegreeZeroDivisors Ω C.F := by
  obtain ⟨f, hf, hD⟩ := hy
  exact (AddMonoidHom.mem_ker).2 (LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ hU.2.2.1 hC hf hD)

theorem push_div0 {C : Cv K Ω} (s : B.ConstantPreservingAut₃ Ω C.F) {D : C.Dv} (hD : D ∈ B.DegreeZeroDivisors Ω C.F) :
    B.HDiv.push s D ∈ B.DegreeZeroDivisors Ω C.F :=
  (B.DegreeZeroDivisors.push B.placeDegreeAutInvariant_holds s ⟨D, hD⟩).2

theorem fl_add_principal_le_iff (hRa : PlaceDivisorFifthStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (L : IntermediateField K Ω) {D y : C.Dv} (hD : D ∈ B.DegreeZeroDivisors Ω C.F)
    (hy : y ∈ B.Prin Ω C.F) : C.fl (D + y) ≤ L ↔ C.fl D ≤ L := by
  obtain ⟨G, -, -, hG⟩ := hRa p K k Ω hp hU C hC L
  have hDy : D + y ∈ B.DegreeZeroDivisors Ω C.F := add_mem hD (mem_degreeZero_of_mem_principal hU hC hy)
  constructor
  · intro h
    obtain ⟨z, hz, hm⟩ := ((hG _ hDy).1).mp h
    exact ((hG _ hD).1).mpr ⟨y + z, add_mem hy hz, by rwa [← add_assoc]⟩
  · intro h
    obtain ⟨z, hz, hm⟩ := ((hG _ hD).1).mp h
    exact ((hG _ hDy).1).mpr ⟨-y + z, add_mem (neg_mem hy) hz, by
      rwa [show D + y + (-y + z) = D + z by abel]⟩

theorem groupRingDivisor_add {C : Cv K Ω} {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) (X Y : C.Dv) :
    eX ρ ε (X + Y) = eX ρ ε X + eX ρ ε Y := by
  simp [eX, map_add, smul_add, Finset.sum_add_distrib]

theorem eX_mem_principal {C : Cv K Ω} {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) {y : C.Dv} (hy : y ∈ B.Prin Ω C.F) :
    eX ρ ε y ∈ B.Prin Ω C.F :=
  AddSubgroup.sum_mem _ fun g _ => AddSubgroup.zsmul_mem _ (B.push_mem_Prin _ hy) _

end

theorem exists_correspondenceClass_representative (hRa : PlaceDivisorFifthStatement) : CorrespondenceClassRepresentative := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hM hJ G _ _ ρ ρ' ε hG hρ hρ' hOd X hX
  obtain ⟨⟨hX0, hfl, hnk, he⟩, hgal⟩ := hX
  obtain ⟨GG, hGm, -, hGf⟩ := hRa p K k Ω hp hU C hC (C'.ptF (k0 K k Ω) P)
  obtain ⟨y, hy, hm⟩ := ((hGf X hX0).1).mp hfl
  have hy0 := mem_degreeZero_of_mem_principal hU hC hy
  have hX'0 : X + y ∈ B.DegreeZeroDivisors Ω C.F := add_mem hX0 hy0
  refine ⟨X + y, ⟨⟨hX'0, ?_, ?_, ?_⟩, ?_⟩, (hGm _).mp hm, hX'0⟩
  · exact (fl_add_principal_le_iff hRa hp hU hC _ hX0 hy).mpr hfl
  · exact fun h => hnk ((fl_add_principal_le_iff hRa hp hU hC _ hX0 hy).mp h)
  · rw [groupRingDivisor_add]
    have : eX ρ ε X + eX ρ ε y - Fintype.card G • (X + y) =
        (eX ρ ε X - Fintype.card G • X) + (eX ρ ε y - Fintype.card G • y) := by
      rw [smul_add]; abel
    rw [this]
    exact add_mem he (sub_mem (eX_mem_principal ρ ε hy) (AddSubgroup.nsmul_mem _ hy _))
  · intro g σ hσ hPσ
    have h1 := hgal g σ hσ hPσ
    have hD0 : C.gs σ X - B.HDiv.push (ka (ρ g)) X ∈ B.DegreeZeroDivisors Ω C.F :=
      sub_mem (push_div0 _ hX0) (push_div0 _ hX0)
    have hy' : C.gs σ y - B.HDiv.push (ka (ρ g)) y ∈ B.Prin Ω C.F :=
      sub_mem (B.push_mem_Prin _ hy) (B.push_mem_Prin _ hy)
    have : C.gs σ (X + y) - B.HDiv.push (ka (ρ g)) (X + y) =
        (C.gs σ X - B.HDiv.push (ka (ρ g)) X) + (C.gs σ y - B.HDiv.push (ka (ρ g)) y) := by
      simp only [Cv.gs, map_add]; abel
    rw [this]
    exact (fl_add_principal_le_iff hRa hp hU hC _ hD0 hy').mpr h1

end PadicSections.G.Mv
