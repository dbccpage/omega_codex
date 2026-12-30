import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.IntegerLinearCombination
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusLocalRing.PointFieldMonotone

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem correspondenceForms_characterPart (hSrA : SrA) (hSrB : SrB) (hSrD : SrD) (hSrG : SrG) (hAu0 : CurveAutomorphismProperties) (hRa : PlaceDivisorFifthStatement) :
    CorrespondenceFormsCharacterPart := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK G _ _ ρ ρ' ε hG hρ hρ' hOd X A B
    hCor hGX hA hB
  obtain ⟨H, hH⟩ := exists_addSubgroup_pointFieldDegreeZero hRa hp hU hC (k := k) P
  have hGg : ∀ g, IsPointFieldDegreeZeroDivisor k C P (PadicSections.B.HDiv.push (ka (ρ g)) X) := fun g =>
    ⟨((hAu0 p K k Ω hp hU C hC Δ (ρ g) (hρ g)).2.2.2.2.2.2.1 _
      (PointFieldComparison.le_pointField₃ C' _ P)).2.1 X hGX.1, push_div0 _ hGX.2⟩
  have hex : ∀ g, ∃ (Ag : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (Bg : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
      IsForwardDifferentialMap k Δ Δ' P (PadicSections.B.HDiv.push (ka (ρ g)) X) Ag ∧
        IsBackwardDifferentialMap k p Δ Δ' P (PadicSections.B.HDiv.push (ka (ρ g)) X) Bg := fun g => by
    obtain ⟨a, ha, -⟩ := hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ (hGg g)
    obtain ⟨b, hb, -⟩ := hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ (hGg g)
    exact ⟨a, b, ha, hb⟩
  choose As Bs hAs hBs using hex
  have hSG := hSrG p K k Ω hp hU C hC Δ C' hC' Δ' P hP X A B hGX hA hB
  have h1 := fun g => hSG.1 (ρ g) (hρ g) (As g) (Bs g) (hAs g) (hBs g)
  obtain ⟨hsA, hsB⟩ := differentialMaps_sum hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP Finset.univ
    (fun g => PadicSections.B.HDiv.push (ka (ρ g)) X) As Bs ε hGg hAs hBs
  have hGe : IsPointFieldDegreeZeroDivisor k C P (eX ρ ε X) :=
    (hH _).mpr (AddSubgroup.sum_mem _ fun g _ => AddSubgroup.zsmul_mem _ ((hH _).mp (hGg g)) _)
  have hy : eX ρ ε X - Fintype.card G • X ∈ PadicSections.B.Prin Ω C.F := hCor.1.2.2.2
  have hGn : IsPointFieldDegreeZeroDivisor k C P (Fintype.card G • X) :=
    (hH _).mpr (AddSubgroup.nsmul_mem _ ((hH _).mp hGX) _)
  have hGy : IsPointFieldDegreeZeroDivisor k C P (eX ρ ε X - Fintype.card G • X) :=
    (hH _).mpr (sub_mem ((hH _).mp hGe) ((hH _).mp hGn))
  obtain ⟨hnA, hnB⟩ := differentialMaps_nsmul hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP hGX hA hB
    (Fintype.card G)
  have hyA := isA_and_isB_zero_of_principal hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP hGy hy
  obtain ⟨hcA, hcB, -⟩ := hSrD p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ _ _ _ _ _ hGn hGy hnA hnB
    hyA.1 hyA.2
  have he : Fintype.card G • X + (eX ρ ε X - Fintype.card G • X) = eX ρ ε X := by abel
  rw [he, add_zero] at hcA hcB
  have eA : (∑ g ∈ Finset.univ, ε g • As g) = Fintype.card G • A :=
    (hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGe).unique hsA hcA
  have eB : (∑ g ∈ Finset.univ, ε g • Bs g) = Fintype.card G • B :=
    (hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGe).unique hsB hcB
  refine ⟨fun h h₂ hh => ?_, fun η => ?_⟩
  · have hmem : ∀ g, Δ.sh (ρ g) (h : C.F) ∈ Δ.FormsWithBoundedPoles 0 := fun g =>
      (hAu0 p K k Ω hp hU C hC Δ (ρ g) (hρ g)).1 h h.2
    let hg : G → Δ.FormsWithBoundedPoles 0 := fun g => ⟨Δ.sh (ρ g) h, hmem g⟩
    have e2 : h₂ = ∑ g, ε g • hg g := by
      apply Subtype.ext
      rw [hh]
      simp [CoordinateDerivation₂.eh, hg]
    have e3 : ∀ g, A (hg g) = As g⁻¹ h := fun g => by
      refine ((h1 g⁻¹).1 (hg g) h ?_).symm
      have hc := (hAu0 p K k Ω hp hU C hC Δ (ρ g) (hρ g)).2.2.1 (ρ g⁻¹) (hρ _) h
      have h2 := (hAu0 p K k Ω hp hU C hC Δ (ρ g) (hρ g)).2.1 h
      show (h : C.F) = Δ.sh (ρ g⁻¹) (Δ.sh (ρ g) h)
      rw [← hc, ← map_mul, inv_mul_cancel, map_one, h2]
    calc A h₂ = ∑ g, ε g • A (hg g) := by rw [e2, map_sum]; simp [map_zsmul]
      _ = ∑ g, ε g • As g⁻¹ h := by simp only [e3]
      _ = ∑ g, ε g⁻¹ • As g⁻¹ h := by simp only [hOd.2.1]
      _ = ∑ g, ε g • As g h := Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => rfl)
      _ = (∑ g ∈ Finset.univ, ε g • As g) h := by simp
      _ = Fintype.card G • A h := by rw [eA]; rfl
  · have := congrArg (fun L : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0 => ((L η : Δ.FormsWithBoundedPoles 0) : C.F)) eB
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower] at this
    unfold CoordinateDerivation₂.eh
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [(h1 g).2 η]

end PadicSections.G.Mv
