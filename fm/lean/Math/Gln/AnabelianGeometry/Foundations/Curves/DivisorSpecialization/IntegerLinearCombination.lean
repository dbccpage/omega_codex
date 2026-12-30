import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPair.PrincipalDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem exists_addSubgroup_pointFieldDegreeZero (hRa : PlaceDivisorFifthStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {C' : Cv K Ω} (P : C'.CurvePlace₂) : ∃ H : AddSubgroup C.Dv, ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X ↔ X ∈ H := by
  obtain ⟨G, hG, -⟩ := hRa p K k Ω hp hU C hC (C'.ptF (k0 K k Ω) P)
  refine ⟨G ⊓ B.DegreeZeroDivisors Ω C.F, fun X => ?_⟩
  rw [AddSubgroup.mem_inf, hG]
  rfl

theorem fl_le_of_mem_principal (hRa : PlaceDivisorFifthStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) {y : C.Dv} (hy : y ∈ B.Prin Ω C.F) : C.fl y ≤ L := by
  obtain ⟨G, -, -, hG⟩ := hRa p K k Ω hp hU C hC L
  exact ((hG y (mem_degreeZero_of_mem_principal hU hC hy)).1).mpr ⟨-y, neg_mem hy, by simp [G.zero_mem]⟩

variable (hSrA : SrA) (hSrB : SrB) (hSrD : SrD) (hRa : PlaceDivisorFifthStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
  {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂}
  (hP : C'.IsGenericPointOver (k0 K k Ω) P)
include hSrA hSrB hSrD hRa hp hU hC hC' hP

theorem isA_and_isB_zero_of_principal {y : C.Dv} (hGy : IsPointFieldDegreeZeroDivisor k C P y) (hy : y ∈ B.Prin Ω C.F) :
    IsForwardDifferentialMap k Δ Δ' P y 0 ∧ IsBackwardDifferentialMap k p Δ Δ' P y 0 := by
  obtain ⟨A, hA, -⟩ := hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP y hGy
  obtain ⟨B', hB, -⟩ := hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP y hGy
  obtain ⟨-, -, h0⟩ := hSrD p K k Ω hp hU C hC Δ C' hC' Δ' P hP y y A A B' B' hGy hGy hA hB hA hB
  obtain ⟨rfl, rfl⟩ := h0 (fl_le_of_mem_principal hRa hp hU hC _ hy)
  exact ⟨hA, hB⟩

theorem differentialMaps_neg {X : C.Dv} {A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0} {B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0}
    (hGX : IsPointFieldDegreeZeroDivisor k C P X) (hA : IsForwardDifferentialMap k Δ Δ' P X A) (hB : IsBackwardDifferentialMap k p Δ Δ' P X B) :
    IsForwardDifferentialMap k Δ Δ' P (-X) (-A) ∧ IsBackwardDifferentialMap k p Δ Δ' P (-X) (-B) := by
  obtain ⟨H, hH⟩ := exists_addSubgroup_pointFieldDegreeZero hRa hp hU hC (k := k) P
  have hGn : IsPointFieldDegreeZeroDivisor k C P (-X) := (hH _).mpr (neg_mem ((hH _).mp hGX))
  have hG0 : IsPointFieldDegreeZeroDivisor k C P 0 := (hH _).mpr H.zero_mem
  obtain ⟨A', hA', -⟩ := hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGn
  obtain ⟨B', hB', -⟩ := hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGn
  obtain ⟨hsA, hsB, -⟩ := hSrD p K k Ω hp hU C hC Δ C' hC' Δ' P hP X (-X) A A' B B' hGX hGn hA hB hA' hB'
  rw [add_neg_cancel] at hsA hsB
  obtain ⟨h0A, h0B⟩ := isA_and_isB_zero_of_principal hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP hG0 (zero_mem _)
  have e1 : A + A' = 0 := (hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hG0).unique hsA h0A
  have e2 : B + B' = 0 := (hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hG0).unique hsB h0B
  rw [← eq_neg_of_add_eq_zero_right e1, ← eq_neg_of_add_eq_zero_right e2]
  exact ⟨hA', hB'⟩

theorem differentialMaps_nsmul {X : C.Dv} {A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0} {B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0}
    (hGX : IsPointFieldDegreeZeroDivisor k C P X) (hA : IsForwardDifferentialMap k Δ Δ' P X A) (hB : IsBackwardDifferentialMap k p Δ Δ' P X B) (n : ℕ) :
    IsForwardDifferentialMap k Δ Δ' P (n • X) (n • A) ∧ IsBackwardDifferentialMap k p Δ Δ' P (n • X) (n • B) := by
  obtain ⟨H, hH⟩ := exists_addSubgroup_pointFieldDegreeZero hRa hp hU hC (k := k) P
  induction n with
  | zero =>
    simp only [zero_smul]
    exact isA_and_isB_zero_of_principal hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP ((hH _).mpr H.zero_mem) (zero_mem _)
  | succ n ih =>
    have hGn : IsPointFieldDegreeZeroDivisor k C P (n • X) := (hH _).mpr (AddSubgroup.nsmul_mem _ ((hH _).mp hGX) n)
    obtain ⟨hsA, hsB, -⟩ := hSrD p K k Ω hp hU C hC Δ C' hC' Δ' P hP (n • X) X _ A _ B hGn hGX
      ih.1 ih.2 hA hB
    simp only [succ_nsmul]
    exact ⟨hsA, hsB⟩

theorem differentialMaps_zsmul {X : C.Dv} {A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0} {B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0}
    (hGX : IsPointFieldDegreeZeroDivisor k C P X) (hA : IsForwardDifferentialMap k Δ Δ' P X A) (hB : IsBackwardDifferentialMap k p Δ Δ' P X B) (n : ℤ) :
    IsForwardDifferentialMap k Δ Δ' P (n • X) (n • A) ∧ IsBackwardDifferentialMap k p Δ Δ' P (n • X) (n • B) := by
  obtain ⟨H, hH⟩ := exists_addSubgroup_pointFieldDegreeZero hRa hp hU hC (k := k) P
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact differentialMaps_nsmul hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP hGX hA hB n
  · have h := differentialMaps_nsmul hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP hGX hA hB (n + 1)
    have hG' : IsPointFieldDegreeZeroDivisor k C P ((n + 1) • X) := (hH _).mpr (AddSubgroup.nsmul_mem _ ((hH _).mp hGX) _)
    have := differentialMaps_neg hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP hG' h.1 h.2
    simp only [negSucc_zsmul]
    exact this

theorem differentialMaps_sum {G : Type} (s : Finset G) (Xs : G → C.Dv) (As : G → (Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0))
    (Bs : G → (Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0)) (c : G → ℤ) (hGX : ∀ g, IsPointFieldDegreeZeroDivisor k C P (Xs g))
    (hA : ∀ g, IsForwardDifferentialMap k Δ Δ' P (Xs g) (As g)) (hB : ∀ g, IsBackwardDifferentialMap k p Δ Δ' P (Xs g) (Bs g)) :
    IsForwardDifferentialMap k Δ Δ' P (∑ g ∈ s, c g • Xs g) (∑ g ∈ s, c g • As g) ∧
      IsBackwardDifferentialMap k p Δ Δ' P (∑ g ∈ s, c g • Xs g) (∑ g ∈ s, c g • Bs g) := by
  obtain ⟨H, hH⟩ := exists_addSubgroup_pointFieldDegreeZero hRa hp hU hC (k := k) P
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isA_and_isB_zero_of_principal hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP ((hH _).mpr H.zero_mem) (zero_mem _)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := differentialMaps_zsmul hSrA hSrB hSrD hRa hp hU hC Δ hC' Δ' hP (hGX a) (hA a) (hB a) (c a)
    have hGa : IsPointFieldDegreeZeroDivisor k C P (c a • Xs a) := (hH _).mpr (AddSubgroup.zsmul_mem _ ((hH _).mp (hGX a)) _)
    have hGs : IsPointFieldDegreeZeroDivisor k C P (∑ g ∈ s, c g • Xs g) :=
      (hH _).mpr (AddSubgroup.sum_mem _ fun g _ => AddSubgroup.zsmul_mem _ ((hH _).mp (hGX g)) _)
    obtain ⟨hsA, hsB, -⟩ := hSrD p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ _ _ _ _ _ hGa hGs h1.1 h1.2
      ih.1 ih.2
    exact ⟨hsA, hsB⟩

end

end PadicSections.G.Mv
