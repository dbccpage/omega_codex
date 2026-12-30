import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.RationalDivisorDifference
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.IntegerLinearCombination
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaRatioRational

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DivisorDifferenceReducesPrincipal : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε →
  ∀ (X : C.Dv), Cor k C P ρ ρ' ε X → IsPointFieldDegreeZeroDivisor k C P X →
    ∃ X₀ : C.Dv, X₀ ∈ PadicSections.B.DegreeZeroDivisors Ω C.F ∧ X₀ ∈ RationallySpannedDivisors C (k0 K k Ω) ∧
      ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
        (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
        s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
        rp' P = C'.inf → Finsupp.mapDomain rp (X - X₀) ∈ PadicSections.B.Prin Ω C.F

theorem correspondenceForms_pairing_of_reduction (hSrA : SrA) (hSrB : SrB) (hSrD : SrD) (hRa : PlaceDivisorFifthStatement) (hChw : Chw) (hHz : RepartitionIdentity)
    (hred : DivisorDifferenceReducesPrincipal) : CorrespondenceFormsPairing := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK G _ _ ρ ρ' ε hG hρ hρ' hOd X A B
    hCor hGX hA hB D ks ks' hD hks hks'
  obtain ⟨X₀, hX₀0, hX₀k, hX₀r⟩ :=
    hred p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK G ρ ρ' ε hG hρ hρ' hOd X hCor hGX
  obtain ⟨H, hH⟩ := exists_addSubgroup_pointFieldDegreeZero hRa hp hU hC (k := k) P
  have hGX₀ : IsPointFieldDegreeZeroDivisor k C P X₀ :=
    ⟨RationalDivisorMonotone.gl_mono (PointFieldComparison.le_pointField₃ C' _ P) hX₀k, hX₀0⟩
  have hGX₁ : IsPointFieldDegreeZeroDivisor k C P (X - X₀) := (hH _).mpr (sub_mem ((hH _).mp hGX) ((hH _).mp hGX₀))
  have hfl₁ : C.fl (X - X₀) ≤ C'.ptF ⊥ P :=
    hChw p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK (X - X₀) hGX₁ hX₀r
  obtain ⟨GG, hGG, -, hGGf⟩ := hRa p K k Ω hp hU C hC (C'.ptF ⊥ P)
  obtain ⟨y, hy, hm⟩ := ((hGGf _ hGX₁.2).1).mp hfl₁
  have hX₂ : X - X₀ + y ∈ RationallySpannedDivisors C (C'.ptF ⊥ P) := (hGG _).mp hm
  have hGy : IsPointFieldDegreeZeroDivisor k C P y := by
    refine (hH _).mpr ?_
    have h1 : IsPointFieldDegreeZeroDivisor k C P (X - X₀ + y) :=
      ⟨RationalDivisorMonotone.gl_mono (pointField_mono C' bot_le P) hX₂,
        add_mem hGX₁.2 (mem_degreeZero_of_mem_principal hU hC hy)⟩
    have := sub_mem ((hH _).mp h1) ((hH _).mp hGX₁)
    simpa using this
  have hGX₂ : IsPointFieldDegreeZeroDivisor k C P (X - X₀ + y) := (hH _).mpr (add_mem ((hH _).mp hGX₁) ((hH _).mp hGy))
  have hGD : IsPointFieldDegreeZeroDivisor k C P (X₀ - y) := (hH _).mpr (sub_mem ((hH _).mp hGX₀) ((hH _).mp hGy))
  have hflk : C.fl X₀ ≤ k0 K k Ω := by
    obtain ⟨G0, hG0, -, hG0f⟩ := hRa p K k Ω hp hU C hC (k0 K k Ω)
    exact ((hG0f _ hX₀0).1).mpr ⟨0, zero_mem _, by simpa using (hG0 _).mpr hX₀k⟩
  have hflD : C.fl (X₀ - y) ≤ k0 K k Ω := by
    rw [sub_eq_add_neg]
    exact (fl_add_principal_le_iff hRa hp hU hC _ hX₀0 (neg_mem hy)).mpr hflk
  obtain ⟨A₂, hA₂, -⟩ := hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGX₂
  obtain ⟨B₂, hB₂, -⟩ := hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGX₂
  obtain ⟨AD, hAD, -⟩ := hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGD
  obtain ⟨BD, hBD, -⟩ := hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGD
  obtain ⟨hsA, hsB, h0⟩ := hSrD p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ _ AD A₂ BD B₂ hGD hGX₂
    hAD hBD hA₂ hB₂
  obtain ⟨rfl, rfl⟩ := h0 hflD
  have he : X₀ - y + (X - X₀ + y) = X := by abel
  rw [he, zero_add] at hsA hsB
  have eA : A = A₂ := (hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGX).unique hA hsA
  have eB : B = B₂ := (hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP _ hGX).unique hB hsB
  subst eA eB
  exact hHz p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK _ A B D ks ks' hGX₂ hX₂ hD hks hks' hA₂ hB₂

end PadicSections.G.Mv
