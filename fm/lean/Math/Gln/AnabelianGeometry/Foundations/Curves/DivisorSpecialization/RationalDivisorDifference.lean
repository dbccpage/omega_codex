import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.GenericPointAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPair.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusLocalRing.PointFieldMonotone
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.GaloisTransport
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.Existence
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.DivisorDescentStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sub_mem_rationallySpannedDivisors (hRa : PlaceDivisorFifthStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (L : IntermediateField K Ω) {X Y : C.Dv}
    (hX : X ∈ RationallySpannedDivisors C L) (hY : Y ∈ RationallySpannedDivisors C L) : X - Y ∈ RationallySpannedDivisors C L := by
  obtain ⟨G, hG, -⟩ := hRa p K k Ω hp hU C hC L
  exact (hG _).mp (sub_mem ((hG _).mpr hX) ((hG _).mpr hY))

theorem correspondenceForms_equivariance (hSrA : SrA) (hSrB : SrB) (hSrD : SrD) (hSrG : SrG) (hAu0 : CurveAutomorphismProperties) (hXt : PlaceDivisorEleventhStatement)
    (hRa : PlaceDivisorFifthStatement) : CorrespondenceFormsEquivariance := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK G _ _ ρ ρ' ε hG hρ hρ' hOd X A B
    hCor hGX hA hB
  have key : ∀ g : G, ∃ (A₀ : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B₀ : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
      (∀ h h₂ : Δ.FormsWithBoundedPoles 0, (h₂ : C.F) = Δ.sh (ρ g) h → A₀ h₂ = A h) ∧
      (∀ η : Δ'.FormsWithBoundedPoles 0, ((B₀ η : Δ.FormsWithBoundedPoles 0) : C.F) = Δ.sh (ρ g) (B η)) ∧
      (∀ h : Δ.FormsWithBoundedPoles 0, ((A h : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.sh (ρ' g) (A₀ h)) ∧
      (∀ η η₂ : Δ'.FormsWithBoundedPoles 0, (η₂ : C'.F) = Δ'.sh (ρ' g) η → B η₂ = B₀ η) := by
    intro g
    set P' := PadicSections.B.HPlace.push (ka (ρ' g)) P with hP'def
    set X₁ := PadicSections.B.HDiv.push (ka (ρ g)) X with hX₁def
    have hGp' : C'.IsGenericPointOver (k0 K k Ω) P' := genericPoint_push_of_mem_au (hρ' g) hP
    have hptF : C'.ptF (k0 K k Ω) P' = C'.ptF (k0 K k Ω) P := ptF_eq (hρ' g) P
    have hAu := hAu0 p K k Ω hp hU C hC Δ (ρ g) (hρ g)
    have hL := (hAu.2.2.2.2.2.2.1 (C'.ptF (k0 K k Ω) P) (PointFieldComparison.le_pointField₃ C' _ P)).2.1 X hGX.1
    have hGX₁ : IsPointFieldDegreeZeroDivisor k C P X₁ := ⟨hL, push_div0 _ hGX.2⟩
    have hGX₁' : IsPointFieldDegreeZeroDivisor k C P' X₁ := by
      show X₁ ∈ RationallySpannedDivisors C (C'.ptF (k0 K k Ω) P') ∧ _
      rw [hptF]; exact hGX₁
    obtain ⟨-, hXt2⟩ := hXt p K k Ω hp hU C' hC' (k0 K k Ω) P le_rfl hP
    have hmap : (k0 K k Ω).map (AlgEquiv.refl : Ω ≃ₐ[K] Ω).toAlgHom = k0 K k Ω := by
      ext x; simp
    obtain ⟨σ, hσ, hgp⟩ := hXt2 AlgEquiv.refl P' (trdeg_constants_lt_aleph0 hU) (by rw [hmap]; exact hGp')
    have hσ' : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => by simpa using hσ c hc
    have hfl := hCor.2 g σ hσ' hgp
    have hSG := hSrG p K k Ω hp hU C hC Δ C' hC' Δ' P hP X A B hGX hA hB
    obtain ⟨hAσ, hBσ⟩ := hSG.2.2 σ hσ'
    rw [hgp] at hAσ hBσ
    have hGXσ : IsPointFieldDegreeZeroDivisor k C P' (C.gs σ X) := by
      refine ⟨?_, push_div0 _ hGX.2⟩
      have h1 := DefinitionFieldPushforward.gl_push hp hU hC σ hGX.1
      have h2 := RationalDivisorMonotone.gl_mono (map_pointField_le_pointField_galoisPlace hC' σ hσ' P) h1
      rw [hgp] at h2
      exact h2
    have hGXD : IsPointFieldDegreeZeroDivisor k C P' (C.gs σ X - X₁) :=
      ⟨sub_mem_rationallySpannedDivisors hRa hp hU hC _ hGXσ.1 hGX₁'.1, sub_mem hGXσ.2 hGX₁'.2⟩
    obtain ⟨A₁, hA₁, -⟩ := hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P' hGp' X₁ hGX₁'
    obtain ⟨B₁, hB₁, -⟩ := hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P' hGp' X₁ hGX₁'
    obtain ⟨AD, hAD, -⟩ := hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P' hGp' _ hGXD
    obtain ⟨BD, hBD, -⟩ := hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P' hGp' _ hGXD
    obtain ⟨hsA, hsB, h0⟩ :=
      hSrD p K k Ω hp hU C hC Δ C' hC' Δ' P' hGp' _ X₁ AD A₁ BD B₁ hGXD hGX₁' hAD hBD hA₁ hB₁
    obtain ⟨rfl, rfl⟩ := h0 hfl
    rw [sub_add_cancel, zero_add] at hsA hsB
    have eA : A = A₁ := (hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P' hGp' _ hGXσ).unique hAσ hsA
    have eB : B = B₁ := (hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P' hGp' _ hGXσ).unique hBσ hsB
    subst eA eB
    obtain ⟨A₀, hA₀, -⟩ := hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP X₁ hGX₁
    obtain ⟨B₀, hB₀, -⟩ := hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP X₁ hGX₁
    obtain ⟨h1a, h1b⟩ := hSG.1 (ρ g) (hρ g) A₀ B₀ hA₀ hB₀
    have hSG₁ := hSrG p K k Ω hp hU C hC Δ C' hC' Δ' P hP X₁ A₀ B₀ hGX₁ hA₀ hB₀
    obtain ⟨h2a, h2b⟩ := hSG₁.2.1 (ρ' g) (hρ' g) A B hA₁ hB₁
    exact ⟨A₀, B₀, h1a, h1b, h2a, h2b⟩
  refine ⟨fun g h h₂ hh => ?_, fun g η η₂ hη => ?_⟩
  · obtain ⟨A₀, B₀, h1a, -, h2a, -⟩ := key g
    rw [h2a h₂, h1a h h₂ hh]
  · obtain ⟨A₀, B₀, -, h1b, -, h2b⟩ := key g
    rw [h2b η η₂ hη, h1b η]

end PadicSections.G.Mv
