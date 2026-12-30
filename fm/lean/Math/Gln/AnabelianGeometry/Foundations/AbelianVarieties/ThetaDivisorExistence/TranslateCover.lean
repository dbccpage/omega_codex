import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ZeroPlacesRational

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_finite_translate_cover (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (a : T.M) :
    ∃ Bs : Finset T.M, (∀ β ∈ Bs, T.IsFixedOverSubfield (k0 K k Ω) β) ∧
      (∀ β ∈ Bs, ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + β) ≠ 0 ∧
        T.ϑ (y + (a + β)) ≠ 0) ∧
      ∀ V : C.CurvePlace₂, ∃ β ∈ Bs, ∀ y : T.M, π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β) ≠ 0 ∧
        T.ϑ (y + (a + β)) ≠ 0 := by
  obtain ⟨V₀, y₀, hV₀, -⟩ := exists_place_notMem_finite₂ p K k Ω hp hU C hC h T hT π hπ (Set.finite_empty (α := C.CurvePlace₂))
  obtain ⟨β₀, hβ₀k, hβ₀⟩ := exists_rational_forall_theta_add_ne_zero p K k Ω hp hU C hC h T hT π hπ {y₀, y₀ + a}
  have g1 : T.ϑ (y₀ + β₀) ≠ 0 := hβ₀ _ (by simp)
  have g2 : T.ϑ (y₀ + (a + β₀)) ≠ 0 := by rw [← add_assoc]; exact hβ₀ _ (by simp)
  have hS : (ThetaVanishingPlaces C T π β₀ ∪ ThetaVanishingPlaces C T π (a + β₀)).Finite :=
    (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ β₀ V₀ y₀ hV₀ g1).union (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ (a + β₀) V₀ y₀ hV₀ g2)
  have hrep : ∀ V : C.CurvePlace₂, ∃ y, π V = ZarhinThetaJacobians.cl T y := fun V => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
    exact ⟨y, hy.symm⟩
  choose yV hyV using hrep
  have hβ : ∀ V : C.CurvePlace₂, ∃ β : T.M, T.IsFixedOverSubfield (k0 K k Ω) β ∧
      ∀ X ∈ ({yV V, yV V + a} : Finset T.M), T.ϑ (X + β) ≠ 0 :=
    fun V => exists_rational_forall_theta_add_ne_zero p K k Ω hp hU C hC h T hT π hπ _
  choose β hβk hβ using hβ
  have q1 : ∀ V, T.ϑ (yV V + β V) ≠ 0 := fun V => hβ V _ (by simp)
  have q2 : ∀ V, T.ϑ (yV V + (a + β V)) ≠ 0 := fun V => by
    rw [← add_assoc]; exact hβ V _ (by simp)
  refine ⟨insert β₀ (hS.toFinset.image β), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hβ₀k
    · obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hx
      exact hβk V
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨V₀, y₀, hV₀, g1, g2⟩
    · obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨V, yV V, hyV V, q1 V, q2 V⟩
  · intro V
    by_cases hVS : V ∈ ThetaVanishingPlaces C T π β₀ ∪ ThetaVanishingPlaces C T π (a + β₀)
    · refine ⟨β V, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨V, hS.mem_toFinset.2 hVS, rfl⟩),
        fun y hy => ⟨theta_add_ne_zero_of_cl_eq p K k Ω hp hU C hC h T hT π hπ (hyV V) hy _ (q1 V),
          theta_add_ne_zero_of_cl_eq p K k Ω hp hU C hC h T hT π hπ (hyV V) hy _ (q2 V)⟩⟩
    · rw [Set.mem_union, not_or] at hVS
      exact ⟨β₀, Finset.mem_insert_self _ _, fun y hy =>
        ⟨fun hz => hVS.1 ⟨y, hy, hz⟩, fun hz => hVS.2 ⟨y, hy, hz⟩⟩⟩

end PadicSections.G.Mv
