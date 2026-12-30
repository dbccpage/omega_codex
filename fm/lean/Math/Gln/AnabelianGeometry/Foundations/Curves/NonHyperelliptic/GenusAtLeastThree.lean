import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NonHyperelliptic.Reduction

noncomputable section

open Classical

namespace PadicSections.G.EigenvectorIndependence

theorem indep {R V G ι : Type} [Field R] [AddCommGroup V] [Module R V]
    (A : G → V →ₗ[R] V) (χ : ι → G → R) (hχ : Function.Injective χ) (v : ι → V)
    (hv : ∀ i, v i ≠ 0) (he : ∀ i g, A g (v i) = χ i g • v i) : LinearIndependent R v := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro c _ i hi; simp at hi
  | insert j s hj ih =>
    intro c hc i hi
    rw [Finset.sum_insert hj] at hc
    have key : ∀ i ∈ s, c i = 0 := by
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      obtain ⟨g, hg⟩ : ∃ g, χ i g ≠ χ j g := by
        by_contra hcon
        exact hij (hχ (funext fun g => not_not.mp fun hne => hcon ⟨g, hne⟩))
      have h1 : ∑ k ∈ s, (c k * (χ k g - χ j g)) • v k = 0 := by
        have e1 := congrArg (A g) hc
        have e2 := congrArg (fun x => χ j g • x) hc
        simp only [map_add, map_sum, map_smul, he, map_zero, smul_add, Finset.smul_sum,
          smul_zero] at e1 e2
        have : (∑ k ∈ s, (c k * (χ k g - χ j g)) • v k) =
            (c j • χ j g • v j + ∑ k ∈ s, c k • χ k g • v k) -
              (χ j g • c j • v j + ∑ k ∈ s, χ j g • c k • v k) := by
          rw [add_sub_add_comm, smul_comm (χ j g) (c j) (v j), sub_self, zero_add,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_sub, sub_smul, mul_smul, mul_smul, smul_comm (χ j g) (c k)]
        rw [this, e1, e2, sub_zero]
      have := ih _ h1 i hi
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hg
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · have : c i • v i = 0 := by
        rw [Finset.sum_eq_zero (fun k hk => by rw [key k hk, zero_smul]), add_zero] at hc
        exact hc
      exact (smul_eq_zero.mp this).resolve_right (hv i)
    · exact key i hi'

end PadicSections.G.EigenvectorIndependence

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem nonHyperellipticGenusPart_of_residue (hLg : CurveDerivationStatementA) (hRs : ResidueStatement) : NonHyperellipticGenusPart := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC Δ π hM hI hN hR
  obtain ⟨G, _, _, ρ, _, _, _, χ, hχ, hω⟩ := hR
  choose ω hωS hω0 hωe using hω
  have hSl : Sl p Δ T π ≤ Δ.FormsWithBoundedPoles 0 := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨a, E, f, _, hf, hdiv, rfl⟩
    exact ((hLg p K k Ω hp hU C hC Δ).1 f hf).mpr ⟨E, hdiv⟩
  let A : G → C.F →ₗ[Ω] C.F := fun g =>
    LinearMap.mulRight Ω (Δ.dr ((ρ g) Δ.t₀)) ∘ₗ (ρ g).toLinearMap
  have hinj : Function.Injective (fun (i : Fin 4) (g : G) => ((χ i g : Ωˣ) : Ω)) := by
    intro i j hij
    apply hχ i j 0
    rw [pow_zero, pow_one]
    ext g
    exact congrFun hij g
  have hli : LinearIndependent Ω ω :=
    PadicSections.G.EigenvectorIndependence.indep A _ hinj ω hω0 (fun i g => hωe i g)
  let ω' : Fin 4 → Δ.FormsWithBoundedPoles 0 := fun i => ⟨ω i, hSl (hωS i)⟩
  have hli' : LinearIndependent Ω ω' := LinearIndependent.of_comp (Δ.FormsWithBoundedPoles 0).subtype hli
  haveI : FiniteDimensional Ω (Δ.FormsWithBoundedPoles 0) := (hC.2.1.1 _).1
  have h4 := hli'.fintype_card_le_finrank
  have hl : Module.finrank Ω (Δ.FormsWithBoundedPoles 0) = C.g := by
    have := (hRs p K k Ω hp hU C hC Δ).2.2.1
    unfold CoordinateDerivation₂.FormsWithBoundedPoles
    rw [add_zero]
    exact this
  simp only [Fintype.card_fin] at h4
  omega

end PadicSections.G.Mv
