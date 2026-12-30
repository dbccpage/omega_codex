import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.TensorMultiplicationInjective

noncomputable section

open Classical

namespace PadicSections.G.FamilyDimensionConstancy

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DoubleCartierSemilinear PadicSections.G.GaloisActionBiforms PadicSections.G.BiformFamilyDimension PadicSections.G.SemilinearInjectiveSurjective PadicSections.G.TensorMapInjectivity

theorem multiCubeCohomologyDim_holds (hTn2 : TensorDifferentialAuxiliaryA) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hKtg : Ktg) : FamilyDimensionConstant := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 G hG
  have hCl := baseConstantField_isClosed hUm
  have hfin : ∀ E : C₁.Dv × C₂.Dv, FiniteDimensional Ω (TensorDifferentials Δ₁ Δ₂ E) := fun E =>
    biformSpaceFiniteDimensional_holds K Ω C₁ C₂ h1 h2 Δ₁ Δ₂ E
  have hfinG : ∀ a E, T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a E → FiniteDimensional Ω (G a E) :=
    fun a E ha hE => have := hfin E; Submodule.finiteDimensional_of_le (hG a E ha hE).1
  have shift : ∀ {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a z : T.M}
      {E : C.Dv}, HasThetaPullbackDatum C T π a E → z ∈ T.Λ → HasThetaPullbackDatum C T π (a + z) E := by
    intro C hC π hπ a z E hK hz
    obtain ⟨e, c, hc⟩ := hK
    obtain ⟨e', c', hc'⟩ := hKtf p K k Ω hp hUm C hC h T hT π hπ z (Or.inl hz)
    obtain ⟨e'', hc''⟩ := hKtc p K k Ω hp hUm C hC h T hT π hπ _ _ _ _ _ _ _ _ hc hc'
    refine ⟨e'', c * c', ?_⟩
    rw [add_zero] at hc''
    exact hc''
  have le : ∀ (b b' : T.M) (D D' : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) b → T.Gen h (k0 K k Ω) b' →
      K2 T π₁ π₂ b D → K2 T π₁ π₂ b' D' → Module.finrank Ω (G b D) ≤ Module.finrank Ω (G b' D') := by
    intro b b' D D' hb hb' hK hK'
    obtain ⟨s, -, -, h3⟩ := (hT.o6d _ hCl b hb).2 b'
    obtain ⟨σ, hσ, hσb⟩ := h3 hb'
    set y := σ • b - b' with hy
    set Dσ : C₁.Dv × C₂.Dv := (C₁.gs σ D.1, C₂.gs σ D.2) with hDσ
    have hKσ1 := (hKtg p K k Ω hp hUm C₁ h1 h T hT π₁ hm1 b D.1 hK.1).1 σ hσ
    have hKσ2 := (hKtg p K k Ω hp hUm C₂ h2 h T hT π₂ hm2 b D.2 hK.2).1 σ hσ
    have e1 : σ • b + -y = b' := by rw [hy]; abel
    have hKb' : K2 T π₁ π₂ b' Dσ := by
      refine ⟨?_, ?_⟩
      · have := shift h1 hm1 hKσ1 (T.Λ.neg_mem hσb); rwa [e1] at this
      · have := shift h2 hm2 hKσ2 (T.Λ.neg_mem hσb); rwa [e1] at this
    have e2 : σ • b = b' + y := by rw [hy]; abel
    have hGeq : G (σ • b) Dσ = G b' Dσ := by rw [e2]; exact (hG b' Dσ hb' hKb').2.1 y hσb
    have := hfinG b D hb hK
    have := hfinG b' Dσ hb' hKb'
    have := hfinG b' D' hb' hK'
    have hA : Module.finrank Ω (G b D) ≤ Module.finrank Ω (G b' Dσ) := by
      refine semi_le (TensorGaloisAction C₁ C₂ σ) σ (sg2_semi hTn2 hp hUm h1 h2 Δ₁ Δ₂ σ) σ.surjective
        (fun c => map_eq_zero_iff σ σ.injective) (G b D) (G b' Dσ) ?_ ?_
      · intro t ht
        rw [← hGeq]
        exact (hG b D hb hK).2.2.2.1 σ hσ t ht
      · intro t _ h0
        exact sg2_inj hTn2 hp hUm h1 h2 Δ₁ Δ₂ σ t h0
    have hP1 := ((hKtb p K k Ω hp hUm C₁ h1 h T hT π₁ hm1 b' Dσ.1 hKb'.1).2 D'.1).mp hK'.1
    have hP2 := ((hKtb p K k Ω hp hUm C₂ h2 h T hT π₂ hm2 b' Dσ.2 hKb'.2).2 D'.2).mp hK'.2
    obtain ⟨f, hf0, hfE⟩ := hP1
    obtain ⟨f', hf'0, hf'E⟩ := hP2
    have hB : Module.finrank Ω (G b' Dσ) ≤ Module.finrank Ω (G b' D') := by
      refine semi_le (AddMonoidHom.mulLeft (f ⊗ₜ[Ω] f')) id
        (fun c t => by simp [mul_smul_comm]) Function.surjective_id (fun c => Iff.rfl)
        (G b' Dσ) (G b' D') ?_ ?_
      · intro t ht
        have := (hG b' Dσ hb' hKb').2.2.1 f f' (Dσ - D') hf0 hf'0 hfE hf'E t ht
        rwa [sub_sub_cancel] at this
      · intro t _ h0
        exact mul_inj f f' hf0 hf'0 t h0
    exact hA.trans hB
  intro b b' D D' hb hb' hK hK'
  exact le_antisymm (le b b' D D' hb hb' hK hK') (le b' b D' D hb' hb hK' hK)

end PadicSections.G.FamilyDimensionConstancy
