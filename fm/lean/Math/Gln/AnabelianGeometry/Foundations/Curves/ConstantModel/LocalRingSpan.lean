import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LocalQuotientStep
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.LocalBaseChangeOfModel

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def SubfieldSpansLocalRings : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ L : Subfield k, SL p L → ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
    ∃ P : Subfield C.F, P ≤ PadicSections.G.ConstantModelFreeness.F1 C L J ∧ P ≤ C.FunctionSubfieldOver (k0 k k Ω) ∧
      ∀ V : C.CurvePlace₂, ∀ h ∈ V.1, ∃ b c : C.F,
        b ∈ Submodule.span Ω ((P : Set C.F) ∩ (V.1 : Set C.F)) ∧
        c ∈ Submodule.span Ω ((P : Set C.F) ∩ (V.1 : Set C.F)) ∧ C.vl V c = 1 ∧ h * c = b

def Mod : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ L : Subfield k, SL p L → ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
    ∃ (K : Type) (_ : Field K) (_ : Algebra K Ω) (C₁ : Cv K Ω) (Θ : C₁.F ≃ₐ[Ω] C.F),
      IsUniversalDomain p K K Ω ∧ C₁.IsCurveModel ∧
        ∀ f ∈ C₁.F₀, Θ f ∈ PadicSections.G.ConstantModelFreeness.F1 C L J ∧ Θ f ∈ C.FunctionSubfieldOver (k0 k k Ω)

theorem localQuotient_of_subfieldSpansLocalRings (hP : SubfieldSpansLocalRings) : PadicSections.G.LocalBaseChange₂.RegularFunctionLocalQuotient := by
  intro p k Ω _ _ _ hp hU C hC L hSL J hJg hJd V hV h hh hhV
  obtain ⟨P, hPF, hPK, hG⟩ := hP p k Ω hp hU C hC L hSL J hJg hJd
  obtain ⟨b, c, hb, hc, hv, he⟩ := hG V h hhV
  exact PadicSections.G.ValueSumLinearDisjoint.exists_mul_unit_eq_mem_adjoin_inter p hp hU C hC _ P hPF hPK V hV h hh b c hb hc hv he

theorem vlt {F : Type} [Field F] (A : ValuationSubring F) (x : F) (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x ∈ A ∧ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)), lt_iff_le_not_ge]

theorem vlt_comap {E F : Type} [Field E] [Field F] (Θ : E ≃+* F) (A : ValuationSubring F) (x : E) :
    (A.comap Θ.toRingHom).valuation x < 1 ↔ A.valuation (Θ x) < 1 := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, map_zero, Valuation.map_zero]
    exact iff_of_true zero_lt_one zero_lt_one
  have hx' : Θ x ≠ 0 := by simpa using hx
  rw [vlt _ x hx, vlt A _ hx', ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {k' : Type} [Field k'] [Algebra k' Ω]

def pl (C₁ : Cv K Ω) (C : Cv k' Ω) (Θ : C₁.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) : C₁.CurvePlace₂ :=
  ⟨V.1.comap Θ.toRingEquiv.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      show Θ (algebraMap Ω C₁.F c) ∈ V.1
      rw [AlgEquiv.commutes]
      exact V.2.1 c,
    fun h => V.2.2 (eq_top_iff.2 fun y _ => by
      have : Θ.symm y ∈ V.1.comap Θ.toRingEquiv.toRingHom := h ▸ trivial
      rw [ValuationSubring.mem_comap] at this
      simpa using this)⟩

theorem gnT (C₁ : Cv K Ω) (C : Cv k' Ω) (Θ : C₁.F ≃ₐ[Ω] C.F)
    (hG : ∀ (V : C₁.CurvePlace₂), ∀ h ∈ V.1, ∃ b c : C₁.F,
      b ∈ Submodule.span Ω ((C₁.F₀ : Set C₁.F) ∩ (V.1 : Set C₁.F)) ∧
      c ∈ Submodule.span Ω ((C₁.F₀ : Set C₁.F) ∩ (V.1 : Set C₁.F)) ∧ C₁.vl V c = 1 ∧ h * c = b) :
    ∀ V : C.CurvePlace₂, ∀ h ∈ V.1, ∃ b c : C.F,
      b ∈ Submodule.span Ω (((C₁.F₀.map Θ.toRingEquiv.toRingHom : Subfield C.F) : Set C.F) ∩ (V.1 : Set C.F)) ∧
      c ∈ Submodule.span Ω (((C₁.F₀.map Θ.toRingEquiv.toRingHom : Subfield C.F) : Set C.F) ∩ (V.1 : Set C.F)) ∧
      C.vl V c = 1 ∧ h * c = b := by
  intro V h hh
  have hh1 : Θ.symm h ∈ (pl C₁ C Θ V).1 := by
    show Θ.toRingEquiv.toRingHom (Θ.symm h) ∈ V.1
    simpa using hh
  obtain ⟨b, c, hb, hc, hv, he⟩ := hG (pl C₁ C Θ V) _ hh1
  have hspan : ∀ x ∈ Submodule.span Ω ((C₁.F₀ : Set C₁.F) ∩ ((pl C₁ C Θ V).1 : Set C₁.F)),
      Θ x ∈ Submodule.span Ω (((C₁.F₀.map Θ.toRingEquiv.toRingHom : Subfield C.F) : Set C.F) ∩
        (V.1 : Set C.F)) := by
    intro x hx
    have hm : Θ.toLinearMap x ∈ (Submodule.span Ω ((C₁.F₀ : Set C₁.F) ∩
        ((pl C₁ C Θ V).1 : Set C₁.F))).map Θ.toLinearMap := Submodule.mem_map_of_mem hx
    rw [Submodule.map_span] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨⟨y, hy1, rfl⟩, hy2⟩
  refine ⟨Θ b, Θ c, hspan _ hb, hspan _ hc, ?_, ?_⟩
  · have hv1 : (pl C₁ C Θ V).1.valuation (c - algebraMap Ω C₁.F 1) < 1 := by
      unfold Cv.vl at hv
      split_ifs at hv with hex
      · have := Classical.choose_spec hex
        rwa [hv] at this
      · exact absurd hv zero_ne_one
    apply PadicSections.G.RiemannRochSpaceRational.curveValue_eq_of_valuation_sub_lt_one
    have e : Θ c - algebraMap Ω C.F 1 = Θ.toRingEquiv (c - algebraMap Ω C₁.F 1) := by
      simp
    rw [e]
    exact (vlt_comap Θ.toRingEquiv V.1 _).1 hv1
  · rw [← he, map_mul, AlgEquiv.apply_symm_apply]

theorem subfieldSpansLocalRings_of_model (hM : Mod) : SubfieldSpansLocalRings := by
  intro p k Ω _ _ _ hp hU C hC L hSL J hJg hJd
  obtain ⟨K, iK, aK, C₁, Θ, hU1, hC1, hΘ⟩ := hM p k Ω hp hU C hC L hSL J hJg hJd
  have hG := (PadicSections.G.ThetaVarieties.gn_holds₃ p K K Ω hp hU1 C₁ hC1).2.2.2
  refine ⟨C₁.F₀.map Θ.toRingEquiv.toRingHom, ?_, ?_, gnT C₁ C Θ hG⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (hΘ f hf).1
  · rintro _ ⟨f, hf, rfl⟩
    exact (hΘ f hf).2

theorem localQuotient_of_model (hM : Mod) : PadicSections.G.LocalBaseChange₂.RegularFunctionLocalQuotient := localQuotient_of_subfieldSpansLocalRings (subfieldSpansLocalRings_of_model hM)

end PadicSections.G.LocalBaseChangeOfModel
