import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.CrossRelation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.QuotientValue
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaLevelOne.CoefficientRelation
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.UniformizerDerivative
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.SpecialGenerator

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpanTransferConstruction

def ExistsNonRationalPlace : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∃ V : C.CurvePlace₂, ¬ C.IsRationalPointOver (k0 K k Ω) V

theorem beta {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (y a : T.M) :
    ∃ β : T.M, T.IsFixedOverSubfield (k0 K k Ω) β ∧ T.ϑ (y + β) ≠ 0 ∧ T.ϑ (y + a + β) ≠ 0 := by
  obtain ⟨β, hβ, hne⟩ := hT.o11 {y, y + a} {1} (by
    intro n hn; rw [Finset.mem_singleton] at hn; subst hn
    intro hd; exact hp.not_dvd_one (by exact_mod_cast hd))
  refine ⟨β, hβ, ?_, ?_⟩
  · have := hne y (by simp) 1 (by simp); rwa [one_zsmul] at this
  · have := hne (y + a) (by simp) 1 (by simp); rwa [one_zsmul] at this

end SpanTransferConstruction

namespace SpanTransferConstruction

theorem one {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hZ : ThetaZeroPlacesFinite) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : T.M}
    {D D' : C.Dv} {e e' : T.M → C.F} {c c' : C.CurvePlace₂ → T.M → Ωˣ} (hK : Kvc C T π a D e c)
    (hK' : Kvc C T π a D' e' c') (heL : ∀ b, T.IsFixedOverSubfield L b → e b ∈ C.FunctionSubfieldOver L)
    (heL' : ∀ b, T.IsFixedOverSubfield L b → e' b ∈ C.FunctionSubfieldOver L) (hNK : ∃ V : C.CurvePlace₂, ¬ C.IsRationalPointOver (k0 K k Ω) V) :
    ∃ φ : C.F, φ ≠ 0 ∧ φ ∈ C.FunctionSubfieldOver L ∧ B.IsDivOf Ω C.F φ⁻¹ (D' - D) ∧
      ∀ b, SpanTransferFunction.Fine C π (k0 K k Ω) b → e' b = φ * e b := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hinf : Infinite C.CurvePlace₂ := (PadicSections.V.CBaseT_base Ω C.F hC.1).2.2.2.2.1
  obtain ⟨V₀⟩ : Nonempty C.CurvePlace₂ := inferInstance
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π V₀)
  have hcl₀ : π V₀ = ZarhinThetaJacobians.cl T y₀ := hy₀.symm
  obtain ⟨β, hβk, n1, n2⟩ := beta hp hT y₀ a
  obtain ⟨hne, -, -⟩ := ExactOrderValuation.ord_exact p K k Ω hp hU C hC T π a D e c hK V₀ y₀ β hcl₀ n1 n2
  obtain ⟨hne', -, -⟩ := ExactOrderValuation.ord_exact p K k Ω hp hU C hC T π a D' e' c' hK' V₀ y₀ β hcl₀ n1 n2
  have hk : k0 K k Ω ≤ L := baseField_le_of_closed hU hL
  have hβL : T.IsFixedOverSubfield L β := fixed_of_fixed_baseField hk hβk
  have hgβ : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + β) ≠ 0 := ⟨V₀, y₀, hcl₀, n1⟩
  have rel : ∀ b, (∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) ≠ 0) →
      e' b = (e' β / e β) * e b := by
    intro b hb
    have hx := ThetaCrossIdentity.cross hp hU hZ hT hC hπ hK hK' hb hgβ
    field_simp
    rw [hx]; ring
  refine ⟨e' β / e β, div_ne_zero hne' hne, div_mem (heL' β hβL) (heL β hβL), ?_, ?_⟩
  · intro V t ht
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
    have hcl : π V = ZarhinThetaJacobians.cl T y := hy.symm
    obtain ⟨γ, -, m1, m2⟩ := beta hp hT y a
    obtain ⟨g0, v0, -⟩ := ExactOrderValuation.ord_exact p K k Ω hp hU C hC T π a D e c hK V y γ hcl m1 m2
    obtain ⟨-, v1, -⟩ := ExactOrderValuation.ord_exact p K k Ω hp hU C hC T π a D' e' c' hK' V y γ hcl m1 m2
    have hr := rel γ ⟨V, y, hcl, m1⟩
    have hut : V.1.valuation (un C V) = V.1.valuation t :=
      UniformizerValuationRelation.unif_val_eq (isUnif_chosen_uniformizer hC.1 V) ht
    have hu0 : V.1.valuation (un C V) ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ V (isUnif_chosen_uniformizer hC.1 V)
    have hv0 : V.1.valuation (e γ) ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
    have hφ : V.1.valuation (e' β / e β) = V.1.valuation (e' γ) / V.1.valuation (e γ) := by
      rw [hr, map_mul, mul_div_assoc, div_self hv0, mul_one]
    rw [map_inv₀, hφ, v0, v1, ← hut, Finsupp.sub_apply, inv_div, ← zpow_sub₀ hu0]
    congr 1; ring
  · intro b hb
    obtain ⟨V, hV⟩ := hNK
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
    exact rel b ⟨V, y, hy.symm, hb.2 V y hV hy.symm⟩

end SpanTransferConstruction

namespace SpanTransferConstruction

theorem phi_of (hZ : ThetaZeroPlacesFinite) (hNK : ExistsNonRationalPlace) : SpanTransferFunction.Phi := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG L hL a hGen hFa
    D D' e₁ e₁' e₂ e₂' c₁ c₁' c₂ c₂' hk hk'
  obtain ⟨φ₁, h10, h1L, h1d, h1e⟩ := one hp hU hZ hT hM1 hMo1 hL hk.1 hk'.1
    (fun b hb => (hk.2.2 b hb).1) (fun b hb => (hk'.2.2 b hb).1) (hNK p K k Ω hp hU C₁ hM1)
  obtain ⟨φ₂, h20, h2L, h2d, h2e⟩ := one hp hU hZ hT hM2 hMo2 hL hk.2.1 hk'.2.1
    (fun b hb => (hk.2.2 b hb).2) (fun b hb => (hk'.2.2 b hb).2) (hNK p K k Ω hp hU C₂ hM2)
  exact ⟨φ₁, φ₂, (D'.1 - D.1, D'.2 - D.2), h10, h20, h1L, h2L, h1d, h2d,
    Prod.ext (by simp) (by simp), h1e, h2e⟩

theorem move_of (hZ : ThetaZeroPlacesFinite) (hNK : ExistsNonRationalPlace) : SpanReferenceTransfer.Move :=
  SpanTransferFunction.move_of (phi_of hZ hNK)

end SpanTransferConstruction

end PadicSections.G.Mv
