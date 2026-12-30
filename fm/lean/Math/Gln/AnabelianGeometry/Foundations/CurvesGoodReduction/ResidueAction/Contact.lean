import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.Statements

noncomputable section

namespace PadicSections
namespace V

open B

def EmbeddingResidueFieldFinite : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (q : ℕ) [Fact q.Prime]
    (j : AlgebraicClosure L →+* PadicAlgCl q) (O : ValuationSubring L), TowRes_IsOf j O →
    Finite (IsLocalRing.ResidueField O)

def DegreeOnePlacesFiniteOverFiniteField : Prop :=
  ∀ (k Fb : Type) [Field k] [Finite k] [Field Fb] [Algebra k Fb], IsFunField k Fb →
    Finite {W : HPlace k Fb // W.deg = 1}

def TowerSectionContactAtGoodPlace : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
    ∀ (O : ValuationSubring L), TowRes_IsOf j O →
    ∀ (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
      (G : GoodRed L O FL Fb), G.NoDefect →
    ∀ (V V' : HPlace L FL) (Wb : HPlace (IsLocalRing.ResidueField O) Fb),
      V.deg = 1 → V'.deg = 1 → Wb.deg = 1 → G.RedAt V Wb → G.RedAt V' Wb →
    ∀ (W W' : ValuationSubring (TowerField₂ L F E p))
      (s s' : AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)),
      TowOver p V W → TowOver p V' W' → TowIsSec (FL := FL) p s W → TowIsSec (FL := FL) p s' W' →
    ∃ φ : TowGrp L F E p, ∀ γ ∈ PlaceDecompositionGroup₃ j, ∀ x, s' γ x = φ (s γ (φ.symm x))


section Glue
variable {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] {p : ℕ}

theorem cocycle_conj_of_section_conj {s₀ s s' : AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)}
    {α : AbsGaloisGroup L →* MulAut (TowGrp L F E p)} {c c' : AbsGaloisGroup L → TowGrp L F E p}
    (hα : K.S3ActBy s₀ α) (hc : K.IsSectionCocycle s₀ s c) (hc' : K.IsSectionCocycle s₀ s' c')
    (φ : TowGrp L F E p) (σ : AbsGaloisGroup L) (h : ∀ x, s' σ x = φ (s σ (φ.symm x))) :
    c' σ = (φ⁻¹)⁻¹ * c σ * α σ φ⁻¹ := by
  refine AlgEquiv.ext fun x => ?_
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc', h, hα, hc]
  simp [AlgEquiv.aut_inv]

end Glue

theorem TowResCon_con (hRP : Api_RedPlace2.{0}) (hRF : EmbeddingResidueFieldFinite)
    (hPF : DegreeOnePlacesFiniteOverFiniteField) (hC : TowerSectionContactAtGoodPlace) : TowerResidueContact := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hH p hp hp2 q hq j hqp hG V₀ W₀ s₀ pt W s α c h
  obtain ⟨O, hO, Fb, _, _, G, hND⟩ := hG
  have := hRF L q j O hO
  have hR : G.DegreeOnePlaceReductionUnique := hRP L O FL Fb inferInstance G hND
  classical
  let red : HPlace L FL → Option {Wb : HPlace (IsLocalRing.ResidueField O) Fb // Wb.deg = 1} :=
    fun V => if hV : V.deg = 1 then some ⟨G.redPt2 hR V hV, (hR V hV).1.choose_spec.2⟩ else none
  have : Finite {Wb : HPlace (IsLocalRing.ResidueField O) Fb // Wb.deg = 1} :=
    hPF _ Fb G.isFunField_reduction
  refine ⟨_, inferInstance, red, fun i i' e => ?_⟩
  obtain ⟨hd, hov, hsec⟩ := h.2.2.2.1 i
  obtain ⟨hd', hov', hsec'⟩ := h.2.2.2.1 i'
  have e' : G.redPt2 hR (pt i) hd = G.redPt2 hR (pt i') hd' := by
    simp only [red, dif_pos hd, dif_pos hd', Option.some.injEq] at e
    exact congrArg Subtype.val e
  have h1 := (hR (pt i) hd).1.choose_spec
  have h2 := (hR (pt i') hd').1.choose_spec
  have h2' : G.RedAt (pt i') (G.redPt2 hR (pt i) hd) := by
    rw [e']; exact h2.1
  obtain ⟨φ, hφ⟩ := hC L FL F E hH p hp hp2 q hq j hqp O hO Fb G hND (pt i) (pt i')
    (G.redPt2 hR (pt i) hd) hd hd' h1.2 h1.1 h2' (W i) (W i') (s i) (s i') hov hov' hsec hsec'
  exact ⟨φ⁻¹, fun σ hσ =>
    cocycle_conj_of_section_conj h.2.2.2.2.1 (h.2.2.2.2.2 i) (h.2.2.2.2.2 i') φ σ (hφ σ hσ)⟩

end V
end PadicSections
