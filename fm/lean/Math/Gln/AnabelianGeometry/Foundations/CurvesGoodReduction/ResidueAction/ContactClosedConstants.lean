import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.ExtensionClosedConstants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.Contact

noncomputable section

namespace PadicSections
namespace V

open B

def UniquePlaceAboveDegreeOne : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ V : HPlace L FL, V.deg = 1 →
    ∃ Vb : HPlace (AlgebraicClosure L) F, Vb.1.comap (algebraMap FL F) = V.1 ∧ Vb.deg = 1 ∧
      ∀ Vb' : HPlace (AlgebraicClosure L) F, Vb'.1.comap (algebraMap FL F) = V.1 → Vb' = Vb

def DegreeOnePlaceReducesUniquely : Prop :=
  ∀ (L FL F : Type) [Field L] [NumberField L] [Field FL] [Field F] [Algebra FL F]
    [Algebra (AlgebraicClosure L) F] (q : ℕ) (_ : Fact q.Prime)
    (j : AlgebraicClosure L →+* PadicAlgCl q) (O : ValuationSubring (AlgebraicClosure L))
    (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField O) Fb)
    (G : GoodRed (AlgebraicClosure L) O F Fb), TowRes_GoodAt2 (FL := FL) j G → G.DegreeOnePlaceReductionUnique

def ReductionsOfRationalPlacesFinite : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q)
    (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) (_ : Field Fb)
    (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed (AlgebraicClosure L) O F Fb),
      TowRes_GoodAt2 (FL := FL) j G →
    {Wb : HPlace (IsLocalRing.ResidueField O) Fb | ∃ V : HPlace L FL, V.deg = 1 ∧
      ∃ Vb : HPlace (AlgebraicClosure L) F, Vb.1.comap (algebraMap FL F) = V.1 ∧ Vb.deg = 1 ∧
        G.RedAt Vb Wb}.Finite

def TowerSectionContactGeometric : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
    ∀ (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed (AlgebraicClosure L) O F Fb),
      TowRes_GoodAt2 (FL := FL) j G →
    ∀ (V V' : HPlace L FL) (Vb Vb' : HPlace (AlgebraicClosure L) F)
      (Wb : HPlace (IsLocalRing.ResidueField O) Fb),
      V.deg = 1 → V'.deg = 1 → Vb.1.comap (algebraMap FL F) = V.1 →
      Vb'.1.comap (algebraMap FL F) = V'.1 → Vb.deg = 1 → Vb'.deg = 1 → Wb.deg = 1 →
      G.RedAt Vb Wb → G.RedAt Vb' Wb →
    ∀ (W W' : ValuationSubring (TowerField₂ L F E p))
      (s s' : AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)),
      TowOver p V W → TowOver p V' W' → TowIsSec (FL := FL) p s W → TowIsSec (FL := FL) p s' W' →
    ∃ φ : TowGrp L F E p, ∀ γ ∈ PlaceDecompositionGroup₃ j, ∀ x, s' γ x = φ (s γ (φ.symm x))

theorem TowResCon3_con (hA : UniquePlaceAboveDegreeOne) (hRP : DegreeOnePlaceReducesUniquely)
    (hFin : ReductionsOfRationalPlacesFinite) (hC : TowerSectionContactGeometric) : GeometricTowerResidueContact := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hH p hp hp2 q hq j hqp hG V₀ W₀ s₀ pt W s α c h
  obtain ⟨O, hO, Fb, _, _, G, hx, hgen, huniq⟩ := hG
  have hGA : TowRes_GoodAt2 (FL := FL) j G := ⟨hO, hx, hgen, huniq⟩
  have hR : G.DegreeOnePlaceReductionUnique := hRP L FL F q hq j O Fb _ _ G hGA
  classical
  let S := {Wb : HPlace (IsLocalRing.ResidueField O) Fb | ∃ V : HPlace L FL, V.deg = 1 ∧
      ∃ Vb : HPlace (AlgebraicClosure L) F, Vb.1.comap (algebraMap FL F) = V.1 ∧ Vb.deg = 1 ∧
        G.RedAt Vb Wb}
  have hS : S.Finite := hFin L FL F E hH q hq j O Fb _ _ G hGA
  have hlift := fun (V : HPlace L FL) (hV : V.deg = 1) => (hA L FL F E hH V hV).choose_spec
  have hmem : ∀ (V : HPlace L FL) (hV : V.deg = 1),
      G.redPt2 hR (hA L FL F E hH V hV).choose (hlift V hV).2.1 ∈ S := fun V hV =>
    ⟨V, hV, _, (hlift V hV).1, (hlift V hV).2.1,
      (hR _ (hlift V hV).2.1).1.choose_spec.1⟩
  let red : HPlace L FL → Option S := fun V =>
    if hV : V.deg = 1 then some ⟨_, hmem V hV⟩ else none
  have : Finite S := hS.to_subtype
  refine ⟨Option S, inferInstance, red, fun i i' e => ?_⟩
  obtain ⟨hd, hov, hsec⟩ := h.2.2.2.1 i
  obtain ⟨hd', hov', hsec'⟩ := h.2.2.2.1 i'
  have e' : G.redPt2 hR (hA L FL F E hH (pt i) hd).choose (hlift (pt i) hd).2.1 =
      G.redPt2 hR (hA L FL F E hH (pt i') hd').choose (hlift (pt i') hd').2.1 := by
    simp only [red, dif_pos hd, dif_pos hd', Option.some.injEq] at e
    exact congrArg Subtype.val e
  have h1 := (hR _ (hlift (pt i) hd).2.1).1.choose_spec
  have h2 := (hR _ (hlift (pt i') hd').2.1).1.choose_spec
  have h2' : G.RedAt (hA L FL F E hH (pt i') hd').choose
      (G.redPt2 hR (hA L FL F E hH (pt i) hd).choose (hlift (pt i) hd).2.1) := by
    rw [e']; exact h2.1
  obtain ⟨φ, hφ⟩ := hC L FL F E hH p hp hp2 q hq j hqp O Fb _ _ G hGA (pt i) (pt i') _ _ _
    hd hd' (hlift (pt i) hd).1 (hlift (pt i') hd').1 (hlift (pt i) hd).2.1
    (hlift (pt i') hd').2.1 h1.2 h1.1 h2' (W i) (W i') (s i) (s i') hov hov' hsec hsec'
  exact ⟨φ⁻¹, fun σ hσ =>
    cocycle_conj_of_section_conj h.2.2.2.2.1 (h.2.2.2.2.2 i) (h.2.2.2.2.2 i') φ σ (hφ σ hσ)⟩

end V
end PadicSections
