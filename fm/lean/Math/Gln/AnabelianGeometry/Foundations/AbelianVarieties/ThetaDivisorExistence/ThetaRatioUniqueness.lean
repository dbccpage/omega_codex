import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaRatioFamily
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ValuesInBaseField
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.SpecializationOfProducts

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem definitionField_le_of_fixed (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {X : T.M}
    (hX : T.IsFixedOverSubfield L X) : T.fl X ≤ L :=
  PadicSections.G.FixedIntegerCombinations.pointField_le_of_isRationalPoint T L ((Products₂.c0 p K k Ω hp hU).2.1 L hL).2 hT.o5f hX

theorem placeValue_eq_ratio_of_generic (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} (hn : 2 ≤ n)
    (B B' : Fin n → T.M) (hsum : ∑ i, B i = ∑ i, B' i) (hB : ∀ i, T.IsFixedOverSubfield L (B i))
    (hB' : ∀ i, T.IsFixedOverSubfield L (B' i)) {P : C.CurvePlace₂} (hP : C.IsGenericPointOver L P) {y₀ : T.M} (hy : π P = ZarhinThetaJacobians.cl T y₀)
    (hP0 : T.ThetaTranslateProduct B' y₀ ≠ 0) (φ : C.F) (hφL : φ ∈ C.FunctionSubfieldOver L)
    (hφv : C.vl P φ = T.ThetaTranslateProduct B y₀ / T.ThetaTranslateProduct B' y₀) :
    ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ThetaTranslateProduct B' y ≠ 0 →
      φ ∈ V.1 ∧ C.vl V φ = T.ThetaTranslateProduct B y / T.ThetaTranslateProduct B' y := by
  have hA : T.IsFixedOverSubfield L (∑ i, B i) := fixed_point_sum hB
  have hS := Products₂.s0a p K k Ω hp hU h T hT L hL
  have hf : T.ThetaTranslateProduct B ∈ T.Sec L n (∑ i, B i) := hS.1 n B hn hB
  have hf' : T.ThetaTranslateProduct B' ∈ T.Sec L n (∑ i, B i) := by rw [hsum]; exact hS.1 n B' hn hB'
  have hRg : T.IsRationalPeriodicFunction L (T.ThetaTranslateProduct B') (T.ThetaTranslateProduct B / T.ThetaTranslateProduct B') :=
    (Products₂.s0b p K k Ω hp hU h T hT L hL n _ _ hn hA hf).2.2.2 _ hf'
  have hGvP := (genericValuesStatement_holds p K k Ω hp hU C hC L).2 P
  have hφP : φ ∈ P.1 := hGvP.1.1 hP φ hφL
  intro V y hV hy'
  obtain ⟨s, u, rd, rp, hsL, hsk, hR, hrp, hl⟩ :=
    exists_specialization_reduction_to_place hp hU hC hπ (placeDivisorEleventhStatement_of jR_holds) jR_holds hL hP hy V y hV
  have ey : y = T.red s y₀ + (y - T.red s y₀) := by abel
  have hd : T.ThetaTranslateProduct B' (T.red s y₀) ≠ 0 := by
    intro h0
    apply hy'
    rw [ey]; exact (denominator_add_lattice_eq_zero_iff hT B' _ _ hl).2 h0
  have hTo := hRg.2 s y₀ hsL hd
  have huniq : ∀ {a b c : Ω}, s.SpecializesTo₂ a b → s.SpecializesTo₂ a c → b = c :=
    fun ⟨_, e1⟩ ⟨_, e2⟩ => e1.symm.trans e2
  have hj := (JacobianConstruction.j8L p K k Ω hp hU C hC s u rd rp hsk hR).2.2 L hL hsL φ hφL P
  have hv' : C.vl P φ = (T.ThetaTranslateProduct B / T.ThetaTranslateProduct B') y₀ := hφv
  rw [← hv'] at hTo
  have hmem : φ ∈ (rp P).1 := hj.1.2 ⟨hφP, hTo.1⟩
  have hTo2 := hj.2 hmem
  rw [hrp] at hmem hTo2
  refine ⟨hmem, ?_⟩
  have hper := (hRg.1 (T.red s y₀) hd).2.1 _ hl
  rw [← ey] at hper
  rw [huniq hTo2 hTo, ← hper]
  rfl

theorem eq_of_placeValue_eq_thetaRatio (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (x₁ x₂ z₁ z₂ : T.M) (φ₁ φ₂ : C.F)
    (hw : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + z₁) * T.ϑ (y + z₂) ≠ 0)
    (h₁ : ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + z₁) * T.ϑ (y + z₂) ≠ 0 →
      φ₁ ∈ V.1 ∧ C.vl V φ₁ = T.ϑ (y + x₁) * T.ϑ (y + x₂) / (T.ϑ (y + z₁) * T.ϑ (y + z₂)))
    (h₂ : ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + z₁) * T.ϑ (y + z₂) ≠ 0 →
      φ₂ ∈ V.1 ∧ C.vl V φ₂ = T.ϑ (y + x₁) * T.ϑ (y + x₂) / (T.ϑ (y + z₁) * T.ϑ (y + z₂))) :
    φ₁ = φ₂ := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hinf : Infinite C.CurvePlace₂ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.2.1
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hF
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  obtain ⟨V₀, y₀, hV₀, hw₀⟩ := hw
  have hfin := (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ z₁ V₀ y₀ hV₀ (left_ne_zero_of_mul hw₀)).union
    (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ z₂ V₀ y₀ hV₀ (right_ne_zero_of_mul hw₀))
  apply eq_of_infinite_valuation_sub_lt_one C hu hdiv hfin.infinite_compl
  intro V' hV'
  obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (π V')
  have hV'' : π V' = ZarhinThetaJacobians.cl T y' := hy'.symm
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hV'
  have nz : ∀ x, V' ∉ ThetaVanishingPlaces C T π x → T.ϑ (y' + x) ≠ 0 :=
    fun x hx hz => hx ⟨y', hV'', hz⟩
  have hd := mul_ne_zero (nz _ hV'.1) (nz _ hV'.2)
  obtain ⟨m1, v1⟩ := h₁ V' y' hV'' hd
  obtain ⟨m2, v2⟩ := h₂ V' y' hV'' hd
  refine valuation_sub_lt_one_of_constCoeff_eq C (hu V') (hcf V').2.1 (hcf V').2.2.1
    ((V'.1.valuation_le_one_iff _).2 m2) ((V'.1.valuation_le_one_iff _).2 m1) ?_
  rw [← (hcf V').2.2.2 _ m1, ← (hcf V').2.2.2 _ m2, v1, v2]

end PadicSections.G.Mv
