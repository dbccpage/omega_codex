import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def RationalOrdinaryPlaceCase : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (EllAdicAlgClosure l) NNReal,
    v (p : EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
    ∀ x0 : B.HPlace ka K, x0.deg = 1 → ∀ w0 : ValuationSubring (HE.Cl K), HE.below w0 = x0.1 →
      OrdAt l v j W w0 →
    {s : ValuationSubring K | s ≠ ⊤ ∧
      ∃ w : ValuationSubring (HE.Cl K), HE.below w = s ∧ ¬ OrdAt l v j W w}.Finite

def RationalPlaceCase : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (EllAdicAlgClosure l) NNReal,
    v (p : EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → ¬ TauEqFourOnGeometricPart p W →
    ∀ x0 : B.HPlace ka K, x0.deg = 1 →
    ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ ¬ OrdAt l v j W w

def ReductionToRationalOrdinaryPlace : Prop := RationalOrdinaryPlaceCase → FiniteNonordinaryOfExistsOrdinary

def ReductionToRationalPlace : Prop := RationalPlaceCase → ExistsNonordinaryPlace

def DegAll : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (EllAdicAlgClosure l) NNReal,
    v (p : EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → TauEqFourOnGeometricPart p W →
    ∀ w0 w : ValuationSubring (HE.Cl K), w0 ≠ ⊤ → w ≠ ⊤ → OrdAt l v j W w0 → OrdAt l v j W w

def FrobEx : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
    ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∃ g : HE.GK K, HE.FrobAt g w

def LiftEx : Prop :=
  ∀ (K : Type) [Field K] (s : ValuationSubring K), ∃ w : ValuationSubring (HE.Cl K), HE.below w = s

def PsiEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka : Type) [Field ka] [Finite ka], ∃ ψ : AddChar ka (EllAdicAlgClosure l), ψ ≠ 1

def ConstantsMemValuationRing : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (s : ValuationSubring K)
    (c : ka), algebraMap ka K c ∈ s

theorem ne_top_of_below_eq {K : Type} [Field K] {w : ValuationSubring (HE.Cl K)}
    {s : ValuationSubring K} (h : HE.below w = s) (hs : s ≠ ⊤) : w ≠ ⊤ := by
  rintro rfl
  apply hs
  rw [← h]
  ext a
  simp [HE.below]

theorem valuation_tau_mul_eq_one_iff {l : ℕ} [Fact l.Prime] {ka K E : Type} [Field ka] [Field K]
    [Algebra ka K] [Field E] [Algebra ℚ_[l] E] (v : Valuation (EllAdicAlgClosure l) NNReal)
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hb : FunctionFieldBasicProperties ka K) (la : B.HDiv ka K → EllAdicAlgClosure l) (x : B.HPlace ka K)
    (w : ValuationSubring (HE.Cl K)) (hw : HE.below w = x.1) (g : HE.GK K)
    (h : la (Finsupp.single x 1) ^ 2 = j (HE.tau W g) * ((Nat.card ka ^ x.deg : ℕ) : EllAdicAlgClosure l)) :
    v (j (HE.tau W g) * (qw w : EllAdicAlgClosure l)) = 1 ↔ v (la (Finsupp.single x 1)) = 1 := by
  have hq : qw w = Nat.card ka ^ x.deg := by
    rw [← (hb.2.2.2.2.2.2.1 x).2]
    exact congrArg (fun s : ValuationSubring K => Nat.card (IsLocalRing.ResidueField s)) hw
  rw [hq, ← h, map_pow]
  exact pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero

theorem exists_units_isUnif₂ {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hb : FunctionFieldBasicProperties ka K) :
    ∃ pi : B.HPlace ka K → Kˣ, ∀ V, B.IsUnif V (pi V : K) := by
  choose t ht using hb.1
  exact ⟨fun V => Units.mk0 (t V) fun h0 => B.Voc_unif_ne_zero V (ht V) (by simp [h0]),
    fun V => by simpa using ht V⟩

theorem rationalOrdinaryPlaceCase_of (hWD : WeilDifferentialExists) (hB : Base) (hA : OrdinaryAtAlmostAllPlaces) (hBo : FunctionalEquationOfRepresentation) (hDeg : DegAll)
    (hFr : FrobEx) (hPs : PsiEx) (hKa : ConstantsMemValuationRing) : RationalOrdinaryPlaceCase := by
  intro l p _ hp hlp v hv ka K _ _ _ _ _ hK E _ _ _ _ _ j W hW x0 hx0 w0 hw0 hord
  have hw0t : w0 ≠ ⊤ := ne_top_of_below_eq hw0 x0.2.2
  by_cases hD : TauEqFourOnGeometricPart p W
  · refine Set.finite_empty.subset ?_
    rintro s ⟨hs, w, hws, hnw⟩
    exact hnw (hDeg l p hp hlp v hv ka K hK E j W hW hD w0 w hw0t
      (ne_top_of_below_eq hws hs) hord)
  · obtain ⟨g, K0, om, hWd⟩ := hWD ka K hK
    obtain ⟨ψ, hψ⟩ := hPs l ka
    have hb := hB ka K hK
    obtain ⟨pi, hpi⟩ := exists_units_isUnif₂ hb
    obtain ⟨la, hla, hfe, hsq⟩ := hBo l p hp hlp ka K hK E j W hW hD g K0 om hWd ψ hψ pi hpi x0 hx0
    have hAo := hA l p hp hlp v hv ka K hK g K0 om hWd ψ hψ pi hpi x0 hx0 la hla hfe
    obtain ⟨g0, hg0⟩ := hFr ka K hK w0 hw0t
    have h1 : v (la (Finsupp.single x0 1)) = 1 :=
      (valuation_tau_mul_eq_one_iff v j W hb la x0 w0 hw0 g0 (hsq x0 w0 hw0 g0 hg0)).1 (hord g0 hg0)
    refine ((hAo.1 h1).image (fun x : B.HPlace ka K => x.1)).subset ?_
    rintro s ⟨hs, w, hws, hnw⟩
    unfold OrdAt at hnw
    push_neg at hnw
    obtain ⟨gg, hgg, hne⟩ := hnw
    let x : B.HPlace ka K := ⟨s, fun c => hKa ka K s c, hs⟩
    refine ⟨x, ?_, rfl⟩
    exact fun h => hne ((valuation_tau_mul_eq_one_iff v j W hb la x w hws gg (hsq x w hws gg hgg)).2 h)

theorem rationalPlaceCase_of (hWD : WeilDifferentialExists) (hB : Base) (hA : OrdinaryAtAlmostAllPlaces) (hBo : FunctionalEquationOfRepresentation) (hFr : FrobEx)
    (hLf : LiftEx) (hPs : PsiEx) : RationalPlaceCase := by
  intro l p _ hp hlp v hv ka K _ _ _ _ _ hK E _ _ _ _ _ j W hW hD x0 hx0
  obtain ⟨g, K0, om, hWd⟩ := hWD ka K hK
  obtain ⟨ψ, hψ⟩ := hPs l ka
  have hb := hB ka K hK
  obtain ⟨pi, hpi⟩ := exists_units_isUnif₂ hb
  obtain ⟨la, hla, hfe, hsq⟩ := hBo l p hp hlp ka K hK E j W hW hD g K0 om hWd ψ hψ pi hpi x0 hx0
  have hAo := hA l p hp hlp v hv ka K hK g K0 om hWd ψ hψ pi hpi x0 hx0 la hla hfe
  obtain ⟨x, hx⟩ := hAo.2
  obtain ⟨w, hw⟩ := hLf K x.1
  have hwt : w ≠ ⊤ := ne_top_of_below_eq hw x.2.2
  obtain ⟨g0, hg0⟩ := hFr ka K hK w hwt
  exact ⟨w, hwt, fun hord =>
    hx ((valuation_tau_mul_eq_one_iff v j W hb la x w hw g0 (hsq x w hw g0 hg0)).1 (hord g0 hg0))⟩

theorem finite_and_exists_nonordinaryPlace (hF : FunctionFieldDivisorFiniteness) (hB : Base) (hWD : WeilDifferentialExists) (h0 : A0L) (h1a : WeylRelationForWhittakerData) (h1b : AllWeylInvariantOnSquarefreeBalls)
    (hS : SvL) (h2 : A2L) (h3 : A3L) (h4 : A4L) (h5 : A5L) (hd1 : DiffSum) (hd2 : DiffChar)
    (hd3 : DiffLin) (hBo : FunctionalEquationOfRepresentation) (hRa : ReductionToRationalOrdinaryPlace) (hRb : ReductionToRationalPlace) (hDeg : DegAll) (hFr : FrobEx)
    (hLf : LiftEx) (hPs : PsiEx) (hKa : ConstantsMemValuationRing) : FiniteNonordinaryOfExistsOrdinary ∧ ExistsNonordinaryPlace := by
  have hA := aOut_of hF hB h0 h1a h1b hS h2 h3 h4 h5 hd1 hd2 hd3
  exact ⟨hRa (rationalOrdinaryPlaceCase_of hWD hB hA hBo hDeg hFr hPs hKa), hRb (rationalPlaceCase_of hWD hB hA hBo hFr hLf hPs)⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
