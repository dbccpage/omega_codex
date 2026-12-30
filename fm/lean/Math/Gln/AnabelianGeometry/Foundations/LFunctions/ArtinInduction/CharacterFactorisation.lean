import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.LocalUnitCondition
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def localNormCompatible {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
    {H : Subgroup (HE.GK K)} {ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)}
    (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) →* (PadicAlgCl l)ˣ) : Prop :=
  ∀ y ∈ M', ∀ x : B.HPlace ka K, placeLiesOver₃ x y → ∀ a : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, y.1.valuation a = 1 →
    (∀ y' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H), placeLiesOver₃ x y' → y' ≠ y → y'.1.valuation (a - 1) < 1) →
    ∀ X : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H), IsLocU y X → ((X : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)ˣ) y : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) = a →
    ∀ Y : Ide ka K, IsLocU x Y → ((Y : B.HPlace ka K → Kˣ) x : K) = Algebra.norm K a → ch' X = ch Y

def UnramifiedHeckeCharOfGaloisChar : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ), (∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) →
    ∃ chη : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ, IsHecke ∅ chη ∧
      (∀ y, (chη (piE pi' (Finsupp.single y 1)) : PadicAlgCl l) = extendCharByOneGalois N C η (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y))) ∧
      ∀ x, chη x ^ Nat.card C = 1

def ConductorOfNormPullback : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ), (∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) →
  HeckeConductorPlaces M ch = M →
  ∀ (M1 : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch1 : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ),
    IsHecke M1 ch1 → (∀ w, w ∈ M1 ↔ ∃ v ∈ M, placeLiesOver₃ v w) → localNormCompatible M1 ch ch1 →
    ∀ (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))), placeLiesOver₃ x y →
      (y ∈ HeckeConductorPlaces M1 ch1 ↔ x ∈ HeckeConductorPlaces M ch)

def TwistedNormPullbackAtConductor : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ), (∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) →
  HeckeConductorPlaces M ch = M →
    ∃ (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ)
      (a : ℕ), IsTwistedNormPullbackLocal ka' r j pi pi' M M' ch ch' (extendCharByOneGalois N C η) ∧
        ∀ x, ch' x ^ (orderOf ch * l ^ a) = 1

theorem conductor_conductor_eq {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) : HeckeConductorPlaces (HeckeConductorPlaces M ch) ch = HeckeConductorPlaces M ch := by
  unfold HeckeConductorPlaces; rw [Finset.filter_filter]; simp

theorem artinReductionToFixedField_of3 (hFld : FixedFieldIsFunctionField₂) (hEnvP : ArtEnv) (hBC : HeckeCharacterModConductor) (hCh : TwistedNormPullbackAtConductor) (hInd : ArtinInductionPowerSumFormula)
    (hurwitzStatement : UnramifiedHurwitzFormula) (hGs : EpsilonRatioRootOfUnityLocal) (hCnt : SumResidueDegreesEqIndex) (hDeg1 : ExistsDivisorDegreeOne) : ArtinReductionToFixedField := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M x0 ch hx0 hx0d hH0 hT
  have hH : IsHecke (HeckeConductorPlaces M ch) ch := hBC ka K M ch hH0
  have e1 : HeckeConductorPlaces (HeckeConductorPlaces M ch) ch = HeckeConductorPlaces M ch := conductor_conductor_eq M ch
  have ecC : cC g (HeckeConductorPlaces M ch) ch = cC g M ch := by simp only [cC, e1]
  have eep : epC g K0 om ψ pi (HeckeConductorPlaces M ch) ch = epC g K0 om ψ pi M ch := by simp only [epC, e1]
  obtain ⟨ka', _, _, i, hK', hcard, hfin⟩ := hFld l p hp hlp ka K hEnv.1 N hNo hlN C
  obtain ⟨g', K0', om', ψ', pi', hEnv'⟩ := hEnvP l ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hK'
  obtain ⟨j⟩ := nonempty_algEquiv_closure_fixedField K (preimageSubgroupGalois N C)
  have hpi' := hEnv'.2.2.2
  obtain ⟨M', ch', a, hOK, hord⟩ := hCh l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η
    (HeckeConductorPlaces M ch) ch hH ka' hK' (l ^ i) hcard hfin j pi' hpi' e1
  have hI := hInd l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η (HeckeConductorPlaces M ch) ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi' M' ch' hOK.1
  have hU := hurwitzStatement l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η (HeckeConductorPlaces M ch) ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' M' ch' hOK.1
  have hU1 := hurwitzStatement l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC 1 ∅ 1
    ⟨⟨1, one_pos, fun _ => by simp⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
    ka' hK' (l ^ i) hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' ∅ 1 (isTwistedNormPullback_trivial N C ka' _ j pi pi')
  rw [cC_empty_one, cC_empty_one] at hU1
  have hg : ((l ^ i : ℕ) : ℤ) * (g' - 1) = (C.index : ℤ) * (g - 1) := by linarith
  obtain ⟨k, hk0, hk⟩ := hGs l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η (HeckeConductorPlaces M ch) ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' hg
    (hCnt l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η (HeckeConductorPlaces M ch) ch hH
      ka' hK' (l ^ i) hcard hfin j pi' hpi') M' ch' hOK
  obtain ⟨D1, hD1⟩ := hDeg1 ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hK'
  rw [ecC] at hU
  rw [eep] at hk
  exact ⟨ka', OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, g', K0', om', ψ', pi', hEnv', M', ch', i, a, hOK.1.1, hcard,
    fun m hm => by rw [← e1]; exact (hI m hm).1, fun m hm => by rw [← e1]; exact (hI m hm).2,
    hU, ⟨k, hk0, hk⟩, hord, piE pi' D1, D1, isIdDiv_piE pi' hpi' D1, hD1⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
