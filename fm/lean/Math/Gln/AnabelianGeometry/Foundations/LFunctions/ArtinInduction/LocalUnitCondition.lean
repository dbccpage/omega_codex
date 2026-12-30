import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Reduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def IsTwistedNormPullbackLocal {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
    {H : Subgroup (HE.GK K)} (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) (r : ℕ)
    (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K) (pi : B.HPlace ka K → Kˣ)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)ˣ) (M : Finset (B.HPlace ka K))
    (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) →* (PadicAlgCl l)ˣ) (et : HE.GK K → PadicAlgCl l) : Prop :=
  IsTwistedNormPullback ka' r j pi pi' M M' ch ch' et ∧
    ∀ y ∈ M', ∀ x : B.HPlace ka K, placeLiesOver₃ x y → ∀ a : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, y.1.valuation a = 1 →
      (∀ y' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H), placeLiesOver₃ x y' → y' ≠ y → y'.1.valuation (a - 1) < 1) →
      ∀ X : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H), IsLocU y X → ((X : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)ˣ) y : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) = a →
      ∀ Y : Ide ka K, IsLocU x Y → ((Y : B.HPlace ka K → Kˣ) x : K) = Algebra.norm K a → ch' X = ch Y

def ExistsTwistedNormPullbackLocal : Prop :=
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
    ∃ (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ)
      (a : ℕ), IsTwistedNormPullbackLocal ka' r j pi pi' M M' ch ch' (extendCharByOneGalois N C η) ∧
        ∀ x, ch' x ^ (orderOf ch * l ^ a) = 1

def EpsilonRatioRootOfUnityLocal : Prop :=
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
  ∀ (g' : ℤ) (K0' : B.HDiv ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))
    (om' : (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →ₗ[ka'] ka')
    (ψ' : AddChar ka' (PadicAlgCl l)), FunctionalEquationEnv g' K0' om' ψ' pi' →
  (r : ℤ) * (g' - 1) = (C.index : ℤ) * (g - 1) →
  (∀ x : B.HPlace ka K, {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | placeLiesOver₃ x y}.Finite ∧
    ∑ᶠ (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) (_ : placeLiesOver₃ x y), r * y.deg / x.deg = C.index) →
  ∀ (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ),
    IsTwistedNormPullbackLocal ka' r j pi pi' M M' ch ch' (extendCharByOneGalois N C η) →
    ∃ k : ℕ, 0 < k ∧ (epC g' K0' om' ψ' pi' M' ch' / epC g K0 om ψ pi M ch ^ C.index) ^ k = 1

def SumResidueDegreesEqIndex : Prop :=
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
  ∀ x : B.HPlace ka K, {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | placeLiesOver₃ x y}.Finite ∧
    ∑ᶠ (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) (_ : placeLiesOver₃ x y), r * y.deg / x.deg = C.index

theorem isTwistedNormPullback_trivial {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
    (N : Subgroup (HE.GK K)) [N.Normal] (C : Subgroup (HE.GK K ⧸ N))
    (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) (r : ℕ)
    (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K) (pi : B.HPlace ka K → Kˣ)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ) :
    IsTwistedNormPullback ka' r j pi pi' ∅ ∅ (1 : Ide ka K →* (PadicAlgCl l)ˣ) 1 (extendCharByOneGalois N C 1) := by
  refine ⟨⟨⟨1, one_pos, fun _ => by simp⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ => by simp, fun _ _ _ => by simp [HeckeConductorPlaces], fun x y _ _ => ?_⟩
  have : ∀ g, extendCharByOneGalois N C (1 : C →* (PadicAlgCl l)ˣ) g = 1 := fun g => by
    unfold extendCharByOneGalois; split_ifs <;> simp
  simp [this]

theorem cC_empty_one {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    (g : ℤ) : cC g (∅ : Finset (B.HPlace ka K)) (1 : Ide ka K →* Rˣ) = 2 * g - 2 := by
  simp [cC, HeckeConductorPlaces, fD, B.HDiv.deg]

theorem artinReductionToFixedField_of2 (hFld : FixedFieldIsFunctionField₂) (hEnvP : ArtEnv) (hCh : ExistsTwistedNormPullbackLocal) (hInd : ArtinInductionPowerSumFormula) (hurwitzStatement : UnramifiedHurwitzFormula)
    (hGs : EpsilonRatioRootOfUnityLocal) (hCnt : SumResidueDegreesEqIndex) (hDeg1 : ExistsDivisorDegreeOne) : ArtinReductionToFixedField := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M x0 ch hx0 hx0d hH hT
  obtain ⟨ka', _, _, i, hK', hcard, hfin⟩ := hFld l p hp hlp ka K hEnv.1 N hNo hlN C
  obtain ⟨g', K0', om', ψ', pi', hEnv'⟩ := hEnvP l ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hK'
  obtain ⟨j⟩ := nonempty_algEquiv_closure_fixedField K (preimageSubgroupGalois N C)
  have hpi' := hEnv'.2.2.2
  obtain ⟨M', ch', a, hOK, hord⟩ := hCh l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi'
  have hI := hInd l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi' M' ch' hOK.1
  have hU := hurwitzStatement l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' M' ch' hOK.1
  have hU1 := hurwitzStatement l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC 1 ∅ 1
    ⟨⟨1, one_pos, fun _ => by simp⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
    ka' hK' (l ^ i) hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' ∅ 1 (isTwistedNormPullback_trivial N C ka' _ j pi pi')
  rw [cC_empty_one, cC_empty_one] at hU1
  have hg : ((l ^ i : ℕ) : ℤ) * (g' - 1) = (C.index : ℤ) * (g - 1) := by linarith
  obtain ⟨k, hk0, hk⟩ := hGs l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
    ka' hK' (l ^ i) hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' hg
    (hCnt l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
      ka' hK' (l ^ i) hcard hfin j pi' hpi') M' ch' hOK
  obtain ⟨D1, hD1⟩ := hDeg1 ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hK'
  exact ⟨ka', OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, g', K0', om', ψ', pi', hEnv', M', ch', i, a, hOK.1.1, hcard,
    fun m hm => (hI m hm).1, fun m hm => (hI m hm).2, hU, ⟨k, hk0, hk⟩, hord,
    piE pi' D1, D1, isIdDiv_piE pi' hpi' D1, hD1⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
