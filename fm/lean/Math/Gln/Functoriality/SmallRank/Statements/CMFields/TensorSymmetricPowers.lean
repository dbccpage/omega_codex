import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {k : Fld} [NumberField k]
def ofUnitaryCusp (π : UC k) : CF k := ⟨π.1, π.2.1⟩
def realParameterOfSum (A : Isob k) (w : RP k) : Multiset (SymmetricPowerDeduction.RI × ℝ) := A.bind fun π => π.f.parR w
def coI (A : Isob k) (w : CP k) : Multiset (ℤ × ℂ) := A.bind fun π => π.f.parC w
end
def IsobaricUnitaryDecomposition : Prop := SupercuspidalCorrespondenceExists → ∀ (k : Fld) [NumberField k] (U : Isob k), ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k, TotallyRealAndCMFunctoriality.rank S = rank U ∧
  (AutomorphicTensorProduct.Unit U → TotallyRealAndCMFunctoriality.Unitary S) ∧ (∀ v, (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v = LocalLanglandsCorrespondence.parI (ptV k v) U) ∧ (∀ w, (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re w = realParameterOfSum U w) ∧
  ∀ w, (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).co w = coI U w
def SmallExponentRigidity : Prop := SupercuspidalCorrespondenceExists → (∀ (x : Pt) (φ ψ : WeilDeligneTheory.Par x), SymmetricPowerDeduction.Loc.Small φ → SymmetricPowerDeduction.Loc.Small ψ → sup φ = sup ψ → φ = ψ) ∧
  ∀ (k : Fld) [NumberField k] (π : CF k) (v : AutomorphicTensorProduct.Pl k), π.f.Unitary → SymmetricPowerDeduction.Loc.Small (π.f.par (ptV k v)) ∧
    (TensorProductLocalParameters.TpF π v ↔ IsTemperedParameter₂ (π.f.par (ptV k v))) ∧
    ((∀ a ∈ sup (π.f.par (ptV k v)), a.2 = 0) ↔ ∀ c ∈ supp (localComponentClass π.f v), Ex c 0) ∧
    ((π.f.loc v).Sph → (IsTemperedParameter₂ (π.f.par (ptV k v)) ↔ TensorProductLocalParameters.TpS π v))
def BCN : Prop := ∀ (F : Fld) [NumberField F] (Q : QuadraticTowerSquare F) (B : Finset (AutomorphicTensorProduct.Pl F)) (A : Isob F), IsTotallyRealOrCM₂ F → Q.Spl B →
  (∀ v ∉ B, SphI A v) → ∃ A', WBC Q.le A A' ∧ IsExactAtSplitPlaces Q.le A A' ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A') ∧ rank A' = rank A
def T3F : Prop := ∀ (x : Pt) (X Z B : Isob x.k), IsTotallyRealOrCM₂ x.k → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
  LocalLanglandsCorrespondence.wI x B = LocalLanglandsCorrespondence.wI x X * LocalLanglandsCorrespondence.wI x Z ∧ sup (LocalLanglandsCorrespondence.parI x B) = sup (tenP (LocalLanglandsCorrespondence.parI x X) (LocalLanglandsCorrespondence.parI x Z))
def InfinitesimalCharInSquare : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (Q : QuadraticTowerSquare F) (A : Isob F) (A' : Isob Q.k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  WBC Q.le A A' → ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl Q.le))
def TemperedOfInfinitePlace : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary → (∃ φ, ∀ a ∈ π.f.parameterAtEmbedding φ, a.1 = 0 ∧ a.2.re = 0) → CMBaseChange.IsTemperedAlmostEverywhere₃ {π}
def TemperedEverywhereOfAlmostEverywhere : Prop := ∀ (F : Fld) [NumberField F] (π : UC F), IsTotallyRealOrCM₂ F → TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π → TotallyRealAndCMFunctoriality.Tempered π
def C3T : Prop := ∀ (F : Fld) [NumberField F] (π : UC F), IsTotallyRealOrCM₂ F → π.1.1 ≤ 5 → TotallyRealAndCMFunctoriality.Tempered π
def ReX : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (X Z B : Isob F), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit B → IsWeakTensorProduct₂ X Z B →
  (∀ w, ∀ a ∈ realParameterOfSum X w, a.2 = 0) → ∀ w, realParameterOfSum B w = tenP (l := locR) (realParameterOfSum X w) (realParameterOfSum Z w)
def C4S : Prop := ∀ (F : Fld) [NumberField F] (π : Cusp F (Fin 2)) (j : ℕ), IsTotallyRealOrCM₂ F → π.Unitary → ∃ S : Isob F, AutomorphicTensorProduct.Unit S ∧
  rank S = j + 1 ∧ ∀ᶠ v in cofinite, ∀ a b, sat (π.loc v) = {a, b} → satI S v = TensorProductLocalParameters.hsym a b j
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
section
variable {k K : Fld} [NumberField k] [NumberField K]
def IsWeilRestriction (A : Isob k) (A' : Isob K) : Prop := ∀ P hP,
  LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) A' = restrictConjCharacter (PolarisedDeformation.pt K P hP).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k P hP) A)
def IsWeilInduction (h : k ≤ K) (B : Isob K) (A : Isob k) : Prop := ∀ v, LocalLanglandsCorrespondence.wI (ptV k v) A = ∑ w ∈ ov h v,
  restrictConjCharacter (ptV k v).W (mv (ptV k v) (ptV K w))⁻¹ (induceCharacter (WW k (ptV K w).P) (ptV K w).W (LocalLanglandsCorrespondence.wI (ptV K w) B))
end
def WeakInductionBaseChangeOverBase : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K), Base K →
  (∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ A, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A) ∧ ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A'
def CMExtensionIsobaricStatement : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K) (A : Isob k) (A' : Isob K), Base K →
  AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → (WBC h A A' → IsWeilRestriction A A') ∧ (IsWeakAutomorphicInduction h A' A → IsWeilInduction h A' A)
def trW (x : Pt) {N : ℕ} (ρ : Gal x.k →* Mat N ℂ) : G → ℂ := fun g => if h : g ∈ x.W ∧ g ∈ Gal x.k then (ρ ⟨g, h.2⟩).trace else 0
def C5k : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (N : ℕ) (ρ : Gal k →* Mat N ℂ) (L : Fld) [NumberField L] [IsCMField L], GalOver k L →
  (∀ g : Gal k, (g : G) ∈ Gal L → ρ g = 1) → Irred ρ →
  ∃ π : CF k, π.f.Unitary ∧ π.rk = N ∧ ∀ P hP, LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k P hP) {π} = trW (PolarisedDeformation.pt k P hP) ρ
def ForallTotallyRealOrCMPairs (P : ∀ (F K : Fld) [NumberField F] [NumberField K], F ≤ K → Prop) : Prop :=
  ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyRealOrCM₂ F → IsTotallyRealOrCM₂ K → P F K h
def SqUp : Prop := ForallTotallyRealOrCMPairs fun F K _ _ h => ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ (B : Finset (AutomorphicTensorProduct.Pl F)) (Q : QuadraticTowerSquare F), B₀ ⊆ B → Q.Spl B →
  Pair B Q.χ₁ Q.χ₂ → ∃ Q' : QuadraticTowerSquare K, Q'.k = K ⊔ Q.k ∧ Q.k.relfinrank Q'.k = F.relfinrank K ∧
    ∀ B' : Finset (AutomorphicTensorProduct.Pl K), (∀ w ∈ B', und h w ∈ B) → Q'.Spl B' ∧ Pair B' Q'.χ₁ Q'.χ₂
def WeakInductionRealOrCM : Prop := ForallTotallyRealOrCMPairs fun F K _ _ h => ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ A : Isob F, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A
def WeakBaseChangeRealOrCM : Prop := ForallTotallyRealOrCMPairs fun F K _ _ h => ∀ A : Isob F, AutomorphicTensorProduct.Unit A → ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧ WBC h A A'
def X2 : Prop := ForallTotallyRealOrCMPairs fun F K _ _ h => ∀ (A : Isob F) (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC h A A' → IsWeilRestriction A A') ∧ (IsWeakAutomorphicInduction h A' A → IsWeilInduction h A' A)
def ReInd : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (h : F ≤ K) (B : Isob K) (A : Isob F),
  AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction h B A → ∀ v, realParameterOfSum A v = ∑ w : RP K with w.1.comap (incl h) = v.1, realParameterOfSum B w +
    ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (coI B w)
def ReRes : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (h : F ≤ K) (A : Isob F) (A' : Isob K),
  IsTotallyRealOrCM₂ K → AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
  (∀ (v : RP F) (w : RP K), w.1.comap (incl h) = v.1 → realParameterOfSum A' w = realParameterOfSum A v) ∧
  ∀ (v : RP F) (w : CP K), w.1.comap (incl h) = v.1 → coI A' w = restrictRealParameterToComplex (realParameterOfSum A v)
end TotallyRealFunctoriality
end
end
