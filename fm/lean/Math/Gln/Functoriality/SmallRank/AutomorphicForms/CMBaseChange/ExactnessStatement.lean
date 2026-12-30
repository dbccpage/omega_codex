import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FrobeniusReciprocity
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver)
section defs
variable {k K : Fld} [NumberField k] [NumberField K]
def UnramifiedInductionDatum (h : k ≤ K) (b : CF K) (v : AutomorphicTensorProduct.Pl k) : Multiset (Cl (ptV k v)) := ∑ w ∈ ov h v,
  (Ai.Zs (localComponentClass b.f w)).bind fun z => (Finset.range (fd h w)).val.map fun j => ch (nu _ (z + sh v (fd h w) j))
end defs
def ExK (P : ∀ (k K : Fld) [NumberField k] [NumberField K], k ≤ K → Prop) : Prop :=
  ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), P k K h
def CDx : Prop := ExK fun k K _ _ h => Unr k K → ∀ (b : CF K) (S : Finset (AutomorphicTensorProduct.Pl k)), b.f.Unitary →
  (∀ w, und h w ∉ S → (b.f.loc w).Sph) → (∃ φ : CD S (k.relfinrank K * b.rk), ∀ v, φ.D v = UnramifiedInductionDatum h b v) ∧ 0 < k.relfinrank K ∧
  ∀ (A : Isob k) v, v ∉ S → isobaricSupport A v = (UnramifiedInductionDatum h b v).bind supp → (UnrS (UnramifiedInductionDatum h b v) → SphI A v) →
    SphI A v ∧ eulerPolynomial₂ (satI A v) = inducedEulerFactor h {b} v
def InductionLocalFactorsOutside : Prop := ExK fun k K _ _ h => ∀ (b : CF K) (τ : CF k) (T : Cusp K (Fin τ.rk)) (v : AutomorphicTensorProduct.Pl k) (c : AutomorphicTensorProduct.Pl K → ℂ),
  b.f.Unitary → τ.f.Unitary → T.Unitary → (∀ w ∈ ov h v, (b.f.loc w).Sph ∧ NRc h {τ} (oneI k) {cf T τ.2} (oneI K) w (c w)) →
  ∀ PK PdK εK, RankinSelbergTheory.AreFiniteLocalFactors T b.f PK PdK εK → ∀ (P Pd : Cl (ptV k v) → Polynomial ℂ) (ε : Cl (ptV k v) → ℂ → ℂ),
    (∀ a ∈ UnramifiedInductionDatum h b v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.f.loc v) a.out.2 (ψv v) (P a) (Pd a) (ε a)) → ∀ s,
      ((UnramifiedInductionDatum h b v).map fun a => evq v (P a) s).prod = ∏ w ∈ ov h v, evq w (PK w) s ∧
      ((UnramifiedInductionDatum h b v).map fun a => evq v (Pd a) s).prod = ∏ w ∈ ov h v, evq w (PdK w) s ∧
      (∏ w ∈ ov h v, c w ^ b.rk) * ((UnramifiedInductionDatum h b v).map fun a => ε a s).prod = ∏ w ∈ ov h v, εK w s
def InductionGammaFactors : Prop := ExK fun k K _ _ h => ∀ [IsCMField k] (b : CF K) (m : ℕ) (T : Types k (2 * m + 1)) (l : ArithProgressionWeights k)
  (Lf : Cusp k (Fin (2 * m + 1)) → Cusp K (Fin (2 * m + 1))), b.f.Unitary → b.rk < 2 * m + 1 →
  (∀ w, und h w ∈ T.S → fd h w = 1) → (∀ τ, Tw T l τ → (Lf τ).Unitary ∧ ∀ τ', Tw T l τ' → ∀ w, und h w ∈ T.S →
    LocalBaseChangeRelation h {cfT τ} (dualI {cfT τ'}) {cfT (Lf τ)} (dualI {cfT (Lf τ')}) w) →
  ∃ (f : AutomorphicTensorProduct.Pl K → ℤ) (z₀ : AutomorphicTensorProduct.Pl k → ℂ) (γ₀ : AutomorphicTensorProduct.Pl K → ℂ → ℂ),
  ∀ τ z, TwZ T l τ z → ∀ PK PdK εK, RankinSelbergTheory.AreFiniteLocalFactors (Lf τ) b.f PK PdK εK →
  ∃ Δ : AutomorphicTensorProduct.Pl K → ℂ, (∀ w, und h w ∈ T.S1 → Δ w = z (und h w) - z₀ (und h w)) ∧
    (∀ w, cv (und h w) ∈ T.S1 → Δ w = -(z (cv (und h w)) - z₀ (cv (und h w)))) ∧
    ∀ w ∈ T.S.biUnion (ov h), MeromorphicEq (fun t => εK w t * evq w (PK w) t / evq w (PdK w) (1 - t))
      fun t => γ₀ w t * (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * Δ w))
def WeakInductionUnitaryUnique : Prop := ExK fun k K _ _ h => ∀ (B : Isob K) (A : Isob k), Unit B → IsWeakAutomorphicInduction h B A → Unit A
def AIg : Prop := ForallGaloisCMConfigurations fun k L _ _ _ _ g => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K) (R U : Finset (AutomorphicTensorProduct.Pl k)) (b : CF K),
  K ≤ L → (∀ v ∈ R, Split v ∧ cv v ∈ R ∧ SplitIn g.1 v) → Disjoint U R → b.f.Unitary → (∀ w, und h w ∉ R → (b.f.loc w).Sph) →
  ∃ A, Unit A ∧ IsWeakAutomorphicInduction h {b} A ∧ ∀ v ∈ U, SphI A v ∧ eulerPolynomial₂ (satI A v) = inducedEulerFactor h {b} v
def InductionGoodCase : Prop := Good fun _ _ _ _ h R => AIx h R
def BaseChangeGoodCase : Prop := Good fun _ _ _ _ h R => BCx h R
def ForallCMExtensions₂ (P : ∀ (k K : Fld) [NumberField k] [IsCMField k] [NumberField K] [IsCMField K], k ≤ K → Prop) : Prop :=
  TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K), P k K h
def AIa : Prop := ForallCMExtensions₂ fun _ K _ _ _ _ h => ∀ B : Isob K, Unit B → ∃ A, Unit A ∧ IsWeakAutomorphicInduction h B A
def BCa : Prop := ForallCMExtensions₂ fun k _ _ _ _ _ h => ∀ A : Isob k, Unit A → ∃ A', Unit A' ∧ WBC h A A'
structure LocalLanglandsInputs₂ : Prop where
  I : In
  Z : SupercuspidalCorrespondenceExists
  ri : LocalLanglandsCorrespondence.SpanMemReciprocityFamily
  rt : LocalLanglandsCorrespondence.ReciprocityTransport
  ex : LocalLanglandsCorrespondence.ExT
  pre : LocalLanglandsCorrespondence.GlobalFamilyGammaProperty
  spn : LocalLanglandsCorrespondence.GlobalFamilySpans
  tot : LocalLanglandsCorrespondence.GlobalFamilyTotal
def IsInducedFromHeckeCharacter {k : Fld} [NumberField k] (c : UnitaryHeckeCharacterOver k) (T : Isob k) : Prop := IsCMField c.K ∧ Unit T ∧ IsWeakAutomorphicInduction c.le (heckeCharIsobaric c.χ) T
def MonomialBaseChangeExists : Prop := AIa → ForallCMExtensions₂ fun k K _ _ _ _ h => ∀ (c : UnitaryHeckeCharacterOver k) (T : Isob k), IsInducedFromHeckeCharacter c T → ∃ (T' : Isob K) (F' : Multiset (UnitaryHeckeCharacterOver K)),
  WBC h T T' ∧ LocalLanglandsCorrespondence.Real T' (LocalLanglandsCorrespondence.RR F') ∧ ∀ P hP, LocalLanglandsCorrespondence.RR F' P = restrictConjCharacter (PolarisedDeformation.pt K P hP).W 1 (c.R P)
def MonomialSeparatesWeilCharacters : Prop := AIa → TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ v : AutomorphicTensorProduct.Pl k, Split v →
  LocalLanglandsCorrespondence.CharacterInduction.SeparatesCharacters (ptV k v) {τ | ∃ c T, IsInducedFromHeckeCharacter c T ∧ τ = LocalLanglandsCorrespondence.CharacterInduction.wV T v}
def AIs : Prop := ForallCMExtensions₂ fun k K _ _ _ _ h => ∀ (B : Isob K) (A : Isob k) v, Unit B → Unit A → IsWeakAutomorphicInduction h B A → Split v → LocalLanglandsCorrespondence.CharacterInduction.AIv h B A v
def ExA : Prop := ForallCMExtensions₂ fun k K _ _ _ _ h => ∀ (B : Isob K) (A : Isob k), Unit B → Unit A → IsWeakAutomorphicInduction h B A → ExactInductionAtSplit h B A
def WeakBaseChangeExactness : Prop := ForallCMExtensions₂ fun k K _ _ _ _ h => ∀ (A : Isob k) (A' : Isob K), Unit A → Unit A' → WBC h A A' →
  TotallyRealFunctoriality.IsWeilRestriction A A' ∧ ∀ v, ∀ w ∈ ov h v, LocalLanglandsCorrespondence.CharacterInduction.BCw A A' v w
def WeakInductionExactness : Prop := ForallCMExtensions₂ fun k K _ _ _ _ h => ∀ (B : Isob K) (A : Isob k), Unit B → Unit A → IsWeakAutomorphicInduction h B A → TotallyRealFunctoriality.IsWeilInduction h B A
def ExB : Prop := ForallCMExtensions₂ fun k K _ _ _ _ h => ∀ (A : Isob k) (A' : Isob K), Unit A → Unit A' → WBC h A A' → IsExactAtSplitPlaces h A A' ∧
  ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def C5w : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (N : ℕ) (ρ : Gal k →* Mat N ℂ) (L : Fld) [NumberField L] [IsCMField L], GalOver k L →
  (∀ g : Gal k, (g : G) ∈ Gal L → ρ g = 1) → Irred ρ →
  ∃ π : CF k, π.rk = N ∧ LocalLanglandsCorrespondence.Real {π} fun P => restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ)
end CMBaseChange
