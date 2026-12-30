import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Conjugates
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Chevalley
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.IntegerRing
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.GelfandKazhdan
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.CasselmanUnramified
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.JacquetModules
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.ScholzeTheorem
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open PolarisedDeformation (Fd Spl Far FieldTower₃ IsUnitaryConjSelfDual clP)
section defs
variable {k K : Fld} [NumberField k] [NumberField K]
def hq (χ : Hecke K) (P : Ideal Zb) : G → ℂ := if hP : P.IsMaximal then chQ (PolarisedDeformation.pt K P hP) (χ.loc _) else 0
structure UnitaryHeckeCharacterOver (k : Fld) where
  K : Fld
  [nf : NumberField K]
  le : k ≤ K
  χ : Hecke K
  u : UH χ
attribute [instance] UnitaryHeckeCharacterOver.nf
def UnitaryHeckeCharacterOver.R (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (g : G) : ℂ := ∑ᶠ t : Gal k ⧸ (Gal c.K).subgroupOf (Gal k),
  hq c.χ ((t.out : G)⁻¹ • P) ((t.out : G)⁻¹ * g * (t.out : G))
def RR (F : Multiset (UnitaryHeckeCharacterOver k)) (P : Ideal Zb) : G → ℂ := (F.map fun c => c.R P).sum
def Real (A : Isob k) (Θ : Ideal Zb → G → ℂ) : Prop := AutomorphicTensorProduct.Unit A ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P →
  ∀ g ∈ (PolarisedDeformation.pt k P hP).W, Θ P g = ((satI A (PolarisedDeformation.pt k P hP).v).map (· ^ (-deg k P g))).sum
def sP (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) : Multiset (Cl (PolarisedDeformation.pt k P hP)) := A.bind fun π => supp (clP π.f P hP)
def Fam (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : Set (SupportCharacterPair (PolarisedDeformation.pt k P hP)) :=
  {p | ∃ (A : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real A (RR F) ∧ p = (sP A P hP, RR F P)}
def IsDegreeOneUnramified (w : AutomorphicTensorProduct.Pl K) : Prop := ∀ Q ∈ ovr {w}, Dec Q ≤ Gal K
end defs
structure TowerComplement (k k₁ L₁ L K' : Fld) (P₁ : Ideal Zb) : Prop where
  fd : Fd k
  t1 : FieldTower₃ k k₁
  t2 : FieldTower₃ k₁ L₁
  t3 : FieldTower₃ L₁ L
  nor : PolarisedDeformation.da.Nor L₁ L
  le : k₁ ≤ K'
  le' : K' ≤ L
  fd' : Fd K'
  sur : ∀ g ∈ Gal k₁, ∃ h ∈ Gal L₁, h⁻¹ * g ∈ Gal K'
  inf : Gal K' ⊓ Gal L₁ ≤ Gal L
  odd : Odd (L₁.relfinrank L)
  one : 1 < L₁.relfinrank L
  max : P₁.IsMaximal
  two : (2 : Zb) ∉ P₁
  spl : Spl k₁ P₁
  dec : AutomorphyLiftingStatement.loc k₁ P₁ ≤ Gal L₁
  nsp : PolarisedDeformation.da.Nsp L₁ L P₁
  unr : ∀ Q : Ideal Zb, Q.IsMaximal → Spl k₁ Q ∨ Ine Q ⊓ Gal k₁ ≤ Gal L
def ForAllHeckeCharacters (Q : ∀ (k : Fld) [NumberField k], UnitaryHeckeCharacterOver k → Prop) : Prop := ∀ (k : Fld) [NumberField k] (c : UnitaryHeckeCharacterOver k), Q k c
def InducedLocalCharSum : Prop := ForAllHeckeCharacters fun k _ c => ∀ P hP, IC (PolarisedDeformation.pt k P hP) (k.relfinrank c.K) (c.R P) ∧
  ∀ (ξ : Hecke c.K) (u : UH (c.χ.mul ξ)), (∀ w, und c.le w = (PolarisedDeformation.pt k P hP).v → w ≠ (PolarisedDeformation.pt c.K P hP).v → ξ.loc w = 1) →
    UnitaryHeckeCharacterOver.R ⟨c.K, c.le, c.χ.mul ξ, u⟩ P + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt c.K P hP).W (hq c.χ P) =
      c.R P + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt c.K P hP).W (hq c.χ P * hq ξ P)
def TateDeligneGammaComparison : Prop := ForAllHeckeCharacters fun k _ c => ∀ P hP, ∃ l : ℂ, l ≠ 0 ∧ ∀ μ : Chr (PolarisedDeformation.pt k P hP), Continuous μ →
  MeromorphicEq (fun s => ∏ w ∈ ov c.le (PolarisedDeformation.pt k P hP).v, gam (BaseChangeAndInduction.ch (lch c.χ w)) (BaseChangeAndInduction.ch (cN c.le w μ)) (ψv w) s)
    fun s => l * gD (PolarisedDeformation.pt k P hP) (psi _) (c.R P * chQ _ μ) s
def InducedEulerFactors : Prop := ForAllHeckeCharacters fun k _ c => ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧ t.card = k.relfinrank c.K ∧
  eulerPolynomial₂ t = ∏ w ∈ ov c.le (PolarisedDeformation.pt k P hP).v, Polynomial.expand ℂ (fd c.le w) (eulerPolynomial₂ (sat (c.χ.cusp.loc w))) ∧
  ∀ g ∈ (PolarisedDeformation.pt k P hP).W, c.R P g = (t.map (· ^ (-deg k P g))).sum
def MackeyRestriction : Prop := ForAllHeckeCharacters fun k _ c => ∀ (k' : Fld) [NumberField k'], k ≤ k' → ∃ F : Multiset (UnitaryHeckeCharacterOver k'),
  ∀ P hP, RR F P = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (c.R P)
def InducedCharClosure : Prop := ForAllHeckeCharacters fun k _ c => (∃ c' : UnitaryHeckeCharacterOver k, ∀ P, c'.R P = dv (c.R P)) ∧
  (∃ c₁ : UnitaryHeckeCharacterOver k, ∀ P hP, c₁.R P = chQ (PolarisedDeformation.pt k P hP) 1) ∧
  ∀ c' : UnitaryHeckeCharacterOver k, ∃ F : Multiset (UnitaryHeckeCharacterOver k), ∀ P, P.IsMaximal → RR F P = c.R P * c'.R P
def GlobalFamilyGammaProperty : Prop := ∀ (k : Fld) [NumberField k] P hP, Pre (psi _) (Fam k P hP)
def GlobalFieldsForExtension : Prop := ∀ (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) (y : Pt), Fd k → Spl k P → (PolarisedDeformation.pt k P hP).IsLocalExtension y →
  ∃ k₁ L₁ L K' P₁, TowerComplement k k₁ L₁ L K' P₁ ∧ Far P P₁ ∧ AutomorphyLiftingStatement.loc K' P = y.D
def ExistsCMBaseField : Prop := ∀ x : Pt, ∃ (k : Fld) (_ : NumberField k) (_ : IsCMField k), Base k ∧ Spl k x.P ∧ AutomorphyLiftingStatement.loc k x.P = x.D
def ChevalleyDegreeOnePlaces : Prop := ∀ (k : Fld) [NumberField k] (S B : Finset (AutomorphicTensorProduct.Pl k)) (n : ℕ), 0 < n → ∃ T : Finset (AutomorphicTensorProduct.Pl k), Disjoint T B ∧
  (∀ t ∈ T, IsDegreeOneUnramified t) ∧ ∀ u : kˣ, (∀ v ∉ S, v.valuation k (u : k) = 1) → (∀ t ∈ T, t.valuation k ((u : k) - 1) < 1) →
    ∃ b : kˣ, (∀ v ∉ S, v.valuation k (b : k) = 1) ∧ u = b ^ n
def Chars : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (T : Finset (AutomorphicTensorProduct.Pl K)) (χ : ∀ w : AutomorphicTensorProduct.Pl K, Chr (ptV K w)),
  (∀ w ∈ T, cv w ∉ T ∧ Continuous (χ w) ∧ IsOfFinOrder (χ w)) →
  (∀ m : (K →+* ℂ) → ℤ, (∀ φ, m (ComplexEmbedding.conjugate φ) = -m φ) → ∃ θ : Hecke K, UH θ ∧ IsUnitaryConjSelfDual θ.cusp ∧
    (∀ φ, θ.cusp.inf φ = {(m φ : ℂ)}) ∧ (∀ w ∈ T, ∀ u : (ptV K w).Kˣ, ‖(u : (ptV K w).K)‖ = 1 → lch θ w u = χ w u) ∧
    ∀ w ∉ T, cv w ∉ T → θ.Unr w ∨ IsDegreeOneUnramified w) ∧
  ∃ ξ : Hecke K, Fin0 ξ ∧ UH ξ ∧ IsUnitaryConjSelfDual ξ.cusp ∧ (∀ w ∈ T, lch ξ w = χ w) ∧ ∀ w ∉ T, cv w ∉ T → ξ.Unr w ∨ IsDegreeOneUnramified w
def ExistsRegularChar : Prop := ∀ x y : Pt, x.IsLocalExtension y → (∀ g ∈ x.D, ∀ h ∈ y.D, g * h * g⁻¹ ∈ y.D) → ∃ χ : Chr y, Continuous χ ∧ IsOfFinOrder χ ∧
  ∀ g ∈ x.D, g ∉ y.D → ∃ h ∈ LocalInertiaGroup y.k y.P, chQ y χ (g⁻¹ * h * g) ≠ chQ y χ h
def HarrisTaylorNonNormalInduction : Prop := ∀ (k k₁ L₁ L K' : Fld) [NumberField k] [NumberField K'] (P₁ : Ideal Zb) (h : k ≤ K') (θ : Hecke K')
  (m : (K' →+* ℂ) → ℤ), TowerComplement k k₁ L₁ L K' P₁ → UH θ → IsUnitaryConjSelfDual θ.cusp → Function.Injective m → (∀ φ, θ.cusp.inf φ = {(m φ : ℂ)}) →
  (∀ Q : Ideal Zb, Q.IsMaximal → Spl k₁ Q ∨ PolarisedDeformation.Sph θ.cusp Q) →
  (∀ g ∈ AutomorphyLiftingStatement.loc L₁ P₁, g ∉ Gal L → ∃ a ∈ Ine P₁ ⊓ Gal L, hq θ P₁ (g⁻¹ * a * g) ≠ hq θ P₁ a) →
  ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h {cf θ.cusp one_pos} A
def GlobalFamilyGenerates : Prop := ∀ (k : Fld) [NumberField k] P hP, Fd k → Spl k P → Gen (Fam k P hP)
def GlobalFamilySpans : Prop := ∀ (k : Fld) [NumberField k] P hP, Fd k → Spl k P → Span (Fam k P hP)
def GlobalFamilyTotal : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] P hP, Base k → Spl k P → Tot (Fam k P hP)
structure GlobalFamilyInputs : Prop where
  gl : In
  inf : InfinitesimalCharacterOfLifts
  h90 : HilbertNinetyBaseFields
  gal : PolarisedDeformation.GaloisRepresentationAtSplitPlace
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def wc (x : Pt) (a : Cl x) : G → ℂ := chP x (rec' x _ a.out.2)
def parI (x : Pt) (A : Isob x.k) : Par x := A.bind fun π => π.f.par x
def wI (x : Pt) (A : Isob x.k) : G → ℂ := chP x (parI x A)
def ReciprocityFamily (x : Pt) : Set (SupportCharacterPair x) := {p | AllCuspidal p.1 ∧ p.2 = (p.1.map (wc x)).sum}
def pullbackFamily₂ {x y : Pt} (e : x.K →+* y.K) (𝓗 : Set (SupportCharacterPair y)) : Set (SupportCharacterPair x) := (fun p => (p.1.map (pull e), p.2)) '' 𝓗
def PairTransport : Prop := ∀ (x y : Pt) (e : x.K →+* y.K) (ψ : AddChar y.K Circle) (𝓗 : Set (SupportCharacterPair y)), x.IsLocalExtension y → x.D = y.D → x.IsExt y e →
  Pre ψ 𝓗 → Span 𝓗 → Tot 𝓗 → ∃ ψ', Pre ψ' (pullbackFamily₂ e 𝓗) ∧ Span (pullbackFamily₂ e 𝓗) ∧ Tot (pullbackFamily₂ e 𝓗)
def SpanMemReciprocityFamily : Prop := SupercuspidalCorrespondenceExists → Loc fun x _ 𝓑 => Span 𝓑 → Tot 𝓑 → ∀ p, Sp 𝓑 p → p ∈ ReciprocityFamily x
def ReciprocityFamilyProperties : Prop := SupercuspidalCorrespondenceExists → ∀ (x : Pt) (ψ : AddChar x.K Circle), GoodPsi x ψ → Pre ψ (ReciprocityFamily x) ∧ Span (ReciprocityFamily x) ∧ Tot (ReciprocityFamily x)
def RecS : Prop := SupercuspidalCorrespondenceExists → ∀ x : Pt, (∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) ψ, 0 < n → GoodPsi x ψ → ρ.Good → Generic ρ ψ →
    chP x (rec' x _ ρ) = ((supp (cl ρ)).map (wc x)).sum) ∧
  ∀ φ φ' : Par x, (chP x φ = chP x φ' ↔ sup φ = sup φ') ∧ chP x (tenP φ φ') = chP x φ * chP x φ' ∧
    chP x (φ + φ') = chP x φ + chP x φ' ∧ IC x (parameterDim φ) (chP x φ)
def ReciprocityTransport : Prop := SupercuspidalCorrespondenceExists → (∀ (x y : Pt) (e : x.K →+* y.K), x.IsLocalExtension y → x.D = y.D → x.IsExt y e → ∀ b, Cu b → wc x (pull e b) = wc y b) ∧
  ∀ (x : Pt) (s : G) hP ho (A : Isob x.k), s ∈ Gal x.k →
    wI ⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩ A = restrictConjCharacter (WW x.k (s • x.P)) s (wI x A)
def FinitePlaceGammaComparison : Prop := ∀ (k : Fld) [NumberField k] (A B A' B' : Isob k),
  (∀ᶠ v in cofinite, tens (satI A v) (satI B v) = tens (satI A' v) (satI B' v)) →
  ∀ v, ∃ c : ℂ, c ≠ 0 ∧ ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A B v χ) fun s => c * isobaricTwistedLocalGamma A' B' v χ s
def T3s : Prop := ∀ (x : Pt) [IsCMField x.k] (X Z B : Isob x.k), Base x.k → PolarisedDeformation.Spl x.k x.P → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
  wI x B = wI x X * wI x Z
def T3 : Prop := ∀ (x : Pt) [IsCMField x.k] (X Z B : Isob x.k), Base x.k → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
  wI x B = wI x X * wI x Z ∧ sup (parI x B) = sup (tenP (parI x X) (parI x Z))
def ExT : Prop := ∀ (x y : Pt) (h : x.IsLocalExtension y) (A : Isob x.k) (A' : Isob y.k), x.D = y.D → IsExactAtSplitPlaces h.1 A A' → wI y A' = wI x A
def CyclicBaseChangeOnSupports : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ d s σ _ C => Base k → ∀ P hP (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → wI (PolarisedDeformation.pt k' P hP) A' = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (wI (PolarisedDeformation.pt k P hP) A)) ∧
  (IsWeakAutomorphicInduction C.le A' A → wI (PolarisedDeformation.pt k P hP) A = if AutomorphyLiftingStatement.loc k P ≤ Gal k' then ∑ j ∈ Finset.range d, wI (PolarisedDeformation.pt k' P hP) (cjI (σ ^ j) A')
    else induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt k' P hP).W (wI (PolarisedDeformation.pt k' P hP) A'))
def CorrespondenceOfGlobalInputs : Prop := GlobalFamilyInputs → SupercuspidalCorrespondenceExists
def TensorBaseChangeOfGlobalInputs : Prop := GlobalFamilyInputs → AutomorphicTensorProduct.T1 → T3 ∧ ExT ∧ CyclicBaseChangeOnSupports
end LocalLanglandsCorrespondence
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.ml
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {k K : Fld} [NumberField k] [NumberField K]

lemma under_smul {P : Ideal Zb} {g : G} (hg : g ∈ Gal K) : (g • P).under (𝓞 K) = P.under (𝓞 K) :=
  (Same.under ⟨g, hg, rfl⟩).symm

lemma loc_tr (χ : Hecke K) {v v' : AutomorphicTensorProduct.Pl K} (e : v = v') : ∃ F : v.adicCompletion K ≃+* v'.adicCompletion K,
    WeilDeligneTheory.F.Ex (RingEquiv.refl K).toRingHom F.toRingHom ∧ (χ.loc v).comp (WeilDeligneTheory.A.un F.symm.toRingHom) = χ.loc v' := by
  subst e
  exact ⟨RingEquiv.refl _, ⟨continuous_id, fun _ => rfl⟩, by ext; simp [WeilDeligneTheory.A.un]⟩

theorem hq_conj_equivariant (χ : Hecke K) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ Gal K) (w : G) :
    hq χ (g • P) (g * w * g⁻¹) = hq χ P w := by
  have hQ : (g • P).IsMaximal := WeilDeligneTheory.max_smul g hP
  have ev : (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt K (g • P) hQ).v :=
    IsDedekindDomain.HeightOneSpectrum.ext (under_smul hg).symm
  obtain ⟨F, hF, hχ⟩ := loc_tr χ ev
  have T : WeilDeligneTheory.A.Tp (PolarisedDeformation.pt K P hP) (PolarisedDeformation.pt K (g • P) hQ) g (RingEquiv.refl K) F :=
    ⟨fun a => (((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg) a a.2).symm, rfl, hF⟩
  have := congrFun (ClassFieldsTheory.X.weilCharacter_transport ClassFieldsTheory.classFieldTheory_of_reciprocity T (χ.loc (PolarisedDeformation.pt K P hP).v)) (g * w * g⁻¹)
  rw [hχ] at this
  rw [hq, hq, dif_pos hQ, dif_pos hP]
  refine this.symm.trans ?_
  by_cases h : g * w * g⁻¹ ∈ (PolarisedDeformation.pt K (g • P) hQ).W
  · rw [restrictConjCharacter_of_mem h]; simp [mul_assoc]
  · rw [restrictConjCharacter_of_not_mem h, chQ, subgroupExtendByZero_of_not_mem]
    intro h'
    exact h ((ClassFieldsTheory.X.mem_weilGroup_transport_iff ClassFieldsTheory.classFieldTheory_of_reciprocity T _).2 (by simpa [mul_assoc] using h'))

lemma reciprocityChar_conj (x : Pt) (μ : x.Kˣ →* ℂˣ) {u : G} (hu : u ∈ x.W) (g : G) : chQ x μ (u⁻¹ * g * u) = chQ x μ g := by
  by_cases hg : g ∈ x.W
  · have h' : u⁻¹ * g * u ∈ x.W := mul_mem (mul_mem (inv_mem hu) hg) hu
    rw [chQ, subgroupExtendByZero_of_mem₂ _ h', subgroupExtendByZero_of_mem₂ _ hg]
    have : (⟨u⁻¹ * g * u, h'⟩ : x.W) = (⟨u, hu⟩ : x.W)⁻¹ * ⟨g, hg⟩ * ⟨u, hu⟩ := rfl
    rw [this, map_mul (weilReciprocityMap x), map_mul (weilReciprocityMap x), map_inv, inv_mul_cancel_comm]
  · have h' : u⁻¹ * g * u ∉ x.W := fun h => hg (by simpa [mul_assoc] using mul_mem (mul_mem hu h) (inv_mem hu))
    rw [chQ, subgroupExtendByZero_of_not_mem _ h', subgroupExtendByZero_of_not_mem _ hg]

lemma ind_eq {x y : Pt} {s : G} (h : WeilDeligneTheory.Ov x y s) {T : Type} [Fintype T] {r : T → G} (hr : Reps (WW x.k y.P) y.W r)
    (μ : y.Kˣ →* ℂˣ) (g : G) : restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (chQ y μ)) g =
      ∑ τ, chQ y μ ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) := by
  by_cases hg : g ∈ x.W
  · rw [restrictConjCharacter_of_mem hg, induceCharacter_eq_sum hr _ (fun u _ hu g => reciprocityChar_conj y μ hu g)
      ((h.memW WeilDeligneTheory.weil).2 (by simpa [mul_assoc] using hg))]
    simp [mul_assoc]
  · rw [restrictConjCharacter_of_not_mem hg, Finset.sum_eq_zero fun τ _ => ?_]
    rw [chQ, subgroupExtendByZero_of_not_mem]
    intro e
    apply hg
    have := (h.memW WeilDeligneTheory.weil).1 (mul_mem (mul_mem (hr.mem τ) (h.leW WeilDeligneTheory.weil e)) (inv_mem (hr.mem τ)))
    simpa [mul_assoc] using this

lemma exists_s (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (hP : P.IsMaximal) (w : AutomorphicTensorProduct.Pl c.K) :
    ∃ s : G, w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v → s ∈ Gal k ∧ (s • P).under (𝓞 c.K) = w.asIdeal := by
  by_cases hw : w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v
  swap; · exact ⟨1, fun h => (hw h).elim⟩
  have hu := BaseChangeAndInduction.mem_placesOver₆.1 hw
  have hQ : (WeilDeligneTheory.ptV c.K w).P.IsMaximal := (WeilDeligneTheory.ptV c.K w).max
  have e2 := PolarisedDeformation.ka.under_place_point c.le _ hQ
  rw [PolarisedDeformation.ka.place_point_of_place, hu] at e2
  have e3 : P.under (𝓞 k) = (WeilDeligneTheory.ptV c.K w).P.under (𝓞 k) := congrArg (·.asIdeal) e2
  have := hP.isPrime; have := hQ.isPrime
  obtain ⟨s, hs, e⟩ := trans_primes k P _ e3
  exact ⟨s, fun _ => ⟨hs, by rw [← e]; exact (WeilDeligneTheory.ptV c.K w).ov⟩⟩

theorem decomp_of (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (hP : P.IsMaximal) (s : AutomorphicTensorProduct.Pl c.K → G)
    (hs : ∀ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v, s w ∈ Gal k ∧ (s w • P).under (𝓞 c.K) = w.asIdeal) :
    c.R P = ∑ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v,
      restrictConjCharacter (PolarisedDeformation.pt k P hP).W (s w)⁻¹ (induceCharacter (WW k (s w • P)) (WW c.K (s w • P)) (hq c.χ (s w • P))) := by
  generalize hV : BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v = V at hs ⊢
  have hW := WeilDeligneTheory.weil
  have hm : ∀ w : V, (s w • P).IsMaximal := fun w => WeilDeligneTheory.max_smul _ hP
  have o : ∀ w : V, WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt c.K (s w • P) (hm w)) (s w) := fun w => ⟨c.le, (hs w w.2).1, rfl⟩
  choose T fT ρ hρ using fun w => (o w).reps hW
  have hD : ∀ (w : V) τ, ρ w τ • (s w • P) = s w • P := fun w τ =>
    mem_Dec.1 (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k (s w • P) (hm w))).2 ((hρ w).mem τ))).1
  have eP : ∀ (w : V) τ, ((s w)⁻¹ * ρ w τ)⁻¹ • P = s w • P := fun w τ => by
    rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_eq_iff, hD]
  have H' : Reps (Gal k) (Gal c.K) fun p : Σ w : V, T w => (s p.1)⁻¹ * ρ p.1 p.2 := by
    refine ⟨fun p => (Gal k).mul_mem (inv_mem (hs p.1 p.1.2).1)
      (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k _ (hm p.1))).2 ((hρ p.1).mem p.2))).2, fun γ hγ => ?_, ?_⟩
    · have hQ' : (γ⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
      have hw0 : (PolarisedDeformation.pt c.K (γ⁻¹ • P) hQ').v ∈ V := hV ▸ BaseChangeAndInduction.mem_placesOver₆.2 (by
        rw [PolarisedDeformation.ka.under_place_point c.le _ hQ']
        exact IsDedekindDomain.HeightOneSpectrum.ext (under_smul (inv_mem hγ)))
      let w : V := ⟨_, hw0⟩
      have e1 : (s w • P).under (𝓞 c.K) = (γ⁻¹ • P).under (𝓞 c.K) := (hs w hw0).2
      have := (hm w).isPrime; have := hQ'.isPrime
      obtain ⟨u, hu, e⟩ := trans_primes c.K _ _ e1
      have hd : s w * γ * u ∈ (PolarisedDeformation.pt k (s w • P) (hm w)).D := Subgroup.mem_inf.2
        ⟨mem_Dec.2 (show (s w * γ * u) • (s w • P) = s w • P by rw [mul_smul, mul_smul, ← e, smul_inv_smul]),
          (Gal k).mul_mem ((Gal k).mul_mem (hs w hw0).1 hγ) (Gal_anti c.le hu)⟩
      obtain ⟨ω, h1, h2⟩ := hW.dense _ c.K inferInstance _ hd
      obtain ⟨τ, hτ⟩ := (hρ w).ex ω h1
      refine ⟨⟨w, τ⟩, ?_⟩
      have hyW : (ρ w τ)⁻¹ * ω ∈ Gal c.K := (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt c.K _ (hm w))).2 hτ)).2
      have := (Gal c.K).mul_mem ((Gal c.K).mul_mem hyW h2) (inv_mem hu)
      simpa [mul_assoc] using this
    · rintro ⟨w, τ⟩ ⟨w', τ'⟩ hx
      have e : s w' • P = (((s w)⁻¹ * ρ w τ)⁻¹ * ((s w')⁻¹ * ρ w' τ'))⁻¹ • (s w • P) := by
        rw [← eP w τ, ← mul_smul, ← eP w' τ']
        congr 1
        group
      have hww : (w : AutomorphicTensorProduct.Pl c.K) = w' := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        rw [← (hs w w.2).2, ← (hs w' w'.2).2, e, under_smul (inv_mem hx)]
      obtain rfl : w = w' := Subtype.ext hww
      obtain rfl := (hρ w).inj τ τ' (by
        rw [(o w).eqW hW]
        refine Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ ((hρ w).mem τ)) ((hρ w).mem τ'), ?_⟩
        show _ ∈ Gal c.K
        simpa [mul_assoc] using hx)
      rfl
  funext g
  obtain ⟨e, -⟩ := H'.equiv (reps_out (Gal k) (Gal c.K))
  have := Fintype.ofEquiv _ e
  rw [UnitaryHeckeCharacterOver.R, finsum_eq_sum_of_fintype, Finset.sum_apply, ← Finset.sum_coe_sort V]
  refine ((reps_out (Gal k) (Gal c.K)).sum_eq H' (fun u => hq c.χ (u⁻¹ • P) (u⁻¹ * g * u))
    (fun a _ u _ hu => ?_)).trans ?_
  · have := hq_conj_equivariant c.χ (WeilDeligneTheory.max_smul a⁻¹ hP) (inv_mem hu) (a⁻¹ * g * a)
    simp only [mul_inv_rev, mul_smul, inv_inv, mul_assoc] at this ⊢
    exact this
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hh : ∀ Q (hQ : Q.IsMaximal), hq c.χ Q = chQ (PolarisedDeformation.pt c.K Q hQ) (c.χ.loc _) := fun Q hQ => by
    rw [hq, dif_pos hQ]
  rw [hh _ (hm w)]
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) (ind_eq (o w) (hρ w) _ g).symm
  show hq c.χ (((s w)⁻¹ * ρ w τ)⁻¹ • P) _ = _
  rw [eP w τ, hh _ (hm w)]
theorem decomp (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (hP : P.IsMaximal) : ∃ s : AutomorphicTensorProduct.Pl c.K → G,
    (∀ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v, s w ∈ Gal k ∧ (s w • P).under (𝓞 c.K) = w.asIdeal) ∧
    c.R P = ∑ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v,
      restrictConjCharacter (PolarisedDeformation.pt k P hP).W (s w)⁻¹ (induceCharacter (WW k (s w • P)) (WW c.K (s w • P)) (hq c.χ (s w • P))) := by
  choose s hs using exists_s c P hP
  exact ⟨s, hs, decomp_of c P hP s hs⟩
end LocalLanglandsCorrespondence.ml
end
end
section
open NumberField
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem good_all (hP : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal) (hX : ExistsCMBaseField) (hr : TrG)
    (hF : ∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → PolarisedDeformation.Fd K) (x : Pt) : Good x := by
  obtain ⟨k, nf, cm, b, s, e⟩ := hX x
  have g : Good (PolarisedDeformation.pt k x.P x.max) := ⟨_, _, hP k x.P x.max, hS k x.P x.max (hF k b) s, hT k x.P x.max b s⟩
  have := x.fd
  have : FiniteDimensional ℚ k := nf.to_finiteDimensional
  have fd : FiniteDimensional ℚ (x.k ⊔ k : Fld) := IntermediateField.finiteDimensional_sup _ _
  let z : Pt := ptP (x.k ⊔ k) fd x.P x.max
  have hz : z.D = x.D := by
    refine le_antisymm (fun g hg => ⟨hg.1, Gal_anti le_sup_left hg.2⟩) fun g hg => ⟨hg.1, ?_⟩
    have h2 : g ∈ AutomorphyLiftingStatement.loc k x.P := e ▸ hg
    exact (Gal_sup x.k k).ge ⟨hg.2, h2.2⟩
  have l1 : x.IsLocalExtension z := ⟨le_sup_left, rfl⟩
  have l2 : (PolarisedDeformation.pt k x.P x.max).IsLocalExtension z := ⟨le_sup_right, rfl⟩
  exact (hr x z l1 hz.symm).2 ((hr _ z l2 (e.trans hz.symm)).1 g)
theorem supercuspidalCorrespondenceExists_of_good (A : Asm) (h : ∀ x, Good x) : SupercuspidalCorrespondenceExists := fun x =>
  let ⟨ψ, B, p, s, t⟩ := h x; (A x ψ B p s t).imp fun _ a => a.1
end LocalLanglandsCorrespondence
end
end
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions
noncomputable section
namespace LocalLanglandsCorrespondence.ch

instance nfBot : NumberField (⊥ : Fld) := nf ⊥

lemma galBot (g : G) : g ∈ Gal ⊥ := mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  simp

lemma exists_t1 (hC : Chebotarev) {k N : Fld} [NumberField k] [FiniteDimensional ℚ N] (hN : k ≤ N)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (y : Qb) :
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ Q) ∧ Dec Q ≤ Gal N ∧
      (y ∉ N → ∃ φ ∈ Dec Q ⊓ Gal k, φ y ≠ y) := by
  have := fd_adjoin y
  obtain ⟨N', hf, hle, hn⟩ := exists_normal (N ⊔ IntermediateField.adjoin ℚ {y})
  obtain ⟨g, hg, hgy⟩ : ∃ g ∈ Gal N, y ∉ N → g y ≠ y := by
    by_cases h : y ∈ N
    · exact ⟨1, one_mem _, fun h' => (h' h).elim⟩
    · by_contra! hc
      exact h (mem_of_fixed fun g hg => (hc g hg).2)
  have h1 : N ≤ N' := le_sup_left.trans hle
  obtain ⟨Q, hQ, hQB, hI, φ, hφ, hφg⟩ := hC ⊥ N' hf ⟨bot_le, fun g _ h hh => hn g h hh⟩ g
    (Gal_anti bot_le hg) B hB
  have hφN : φ ∈ Gal N := by
    simpa using mul_mem hg (inv_mem (Gal_anti h1 hφg))
  have hDN : Dec Q ≤ Gal N := fun d hd => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := cyc N' bot_le hφ (galBot d) hd
    exact mul_mem (mul_mem (pow_mem hφN j) (Gal_anti h1 (hI hi))) (Gal_anti h1 hn)
  refine ⟨Q, hQ, hQB, hDN, fun hy => ⟨φ, ⟨frob_Dec hφ, Gal_anti hN hφN⟩, fun e => hgy hy ?_⟩⟩
  have := mem_Gal_adjoin.1 (Gal_anti (le_sup_right.trans hle) hφg)
  rw [← e]; conv_rhs => rw [← this, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
  rw [e]

lemma Dec_smul (σ : G) (Q : Ideal Zb) {d : G} (hd : d ∈ Dec (σ • Q)) : σ⁻¹ * d * σ ∈ Dec Q := by
  rw [mem_Dec] at hd ⊢
  rw [mul_smul, mul_smul, hd, inv_smul_smul]

lemma deg1_of {k : Fld} [NumberField k] (Q : Ideal Zb) [Q.IsMaximal] (h : Dec Q ≤ Gal k) :
    IsDegreeOneUnramified (placeUnderMaximalIdeal₃ k Q) := by
  rintro Q' ⟨hQ', v, hv, e⟩
  rw [Set.mem_singleton_iff] at hv; subst hv
  obtain ⟨σ, hσ, rfl⟩ := trans_primes k Q Q' e.symm
  intro d hd
  have := h (Dec_smul σ Q hd)
  simpa [mul_assoc] using mul_mem (mul_mem hσ this) (inv_mem hσ)
end LocalLanglandsCorrespondence.ch
end
end
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions
noncomputable section
namespace LocalLanglandsCorrespondence.ch
open WeilDeligneTheory.B

lemma exists_T1 (hC : Chebotarev) (k : Fld) [NumberField k] (S B : Finset (HeightOneSpectrum (𝓞 k)))
    {m : ℕ} (hm : 0 < m) {ζ : Qb} (hζ : IsPrimitiveRoot ζ m) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ (∀ t ∈ T, IsDegreeOneUnramified t) ∧
      ∀ u : kˣ, (∀ v ∉ S, (m : ℤ) ∣ ord v u) →
      (∀ t ∈ T, ∃ c : k, t.valuation k (c ^ m / u - 1) < 1) →
      ∃ y : Qb, y ^ m = ((u : k) : Qb) ∧ ∀ h ∈ Gal k, h ζ = ζ → h y = y := by
  have := fd_adjoin ζ
  obtain ⟨B', hB, -, hB'⟩ := exists_B B hm.ne'
  obtain ⟨U, hU⟩ := vFinite k m hm S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hm
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t1 hC
    (le_sup_left : k ≤ k ⊔ IntermediateField.adjoin ℚ {ζ}) B' hB (y u)
  refine ⟨U.image fun u => placeUnderMaximalIdeal₃ k (Q u), Finset.disjoint_left.2 fun v hv => ?_, fun t ht => ?_,
    fun u hu hT => ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    exact (hB' _ (hQB u)).1
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ht
    exact deg1_of (Q u) fun d hd => Gal_anti le_sup_left (hQs u hd)
  obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
  have hyN : y u₀ ∈ k ⊔ IntermediateField.adjoin ℚ {ζ} := by
    by_contra hc
    obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
    obtain ⟨c, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
    refine hne (root_fixed_of_approximation₂ (hB' _ (hQB u₀)).2 u₀ (c := c / b) ?_ (hy u₀) hφ.2 hφ.1
      fun e he => NumberField.RingOfIntegers.ext ?_)
    · rw [div_pow, div_div, mul_comm]; simpa using hz
    · exact fix_mu' hm hζ (mem_Gal_adjoin.1 (Gal_anti le_sup_right (hQs u₀ hφ.1)))
        (congrArg (fun x : Zb => (x : Qb)) he)
  refine ⟨y u₀ * ((b : k) : Qb), by rw [mul_pow, hy]; simp, fun h hh e => ?_⟩
  rw [map_mul, mem_Gal.1 hh _ (b : k).2,
    mem_Gal.1 (show h ∈ Gal _ by rw [Gal_sup]; exact ⟨hh, mem_Gal_adjoin.2 e⟩) _ hyN]
end LocalLanglandsCorrespondence.ch
end
end
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions
noncomputable section
namespace LocalLanglandsCorrespondence.ch
open WeilDeligneTheory.B

theorem chevalleyDegreeOnePlaces_of_chebotarev (hC : Chebotarev) : ChevalleyDegreeOnePlaces := by
  intro k _ S B n hn
  let W := NumberField.Units.torsionOrder k
  have hW : W ≠ 0 := NumberField.Units.torsionOrder_ne_zero k
  obtain ⟨B', hB, -, hB'⟩ := exists_B B hW
  obtain ⟨Q, hQ, hQB, hQD, -⟩ := exists_t1 hC (le_refl k) B' hB 0
  obtain ⟨e, he, hE⟩ := unit_pow (placeUnderMaximalIdeal₃ k Q)
  have hm : 0 < n * e * W := by positivity
  have : NeZero (n * e * W) := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (n * e * W)
  obtain ⟨T, h1, hT1, h2⟩ := exists_T1 hC k S B hm hζ
  refine ⟨insert (placeUnderMaximalIdeal₃ k Q) T, Finset.disjoint_insert_left.2 ⟨(hB' Q hQB).1, h1⟩,
    fun t ht => ?_, fun u hu hT => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact deg1_of Q hQD
    · exact hT1 t ht
  obtain ⟨y, hy, hf⟩ := h2 u (fun v hv => by simp [ord, hu v hv]) fun t ht =>
    ⟨1, by simpa using v_inv (hT t (Finset.mem_insert_of_mem ht))⟩
  obtain ⟨d, j, ej, hj, w, hw⟩ := sah_lemma_cyclotomic hm hζ u hy hf
  have hd : d ≠ 0 := by rintro rfl; omega
  have : NeZero d := ⟨hd⟩
  have hp : IsPrimitiveRoot (⟨ζ ^ j, hj⟩ : k) d :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap k Qb) (hζ.pow hm (by rw [ej, mul_comm]))
      (algebraMap k Qb).injective
  obtain ⟨s, hs⟩ : d ∣ W := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hp
  have h3 : u ^ W = ((w ^ s) ^ (e * n)) ^ W := by
    conv_lhs => rw [hs, pow_mul, hw]
    simp only [← pow_mul]; congr 1; ring
  generalize w ^ s = x at h3
  have h0 := hT _ (Finset.mem_insert_self _ _)
  have hv : ∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (u : k) = 1 → v.valuation k (x : k) = 1 :=
    fun v h => by
      have := congrArg (fun z : kˣ => v.valuation k (z : k)) h3
      simp only [Units.val_pow_eq_pow_val, map_pow, h, one_pow, ← pow_mul] at this
      exact (pow_eq_one_iff_left (by positivity)).1 this.symm
  have h4 : (u : k) * ((x : k) ^ e) ⁻¹ ^ n = 1 :=
    v_root (v_mul h0 (v_pow (v_inv (hE _ (hv _ (v_one h0)))) n)) (n := W)
      (by simpa using ((placeUnderMaximalIdeal₃ k Q).valuation_eq_one_iff_notMem (K := k) (r := (W : 𝓞 k))).2
            fun h => (hB' Q hQB).2 ((nat_mem_under k Q W).1 h))
      (by
        have := congrArg (fun z : kˣ => (z : k)) h3
        simp only [Units.val_pow_eq_pow_val] at this
        rw [mul_pow, this, inv_pow, ← pow_mul (x : k) e n, ← mul_pow, mul_inv_cancel₀ (by simp), one_pow])
  refine ⟨x ^ e, fun v h => by simp [hv v (hu v h)], Units.ext ?_⟩
  rw [inv_pow, mul_inv_eq_one₀ (by simp)] at h4
  simpa using h4
end LocalLanglandsCorrespondence.ch

namespace LocalLanglandsCorrespondence
theorem chevalleyDegreeOnePlaces_holds : ChevalleyDegreeOnePlaces := ch.chevalleyDegreeOnePlaces_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)
end LocalLanglandsCorrespondence
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ch
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] [IsCMField K]

theorem mapPlace_complexConj (w : Pl K) : plE (cc0 K) w = AutomorphicTensorProduct.cv w :=
  HeightOneSpectrum.ext (Ideal.ext fun a => by rw [AutomorphicTensorProduct.conjPlace_asIdeal_eq_comap, Ideal.mem_comap]; exact over_placeTransport _ w a)

theorem mapPlace_complexConj_complexConj (w : Pl K) : plE (cc0 K) (plE (cc0 K) w) = w := by rw [mapPlace_complexConj, mapPlace_complexConj, AutomorphicTensorProduct.conjPlace_conjPlace₂]

end LocalLanglandsCorrespondence.ch
namespace LocalLanglandsCorrespondence.ch
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
theorem exists_th (v₀ : Pl K) (T : Finset (Pl K)) (χ : ∀ w : Pl K, (Fv K w)ˣ →* ℂˣ)
    (hc : ∀ w ∈ T, Continuous (χ w)) (a : CP K → ℤ)
    (hinv : ∀ w, plE (cc0 K) (plE (cc0 K) w) = w) :
    ∃ ψ : Hecke K, (∀ x, ψ.χ (cjI (cc0 K) x) = (ψ.χ x)⁻¹) ∧
      (∀ y, ψ.χ (y, 1) = ∏ w, (y.2 w / uC (y.2 w)) ^ a w) ∧
      ∀ v (y : (Fv K v)ˣ), v ≠ v₀ → plE (cc0 K) v ≠ v₀ → plE (cc0 K) v ∉ T → ‖(y : Fv K v)‖ = 1 →
        ψ.loc v y = if v ∈ T then χ v y else 1 := by
  have hF := finite_principalIdele_mem_compact (K := K) (((Set.toFinite Set.univ).isCompact.prod
    (isCompact_univ_pi fun _ => log_cpt 0)).prod isCompact_UO)
  obtain ⟨ε, h1, h0⟩ := (((eventually_all_finite hF (l := 𝓝[>] (0 : ℝ))
      (p := fun b ε => b ≠ 1 → ε < ‖toV v₀ b.val - 1‖)).2 fun b _ => by
    by_cases e : b = 1
    · simp [e]
    · refine ((gt_mem_nhds (norm_pos_iff.2 fun h => e (Units.ext ?_))).filter_mono nhdsWithin_le_nhds).mono
        fun _ h _ => h
      exact (toV v₀).injective ((sub_eq_zero.1 h).trans (map_one _).symm)).and self_mem_nhdsWithin).exists
  let f : IdeleGroup₃ K →* IdeleGroup₃ K := MonoidHom.id _ / ideleConjHom (cc0 K)
  have hf : ∀ x, f x = x / cjI (cc0 K) x := fun _ => rfl
  let c : IdeleGroup₃ K →* ℂˣ := MonoidHom.mk'
    (fun x => (∏ t ∈ T, χ t (Units.map (ev t).toMonoidHom x.2)) * ∏ w, x.1.2 w ^ a w) fun x y => by
      simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]
      exact mul_mul_mul_comm _ _ _ _
  let U := (Uf v₀ h0).comap (MonoidHom.snd ((RP K → ℝˣ) × (CP K → ℂˣ)) _)
  obtain ⟨χ', c1, c2, c3⟩ := extend_char U (f.comp (principalIdele₂ K)).range ((isOpen_Uf v₀ h0).preimage continuous_snd)
    (c.comp U.subtype) (by
      refine Continuous.mul (continuous_finsetProd _ fun t ht => (hc t ht).comp
        (((Continuous.units_map _ (ev_cont t)).comp continuous_snd).comp continuous_subtype_val))
        (continuous_finsetProd _ fun w _ => by fun_prop)) (by
      rintro ⟨u, hu⟩ ⟨q, rfl⟩
      have e : f.comp (principalIdele₂ K) q = principalIdele₂ K (q / Units.map (cc0 K).toMonoidHom q) := by
        rw [map_div, ← ideleConj_principal]; rfl
      by_cases e1 : q / Units.map (cc0 K).toMonoidHom q = 1
      · show c (f.comp (principalIdele₂ K) q) = 1
        rw [e, e1, map_one, map_one]
      refine absurd (h1 _ ⟨⟨trivial, fun w _ => ?_⟩, e ▸ hu.1⟩ e1) (not_lt.2 (le_of_lt (e ▸ hu).2))
      rw [← e]
      show |Real.log ‖((principalIdele₂ K q).1.2 w / (cjI (cc0 K) (principalIdele₂ K q)).1.2 w).val‖| ≤ 0
      simp [ideleConj_complexConj_complex, unitsConj_val])
  refine ⟨⟨χ'.comp f, c1.comp (continuous_id.div' (continuous_ideleConj _)), fun q => c2 _ ⟨q, rfl⟩⟩, fun x => ?_,
    fun y => ?_, fun v y hv hv' hT hy => ?_⟩
  · show χ' (f _) = (χ' (f _))⁻¹
    rw [← map_inv, hf, hf, inv_div]
    congr 2
    conv_rhs => rw [← ideleConj_symm_ideleConj (cc0 K) x, complexConj_symm]
  · have : (f (y, 1)).2 = 1 := by
      show 1 / Units.map _ 1 = 1
      simp
    refine (c3 ⟨f (y, 1), show (f (y, 1)).2 ∈ Uf v₀ h0 by rw [this]; exact one_mem _⟩).trans ?_
    show (∏ t ∈ T, χ t (Units.map (ev t).toMonoidHom (f (y, 1)).2)) * ∏ w, (f (y, 1)).1.2 w ^ a w = _
    rw [this]
    simp only [map_one, Finset.prod_const_one, one_mul]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← ideleConj_complexConj_complex (y, 1)]; rfl
  · have n : ∀ w ≠ v, ev w (localIdeleEmbedding₂ v y).2.val = 1 := fun w h => ev_update_ne h 1 _
    have nJ : ∀ w, ‖ev w (localIdeleEmbedding₂ v y).2.val‖ = 1 := fun w => by
      by_cases h : w = v
      · subst h; rw [show ev w (localIdeleEmbedding₂ w y).2.val = y.val from ev_update_self w 1 _]; exact hy
      · rw [n w h]; simp
    have m : ∀ w, ev w (f (localIdeleEmbedding₂ v y)).2.val * ev w (cjI (cc0 K) (localIdeleEmbedding₂ v y)).2.val = ev w (localIdeleEmbedding₂ v y).2.val := fun w => by
      rw [← map_mul, ← Units.val_mul, ← Prod.snd_mul, hf, div_mul_cancel]
    have fe : ∀ w, plE (cc0 K) w ≠ v → ev w (f (localIdeleEmbedding₂ v y)).2.val = ev w (localIdeleEmbedding₂ v y).2.val := fun w h => by
      have := m w
      rwa [show ev w (cjI (cc0 K) (localIdeleEmbedding₂ v y)).2.val = 1 from
        (congrArg (completionTransportEquiv (cc0 K) w) (n _ h)).trans (map_one _), mul_one] at this
    have pv : plE (cc0 K) v₀ ≠ v := fun e => hv' (by rw [← e, hinv])
    rw [Hecke.loc_apply]
    refine (c3 ⟨f (localIdeleEmbedding₂ v y), mem_integralFiniteAdeleUnits_iff.2 fun w => ?_, ?_⟩).trans ?_
    · have := congrArg (fun z => ‖z‖) (m w)
      rwa [norm_mul, norm_eval_ideleConj, nJ, nJ, mul_one] at this
    · show ‖ev v₀ (f (localIdeleEmbedding₂ v y)).2.val - 1‖ < ε
      rw [fe v₀ pv, n v₀ hv.symm]; simpa using h0
    show (∏ t ∈ T, χ t (Units.map (ev t).toMonoidHom (f (localIdeleEmbedding₂ v y)).2)) * ∏ w, (f (localIdeleEmbedding₂ v y)).1.2 w ^ a w = _
    have hinf : ∏ w, (f (localIdeleEmbedding₂ v y)).1.2 w ^ a w = 1 := Finset.prod_eq_one fun w _ => by
      show ((localIdeleEmbedding₂ v y).1.2 w / (cjI (cc0 K) (localIdeleEmbedding₂ v y)).1.2 w) ^ a w = 1
      simp [ideleConj_complexConj_complex, localIdeleEmbedding₂]
    have ht : ∀ t ∈ T, Units.map (ev t).toMonoidHom (f (localIdeleEmbedding₂ v y)).2 =
        Units.map (ev t).toMonoidHom (localIdeleEmbedding₂ v y).2 := fun t ht =>
      Units.ext (fe t fun e => hT (by rw [← e, hinv]; exact ht))
    rw [hinf, mul_one, Finset.prod_congr rfl fun t ht' => congrArg (χ t) (ht t ht')]
    split_ifs with hvT
    · rw [Finset.prod_eq_single_of_mem v hvT fun t _ hne => by
        rw [show Units.map (ev t).toMonoidHom (localIdeleEmbedding₂ v y).2 = 1 from Units.ext (n t hne), map_one]]
      congr 1; exact Units.ext (ev_update_self v 1 _)
    · exact Finset.prod_eq_one fun t ht => by
        rw [show Units.map (ev t).toMonoidHom (localIdeleEmbedding₂ v y).2 = 1 from
          Units.ext (n t fun e => hvT (e ▸ ht)), map_one]
end LocalLanglandsCorrespondence.ch
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ch
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.B WeilDeligneTheory.F
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] [IsCMField K]

omit [IsCMField K] in
theorem n1 {v : Pl K} (x : Fv K v) : ‖x‖ = 1 ↔ Valued.v x = 1 := by
  constructor
  · intro h
    exact le_antisymm (Valued.toNormedField.norm_le_one_iff.1 h.le)
      (not_lt.1 fun h' => (Valued.toNormedField.norm_lt_one_iff.2 h').ne h)
  · intro h
    exact le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h.le)
      (not_lt.1 fun h' => (Valued.toNormedField.norm_lt_one_iff.1 h').ne h)

theorem ker_open {A : Type} [Group A] [TopologicalSpace A] (φ : A →* ℂˣ) (hφ : Continuous φ) {N : ℕ}
    (hN : 0 < N) (h : ∀ a, φ a ^ N = 1) : IsOpen {a | φ a = 1} := by
  have : NeZero N := ⟨hN.ne'⟩
  have hF : ({z : ℂˣ | z ^ N = 1 ∧ z ≠ 1} : Set ℂˣ).Finite :=
    have h0 : Finite (rootsOfUnity N ℂ) := inferInstance
    (Set.finite_coe_iff.1 h0 : (rootsOfUnity N ℂ : Set ℂˣ).Finite).subset fun z hz => (mem_rootsOfUnity N z).2 hz.1
  convert hF.isClosed.isOpen_compl.preimage hφ using 1
  ext a; simp [h a]
end LocalLanglandsCorrespondence.ch
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ch
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.B WeilDeligneTheory.F
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] [IsCMField K]

theorem exists_xi (S T T' : Finset (Pl K)) (hTS : T ⊆ S) (hS : ∀ w ∈ S, plE (cc0 K) w ∈ S)
    (hd : Disjoint T' S) (χ : ∀ w : Pl K, (Fv K w)ˣ →* ℂˣ) (hc : ∀ w ∈ T, Continuous (χ w))
    {N : ℕ} (hN : 0 < N) (ho : ∀ w ∈ T, ∀ y, χ w y ^ N = 1)
    (hinv : ∀ w, plE (cc0 K) (plE (cc0 K) w) = w)
    (hk : ∀ r : Kˣ, (∀ v ∉ S, v.valuation K (r : K) = 1) → (∀ t ∈ T', t.valuation K ((r : K) - 1) < 1) →
      ∏ t ∈ T, χ t (Units.map (algebraMap K (Fv K t)).toMonoidHom r) = 1) :
    ∃ ψ : Hecke K, (∀ x, ψ.χ (cjI (cc0 K) x) = (ψ.χ x)⁻¹) ∧ (∀ y, ψ.χ (y, 1) = 1) ∧
      (∃ M, 0 < M ∧ ∀ x, ψ.χ x ^ M = 1) ∧
      (∀ v (y : (Fv K v)ˣ), v ∈ T → plE (cc0 K) v ∉ T → ψ.loc v y = χ v y) ∧
      ∀ v (y : (Fv K v)ˣ), v ∉ S → v ∉ T' → plE (cc0 K) v ∉ T' → ‖(y : Fv K v)‖ = 1 → ψ.loc v y = 1 := by
  let f : IdeleGroup₃ K →* IdeleGroup₃ K := MonoidHom.id _ / ideleConjHom (cc0 K)
  have hf : ∀ x, f x = x / cjI (cc0 K) x := fun _ => rfl
  have fcont : Continuous f := continuous_id.div' (continuous_ideleConj _)
  have m : ∀ x w, ev w (f x).2.val * completionTransportEquiv (cc0 K) w (ev (plE (cc0 K) w) x.2.val) = ev w x.2.val :=
    fun x w => by
      show ev w (f x).2.val * ev w (cjI (cc0 K) x).2.val = _
      rw [← map_mul, ← Units.val_mul, ← Prod.snd_mul, hf, div_mul_cancel]
  have hfu : ∀ x : IdeleGroup₃ K, (∀ v, ‖ev v x.2.val‖ = 1) → ∀ v, ‖ev v (f x).2.val‖ = 1 := fun x h v => by
    have := congrArg (fun z => ‖z‖) (m x v)
    rwa [norm_mul, norm_completionTransportEquiv, h, h, mul_one] at this
  let c : IdeleGroup₃ K →* ℂˣ := MonoidHom.mk' (fun x => ∏ t ∈ T, χ t (evI t x)) fun x y => by
    simp only [map_mul, Finset.prod_mul_distrib]
  have ccont : Continuous c := continuous_finsetProd _ fun t ht => (hc t ht).comp (continuous_ideleComponent₄ t)
  have cN : ∀ x, c x ^ N = 1 := fun x => by
    show (∏ t ∈ T, χ t (evI t x)) ^ N = 1
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun t ht => ho t ht _
  let U : Subgroup (IdeleGroup₃ K) := IdelesUnitOutside₂ (S : Set (Pl K)) ⊓ ⨅ t, ⨅ _ : t ∈ T', (U1 t).comap (evI t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (S : Set _) ∧ ∀ t ∈ T', evI t a ∈ U1 t := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  have hUo : IsOpen (U : Set (IdeleGroup₃ K)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have : ∀ᶠ a : IdeleGroup₃ K in 𝓝 1, ∀ v ∈ T', evI v a ∈ U1 v := (eventually_all_finset T').2 fun v _ =>
      ((open_U1 v).preimage (continuous_ideleComponent₄ v)).mem_nhds (by simp)
    filter_upwards [this, (isOpen_idelesUnitOutside (S : Set (Pl K))).mem_nhds (one_mem _)] with a h1 h2
    exact (mU a).2 ⟨h2, h1⟩
  obtain ⟨χ', c1, c2, c3⟩ := extend_char U (f.comp (principalIdele₂ K)).range hUo (c.comp U.subtype)
      (ccont.comp continuous_subtype_val) (by
    rintro ⟨u, hu⟩ ⟨q, rfl⟩
    have e : f.comp (principalIdele₂ K) q = principalIdele₂ K (q / Units.map (cc0 K).toMonoidHom q) := by
      rw [map_div, ← ideleConj_principal]; rfl
    have e' : f.comp (principalIdele₂ K) q = principalIdele₄ K (q / Units.map (cc0 K).toMonoidHom q) := e
    obtain ⟨h1, h2⟩ := (mU _).1 hu
    change f.comp (principalIdele₂ K) q ∈ IdelesUnitOutside₂ _ at h1
    change ∀ t ∈ T', evI t (f.comp (principalIdele₂ K) q) ∈ U1 t at h2
    rw [e'] at h1 h2
    show c (f.comp (principalIdele₂ K) q) = 1
    rw [e']
    refine (Finset.prod_congr rfl fun t _ => by rw [ideleComponent_principalIdele₂]).trans (hk _ (fun v hv => ?_) fun t ht => ?_)
    · exact (val_alg v _).symm.trans (mem_idelesUnitOutside₂.1 h1 v hv)
    · rw [← val_alg, map_sub, map_one]; have := h2 t ht; rw [ideleComponent_principalIdele₂] at this; exact this)
  have ev1 : ∀ x : IdeleGroup₃ K, ∀ v, ev v x.2.val = 1 → evI v x = 1 := fun x v h => Units.ext h
  have inU : ∀ x : IdeleGroup₃ K, (∀ v ∉ S, ‖ev v (f x).2.val‖ = 1) → (∀ t ∈ T', ev t (f x).2.val = 1) → f x ∈ U :=
    fun x h1 h2 => (mU _).2 ⟨mem_idelesUnitOutside₂.2 fun v hv => (n1 _).1 (h1 v hv), fun t ht => by
      rw [ev1 _ t (h2 t ht)]; exact one_mem _⟩
  have cval : ∀ x (h : f x ∈ U), χ' (f x) = ∏ t ∈ T, χ t (evI t (f x)) := fun x h => c3 ⟨f x, h⟩
  refine ⟨⟨χ'.comp f, c1.comp fcont, fun q => c2 _ ⟨q, rfl⟩⟩, fun x => ?_, fun y => ?_, ?_,
    fun v y hv hT => ?_, fun v y hvS h1 h2 hy => ?_⟩
  · show χ' (f _) = (χ' (f _))⁻¹
    rw [← map_inv, hf, hf, inv_div]
    congr 2
    conv_rhs => rw [← ideleConj_symm_ideleConj (cc0 K) x, complexConj_symm]
  · have e1 : (f (y, 1)).2 = 1 := by
      show 1 / Units.map _ 1 = 1
      simp
    have h0 : ∀ v, ev v (f (y, 1)).2.val = 1 := fun v => by rw [e1]; exact map_one _
    show χ' (f (y, 1)) = 1
    rw [cval _ (inU _ (fun v _ => by rw [h0]; exact norm_one) fun t _ => h0 t)]
    exact Finset.prod_eq_one fun t _ => by rw [ev1 _ t (h0 t), map_one]
  · choose mm m0 hm using fun t : Pl K => R.exists_pow_units_mem_of_isOpen (open_U1 t)
    obtain ⟨M, hM, hM'⟩ := fin_order (χ'.comp f) (by
        refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
        have hV := (hUo.inter (ker_open c ccont hN cN)).preimage fcont
        filter_upwards [hV.mem_nhds (show f 1 ∈ U ∧ c (f 1) = 1 by rw [map_one, map_one]; exact ⟨one_mem _, rfl⟩)]
          with x hx
        show χ' (f x) = 1
        rw [cval x hx.1]; exact hx.2) (fun u => c2 _ ⟨u, rfl⟩)
        (c := (∏ t ∈ T', mm t) * N) (Nat.mul_pos (Finset.prod_pos fun t _ => m0 t) hN) fun a ha => by
      have hu : ∀ v, ‖ev v a.2.val‖ = 1 := fun v => (n1 (ev v a.2.val)).2 (mem_idelesUnitOutside₂.1 ha v (Set.notMem_empty v))
      have fu := hfu a hu
      have hmem : f a ^ (∏ t ∈ T', mm t) ∈ U := (mU _).2 ⟨pow_mem (show f a ∈ IdelesUnitOutside₂ (S : Set (Pl K)) from
        mem_idelesUnitOutside₂.2 fun v _ => (n1 (ev v (f a).2.val)).1 (fu v)) _,
        fun t ht => by
          obtain ⟨d, e⟩ := Finset.dvd_prod_of_mem mm ht
          rw [e, map_pow, pow_mul]
          have hv : Valued.v (evI t (f a) : Fv K t) = 1 := (n1 (ev t (f a).2.val)).1 (fu t)
          exact pow_mem (hm t (evI t (f a)) (mem_completionUnits_iff_valued.2 hv)) d⟩
      show χ' (f a) ^ ((∏ t ∈ T', mm t) * N) = 1
      rw [pow_mul, ← map_pow, show χ' (f a ^ ∏ t ∈ T', mm t) = c (f a ^ ∏ t ∈ T', mm t) from c3 ⟨_, hmem⟩]
      exact cN _
    exact ⟨M, hM, hM'⟩
  · have n : ∀ w ≠ v, ev w (localIdeleEmbedding₂ v y).2.val = 1 := fun w h => ev_update_ne h 1 _
    have fe : ∀ w, plE (cc0 K) w ≠ v → ev w (f (localIdeleEmbedding₂ v y)).2.val = ev w (localIdeleEmbedding₂ v y).2.val := fun w h => by
      have := m (localIdeleEmbedding₂ v y) w
      rwa [n _ h, map_one, mul_one] at this
    have hvS := hTS hv
    have far : ∀ w ∉ S, w ≠ v ∧ plE (cc0 K) w ≠ v := fun w hw =>
      ⟨fun e => hw (e ▸ hvS), fun e => hw (by rw [← hinv w, e]; exact hS v hvS)⟩
    rw [Hecke.loc_apply]
    show χ' (f (localIdeleEmbedding₂ v y)) = _
    rw [cval _ (inU _ (fun w hw => by rw [fe w (far w hw).2, n w (far w hw).1]; exact norm_one)
      fun t ht => by
        have := far t (Finset.disjoint_left.1 hd ht)
        rw [fe t this.2, n t this.1])]
    have ht : ∀ t ∈ T, evI t (f (localIdeleEmbedding₂ v y)) = evI t (localIdeleEmbedding₂ v y) := fun t ht =>
      Units.ext (fe t fun e => hT (by rw [← e, hinv]; exact ht))
    rw [Finset.prod_congr rfl fun t ht' => congrArg (χ t) (ht t ht'),
      Finset.prod_eq_single_of_mem v hv fun t _ hne => by rw [ev1 _ t (n t hne), map_one]]
    congr 1; exact Units.ext (ev_update_self v 1 _)
  · have n : ∀ w ≠ v, ev w (localIdeleEmbedding₂ v y).2.val = 1 := fun w h => ev_update_ne h 1 _
    have nJ : ∀ w, ‖ev w (localIdeleEmbedding₂ v y).2.val‖ = 1 := fun w => by
      by_cases h : w = v
      · subst h; rw [show ev w (localIdeleEmbedding₂ w y).2.val = y.val from ev_update_self w 1 _]; exact hy
      · rw [n w h]; exact norm_one
    have fe : ∀ w, plE (cc0 K) w ≠ v → ev w (f (localIdeleEmbedding₂ v y)).2.val = ev w (localIdeleEmbedding₂ v y).2.val := fun w h => by
      have := m (localIdeleEmbedding₂ v y) w
      rwa [n _ h, map_one, mul_one] at this
    have pvS : plE (cc0 K) v ∉ S := fun h => hvS (by rw [← hinv v]; exact hS _ h)
    rw [Hecke.loc_apply]
    show χ' (f (localIdeleEmbedding₂ v y)) = 1
    rw [cval _ (inU _ (fun w _ => hfu _ nJ w) fun t ht => by
        have a1 : t ≠ v := fun e => h1 (e ▸ ht)
        have a2 : plE (cc0 K) t ≠ v := fun e => h2 (by rw [← e, hinv]; exact ht)
        rw [fe t a2, n t a1])]
    exact Finset.prod_eq_one fun t ht => by
      have a1 : t ≠ v := fun e => hvS (e ▸ hTS ht)
      have a2 : plE (cc0 K) t ≠ v := fun e => pvS (by rw [← e, hinv]; exact hTS ht)
      rw [ev1 _ t (by rw [fe t a2, n t a1]), map_one]
end LocalLanglandsCorrespondence.ch
end
end
section
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence.fg

theorem ex_f {Γ M : Type} [Group Γ] [Group M] {A B D H : Subgroup Γ} (η : A →* M) {m : M} (hm : m ≠ 1)
    (hAB : A ≤ B) (hD : D ≤ B) (hn : ∀ s ∈ B, ∀ a ∈ A, s⁻¹ * a * s ∈ A) (hH : A ⊓ D ≤ H)
    (h0 : ∀ s ∈ B, ∀ d ∈ D, ∀ a : A, (a : Γ) = s * d * s⁻¹ → η a = 1) :
    ∃ f : Γ → M, (∀ (a : A), ∀ x ∈ B, f (a * x) = η a * f x) ∧
      ∀ g ∈ D, (∀ x ∈ B, f (x * g) = f x) ↔ g ∈ H := by
  let s : Γ → Γ := fun x => (DoubleCoset.mk A D x).out
  have hs : ∀ x, ∃ (a : A) (d : D), x = a * s x * d := fun x => by
    obtain ⟨a, ha, d, hd, e⟩ := DoubleCoset.mk_out_eq_mul A D x
    exact ⟨⟨a⁻¹, inv_mem ha⟩, ⟨d⁻¹, inv_mem hd⟩, by simp only [s, e]; group⟩
  have hs' : ∀ x (a : A) (d : D), s (a * x * d) = s x := fun x a d => by
    simp only [s]
    congr 1
    exact ((DoubleCoset.eq (H := A) (K := D)).2 ⟨a, a.2, d, d.2, rfl⟩).symm
  choose a d e using hs
  let f : Γ → M := fun x => η (a x) * if (d x : Γ) ∈ H then m else 1
  have key : ∀ x (a' : A) (d' : D), s x ∈ B → x = a' * s x * d' →
      f x = η a' * if (d' : Γ) ∈ H then m else 1 := fun x a' d' hb e' => by
    have e1 : ((a'⁻¹ * a x : A) : Γ) = s x * (d' * (d x : Γ)⁻¹) * (s x)⁻¹ := by
      have : (a x : Γ) = a' * s x * d' * (d x : Γ)⁻¹ * (s x)⁻¹ := by
        rw [← e', mul_assoc, ← mul_inv_rev, eq_mul_inv_iff_mul_eq, ← mul_assoc]; exact (e x).symm
      push_cast; rw [this]; group
    have m1 : (d' : Γ) * (d x : Γ)⁻¹ ∈ D := mul_mem d'.2 (inv_mem (d x).2)
    have m2 : (d' : Γ) * (d x : Γ)⁻¹ ∈ H := hH ⟨by
      have := hn _ hb _ (a'⁻¹ * a x).2
      rw [e1] at this
      simpa [mul_assoc] using this, m1⟩
    have := h0 _ hb _ m1 _ e1
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    have e2 : (d x : Γ) ∈ H ↔ (d' : Γ) ∈ H :=
      ⟨fun h => by simpa using mul_mem m2 h, fun h => by simpa using mul_mem (inv_mem m2) h⟩
    simp only [f, this, e2]
  have sB : ∀ x ∈ B, s x ∈ B := fun x hx => by
    have : s x = (a x : Γ)⁻¹ * x * (d x : Γ)⁻¹ := by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq, eq_mul_inv_iff_mul_eq]; exact (e x).symm
    rw [this]; exact mul_mem (mul_mem (inv_mem (hAB (a x).2)) hx) (inv_mem (hD (d x).2))
  have k2 : ∀ x ∈ B, ∀ (a' : A) (g : D), f (a' * x * g) =
      η a' * η (a x) * if (d x : Γ) * g ∈ H then m else 1 := fun x hx a' g => by
    rw [key _ (a' * a x) (d x * g) (by rw [hs']; exact sB x hx) (by
      rw [hs']; conv_lhs => rw [e x]
      push_cast; group), map_mul]
    rfl
  refine ⟨f, fun a' x hx => ?_, fun g hg => ⟨fun h => ?_, fun h x hx => ?_⟩⟩
  · have := k2 x hx a' 1
    simpa [f, mul_assoc] using this
  · have b1 := sB 1 (one_mem _)
    have ss : s (s 1) = s 1 := by
      have := hs' (s 1) (a 1) (d 1)
      rw [← e 1] at this; exact this.symm
    have s2 : s (s 1 * g) = s 1 := by simpa [ss] using hs' (s 1) 1 ⟨g, hg⟩
    have := h _ b1
    rw [key _ 1 ⟨g, hg⟩ (by rwa [s2]) (by simp [s2]), key _ 1 1 (by rwa [ss]) (by simp [ss])] at this
    by_contra c
    simp [c, one_mem, hm.symm] at this
  · have := k2 x hx 1 ⟨g, hg⟩
    simpa [f, H.mul_mem_cancel_right h] using this

theorem ex_chi {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] [Fintype ι] {p : ℕ} (hp : p.Prime) (hm : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (hc : p ^ Fintype.card ι ≤ Nat.card (IsLocalRing.ResidueField O)) :
    ∃ χ : Kˣ →* Multiplicative (ι → ZMod p), Function.Surjective χ := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let Q := Additive (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range)
  have hQ : ∀ x : Q, p • x = 0 := fun x => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (s := (powMonoidHom p : Kˣ →* Kˣ).range) (Additive.toMul x)
    change Additive.toMul x ^ p = 1
    rw [← hy, ← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 ⟨y, rfl⟩
  let _ := AddCommGroup.zmodModule (n := p) (G := Q) hQ
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have mx : ∀ t : O, t ∈ IsLocalRing.maximalIdeal O ↔ π ∣ t := fun t => by
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  have un : ∀ b : O, IsUnit (1 + π * b) := fun b => by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(π * b))
      ((IsLocalRing.mem_maximalIdeal _).1 ((mx _).2 (by simp)))
  let u : O → Kˣ := fun b => Units.map (algebraMap O K).toMonoidHom (un b).unit
  choose r hr using IsLocalRing.residue_surjective (R := O)
  let j : IsLocalRing.ResidueField O → Q := fun c => Additive.ofMul (QuotientGroup.mk (u (r c)))
  have inj : Function.Injective j := fun a b h => by
    obtain ⟨z, hz⟩ := QuotientGroup.eq.1 (Additive.ofMul.injective h)
    have e1 : (z : K) ^ p = algebraMap O K (((un (r a)).unit⁻¹ * (un (r b)).unit : Oˣ) : O) := by
      have := congrArg Units.val hz
      simpa [u] using this
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := O) hp.pos
      (x := (z : K)) (e1 ▸ isIntegral_algebraMap)
    rw [← hw, ← map_pow] at e1
    have e2 : (1 + π * r a) * w ^ p = 1 + π * r b := by
      rw [IsFractionRing.injective O K e1]; simp [← mul_assoc]
    obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp (1 : O) (w - 1)
    rw [add_sub_cancel] at hc
    obtain ⟨p', hp'⟩ := (mx _).1 hm
    have d1 : π ∣ (w - 1) ^ p := ⟨r b - r a * w ^ p - p' * (w - 1) * c, by
      linear_combination e2 - hc - (w - 1) * c * hp'⟩
    obtain ⟨t, ht⟩ := hπ.prime.dvd_of_dvd_pow d1
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hp.two_le
    have e3 : w ^ p = 1 + π * (π * (π ^ n * t ^ p + p' * t * c)) := by
      rw [hc, ht, hp', mul_pow, hn]; ring
    rw [← hr a, ← hr b]
    refine (Ideal.Quotient.eq.2 ((mx _).2 ⟨-(1 + π * r a) * (π ^ n * t ^ p + p' * t * c),
      mul_left_cancel₀ hπ.ne_zero ?_⟩))
    rw [e3] at e2
    linear_combination e2
  have rk : (Fintype.card ι : Cardinal) ≤ Module.rank (ZMod p) Q := by
    by_contra! c
    have fin : Module.Finite (ZMod p) Q := Module.rank_lt_aleph0_iff.1 (c.trans Cardinal.natCast_lt_aleph0)
    have : Finite Q := Module.finite_of_finite (ZMod p)
    have l := Nat.card_le_card_of_injective j inj
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Q), Nat.card_zmod] at l
    rw [← Module.finrank_eq_rank, Nat.cast_lt] at c
    exact absurd (hc.trans l) (not_le.2 (Nat.pow_lt_pow_right hp.one_lt c))
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank rk
  have hv' := hv.comp _ (Fintype.equivFin ι).injective
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination (ZMod p) _)
    (LinearMap.ker_eq_bot.2 hv'.fintypeLinearCombination_injective)
  refine ⟨(AddMonoidHom.toMultiplicativeRight g.toAddMonoidHom).comp (QuotientGroup.mk' _), fun y => ?_⟩
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective
    (Additive.toMul (Fintype.linearCombination (ZMod p) (v ∘ Fintype.equivFin ι) y.toAdd))
  refine ⟨x, ?_⟩
  have := LinearMap.congr_fun hg y.toAdd
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, hx]
  exact congrArg Multiplicative.ofAdd this
end LocalLanglandsCorrespondence.fg
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence.fg

theorem p_mem (x : WeilDeligneTheory.Pt) {p : ℕ} (h : (p : Zb) ∈ x.P) :
    (p : ClassFieldsTheory.LT.O x) ∈ IsLocalRing.maximalIdeal (ClassFieldsTheory.LT.O x) := by
  have m : (p : 𝓞 x.k) ∈ x.v.asIdeal := by
    rw [← x.ov, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h
  have := (x.v.valuation_lt_one_iff_mem (K := x.k) (p : 𝓞 x.k)).2 m
  rw [← WeilDeligneTheory.F.val_alg] at this
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ClassFieldsTheory.LT.unit_iff]
  refine ne_of_lt ?_
  simpa using this

theorem loc_chi (N₀ : Fld) [FiniteDimensional ℚ N₀] (P : Ideal Zb) [hP : P.IsMaximal] {p : ℕ} (hp : p.Prime)
    (h : (p : Zb) ∈ P) (ι : Type) [Fintype ι] : ∃ (N M : Fld), FiniteDimensional ℚ N ∧ FiniteDimensional ℚ M ∧
    N₀ ≤ N ∧ IsGaloisOverRat₂ N ∧ IsGaloisOverRat₂ M ∧ ∃ χ : ι → Gal N →* Multiplicative (ZMod p),
      (∀ i (g : Gal N), (g : G) ∈ Gal M → χ i g = 1) ∧
      ∀ w : ι → Multiplicative (ZMod p), ∃ g : Gal N, (g : G) ∈ Dec P ∧ ∀ i, χ i g = w i := by
  obtain ⟨N₁, f1, l1, n1, -⟩ := exists_normal' (N := N₀) inferInstance
  obtain ⟨N₂, f2, n2, -, hq⟩ := PolarisedDeformation.ke.exists_unramified_residueCard_sup_eq_pow N₁ P (p ^ Fintype.card ι) f1 hP (pow_pos hp.pos _)
  let N := N₁ ⊔ N₂
  have := nf N
  let x : WeilDeligneTheory.Pt := ⟨N, inferInstance, placeUnderMaximalIdeal₃ N P, P, hP, rfl⟩
  obtain ⟨c, hc⟩ := ex_chi (O := ClassFieldsTheory.LT.O x) (K := x.K) (ι := ι) hp (p_mem x h) (by
    rw [ClassFieldsTheory.LT.card_q]
    change _ ≤ GaloisComparison.qq (N₁ ⊔ N₂) P
    rw [hq]
    exact (Nat.lt_pow_self (WeilDeligneTheory.one_lt_residueCard₁₃ N₁ P)).le)
  let ci : ι → x.Kˣ →* Multiplicative (ZMod p) := fun i =>
    (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ZMod p) i)).comp c
  choose ξ M hM h0 h1 _ using fun i => WeilDeligneTheory.B.grunwald_character_exists (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ClassFieldsTheory.classFieldTheory_of_reciprocity.gr (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) hp
    {placeUnderMaximalIdeal₃ N P} ((ci i).comp (evI (placeUnderMaximalIdeal₃ N P))) (by
    have : ∀ᶠ a : IdeleGroup₄ N in 𝓝 1, ∃ y, evI (placeUnderMaximalIdeal₃ N P) a = y ^ p :=
      (continuous_ideleComponent₄ _).continuousAt.eventually (by rw [map_one]; exact pow_nhds (placeUnderMaximalIdeal₃ N P) hp.ne_zero)
    filter_upwards [this] with a ⟨y, e⟩
    rw [MonoidHom.comp_apply, e]; erw [map_pow]; exact pow_r _)
  obtain ⟨M', f3, l3, n3, -⟩ := exists_normal' (N := ⨆ i, M i) inferInstance
  refine ⟨N, M', inferInstance, f3, l1.trans le_sup_left, fun g a ha => mem_Gal_sup.2
    ⟨n1 g a (mem_Gal_sup.1 ha).1, n2.2 g (Gal_bot g) a (mem_Gal_sup.1 ha).2⟩, n3, ξ,
    fun i g hg => h0 i g (Gal_anti ((le_iSup M i).trans l3) hg), fun w => ?_⟩
  obtain ⟨b, hb⟩ := hc (Multiplicative.ofAdd fun i => (w i).toAdd)
  obtain ⟨u, rfl⟩ := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).surj x b
  have hu := (WeilDeligneTheory.weil.le x).2 u.2
  obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace (placeUnderMaximalIdeal₃ N P) (weilReciprocityMap x u)
  refine ⟨⟨u, hu.2⟩, hu.1, fun i => ?_⟩
  rw [h1 i _ (Finset.mem_singleton_self _) P hP rfl u _ a rfl ha, MonoidHom.comp_apply, ha.self]
  simp only [ci, MonoidHom.comp_apply, hb]
  rfl

theorem ex_eta {F E N M : Fld} [FiniteDimensional ℚ E] [FiniteDimensional ℚ M] (gE : GalOver F E) (nM : IsGaloisOverRat₂ M)
    (P : Ideal Zb) [hP : P.IsMaximal] {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime) (h : (p : Zb) ∈ P)
    (h₀ : (p₀ : Zb) ∉ P) (hE : loc F P ≤ Gal E) (hN : loc F P ≤ Gal N) {ι : Type} [Fintype ι] (q : G → ι)
    (hq : ∀ y ∈ Gal F, ∀ y' ∈ Gal F, q y = q y' ↔ y * y'⁻¹ ∈ Gal E)
    (χ : ι → Gal N →* Multiplicative (ZMod p)) (hχ : ∀ i (g : Gal N), (g : G) ∈ Gal M → χ i g = 1) :
    ∃ (η : Gal E →* Multiplicative (ZMod p)) (N' : Fld), FiniteDimensional ℚ N' ∧
      (∀ g : Gal E, (g : G) ∈ Gal N' → η g = 1) ∧ RealTrivial η ∧
      (∀ y ∈ Gal F, ∀ g : Gal N, (g : G) ∈ loc F P → ∀ a : Gal E, (a : G) = y * g * y⁻¹ → η a = χ (q y) g) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (p₀ : Zb) ∈ Q → ∀ a : Gal E, (a : G) ∈ Dec Q → η a = 1 := by
  have := nf E
  obtain ⟨S, hS⟩ := exists_places E {p, p₀} (by simp [hp, hp₀])
  let J := {i : ι // ∃ y ∈ Gal F, q y = i}
  choose y hy e using fun j : J => j.2
  have mx : ∀ j, (y j • P).IsMaximal := fun j => WeilDeligneTheory.max_smul _ hP
  have pm : ∀ j, (p : Zb) ∈ y j • P := fun j => Same.nat ⟨_, hy j, rfl⟩ h
  have ml : ∀ j (g : loc E (y j • P)), (y j)⁻¹ * g * y j ∈ loc F P := fun j g =>
    ⟨mem_Dec_smul.1 g.2.1, (Gal F).mul_mem (mul_mem (inv_mem (hy j)) (Gal_anti gE.1 g.2.2)) (hy j)⟩
  let ψ : ∀ j, loc E (y j • P) →* Multiplicative (ZMod p) := fun j =>
    MonoidHom.mk' (fun g => χ j ⟨_, hN (ml j g)⟩) fun a b => by
      rw [← map_mul]; congr 1; apply Subtype.ext; push_cast; group
  have mS : ∀ j, placeUnderMaximalIdeal₃ E (y j • P) ∈ S := fun j => (hS _).2 ⟨p, by simp, (nat_mem_under E _ p).2 (pm j)⟩
  choose ξ N' f h0 h1 h2 h3 using fun j => WeilDeligneTheory.B.grunwald_finite_place (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ClassFieldsTheory.classFieldTheory_of_reciprocity.gr (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil)
    (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) weil hp S (y j • P) (mS j) (ψ j) M fun g hg => hχ _ _ (by simpa using nM (y j)⁻¹ g hg)
  refine ⟨∏ j, ξ j, ⨆ j, N' j, inferInstance, fun g hg => ?_, fun φ c hc => ?_, fun z hz g hg a ha => ?_,
    fun Q hQ hQ' a ha => ?_⟩
  · rw [MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one fun j _ => h0 j g (Gal_anti (le_iSup N' j) hg)
  · rw [MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one fun j _ => h1 j φ c hc
  · let j₀ : J := ⟨q z, z, hz, rfl⟩
    have m1 : z * (y j₀)⁻¹ ∈ Gal E := (hq _ hz _ (hy j₀)).1 (e j₀).symm
    have m2 : y j₀ * g * (y j₀)⁻¹ ∈ loc E (y j₀ • P) :=
      ⟨(PolarisedDeformation.ke.dec_conj _ _ _).2 hg.1, gE.2 _ (hy j₀) _ (hE hg)⟩
    have : a = ⟨_, m1⟩ * ⟨_, m2.2⟩ * (⟨_, m1⟩ : Gal E)⁻¹ := Subtype.ext (by rw [ha]; push_cast; group)
    rw [this, map_mul, map_mul, map_inv, mul_inv_cancel_comm, MonoidHom.finsetProd_apply]
    refine (Finset.prod_eq_single j₀ (fun j _ hj => @h3 j (y j₀ • P) (mx j₀) (mS j₀) (fun c => hj ?_)
      ⟨_, m2.2⟩ m2.1) fun c => (c (Finset.mem_univ _)).elim).trans ?_
    swap
    · refine (h2 j₀ ⟨_, m2⟩).trans (congrArg (χ (q z)) (Subtype.ext ?_))
      simp [mul_assoc]
    · obtain ⟨t, ht, et⟩ := trans_primes E _ _ (congrArg HeightOneSpectrum.asIdeal c)
      have m3 : (y j)⁻¹ * t * y j₀ ∈ Gal E := hE ⟨mem_Dec.2 (by rw [mul_smul, mul_smul, ← et, inv_smul_smul]),
        (Gal F).mul_mem (mul_mem (inv_mem (hy j)) (Gal_anti gE.1 ht)) (hy j₀)⟩
      have m4 := mul_mem (inv_mem ht) (gE.2 _ (hy j) _ m3)
      refine Subtype.ext ?_
      rw [← e j, ← e j₀]
      exact ((hq _ (hy j₀) _ (hy j)).2 (by simpa [mul_assoc] using m4)).symm
  · rw [MonoidHom.finsetProd_apply]
    refine Finset.prod_eq_one fun j _ => h3 j Q ((hS _).2 ⟨p₀, by simp, (nat_mem_under E _ p₀).2 hQ'⟩)
      (fun c => h₀ ?_) a ha
    have c' : Q.under (𝓞 E) = (y j • P).under (𝓞 E) := congrArg HeightOneSpectrum.asIdeal c
    have := (nat_mem_under E _ p₀).1 (c' ▸ (nat_mem_under E _ p₀).2 hQ')
    exact Same.nat (k := F) ⟨(y j)⁻¹, inv_mem (hy j), by simp⟩ this
end LocalLanglandsCorrespondence.fg
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.B
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence.fg

theorem lem2 {F M M₁ : Fld} (hF : TR F) [FiniteDimensional ℚ M] [FiniteDimensional ℚ M₁] (g : GalOver F M)
    (g₁ : GalOver F M₁) (P P₁ : Ideal Zb) [hP : P.IsMaximal] [hP₁ : P₁.IsMaximal] {p : ℕ} (h₁ : (p : Zb) ∈ P₁)
    (h : (p : Zb) ∉ P) : ∃ E, Sol F E ∧ loc E P = loc M P ∧ loc E P₁ = loc M₁ P₁ ∧
      ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal E := by
  have := hF.1
  have := nf F
  have ne : placeUnderMaximalIdeal₃ F P₁ ≠ placeUnderMaximalIdeal₃ F P := fun c => h (by
    have c' : P₁.under (𝓞 F) = P.under (𝓞 F) := congrArg HeightOneSpectrum.asIdeal c
    exact (nat_mem_under F _ p).1 (c' ▸ (nat_mem_under F _ p).2 h₁))
  have nm : ∀ {N : Fld} (Q : Ideal Zb), GalOver F N → ∀ g ∈ loc F Q, ∀ a ∈ loc N Q, g * a * g⁻¹ ∈ loc N Q :=
    fun Q gN g hg a ha => ⟨(Dec Q).mul_mem ((Dec Q).mul_mem hg.1 ha.1) ((Dec Q).inv_mem hg.1), gN.2 g hg.2 a ha.2⟩
  obtain ⟨E, ⟨h1, -, h2⟩, h3⟩ := inv_all (b := fun _ => True) (S := {placeUnderMaximalIdeal₃ F P, placeUnderMaximalIdeal₃ F P₁})
    (P := fun v => if v = placeUnderMaximalIdeal₃ F P then P else P₁) (M := fun v => if v = placeUnderMaximalIdeal₃ F P then M else M₁)
    (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ClassFieldsTheory.classFieldTheory_of_reciprocity.gr (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) weil fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · beta_reduce; rw [if_pos rfl, if_pos rfl]
        exact ⟨hP, rfl, g.1, inferInstance, nm P g⟩
      · obtain rfl := Finset.mem_singleton.1 hv
        beta_reduce; rw [if_neg ne, if_neg ne]
        exact ⟨hP₁, rfl, g₁.1, inferInstance, nm P₁ g₁⟩
  refine ⟨E, h1, ?_, ?_, fun c ⟨φ, hc⟩ => (h2 _ (hF.2.isReal _) c ⟨φ, rfl, hc⟩).2 trivial⟩
  · simpa using h3 (placeUnderMaximalIdeal₃ F P) (by simp)
  · simpa [ne] using h3 (placeUnderMaximalIdeal₃ F P₁) (by simp)

theorem Sol.bc {F E F₁ : Fld} [FiniteDimensional ℚ F₁] (h : Sol F E) (l : F ≤ F₁) : Sol F₁ (F₁ ⊔ E) := by
  obtain ⟨f, g, n, hn⟩ := h
  exact ⟨inferInstance, ⟨le_sup_left, fun a ha x hx => mem_Gal_sup.2
    ⟨mul_mem (mul_mem ha (mem_Gal_sup.1 hx).1) (inv_mem ha), g.2 a (Gal_anti l ha) x (mem_Gal_sup.1 hx).2⟩⟩, n,
    fun x hx => mem_Gal_sup.2 ⟨x.2, hn _ (map_derivedSeries_le_derivedSeries
      (Subgroup.inclusion (Gal_anti l)) n ⟨x, hx, rfl⟩)⟩⟩

structure RealFieldData (p : ℕ) (F k Y F₁ E₁ E K₀ : Fld) (P P₁ : Ideal Zb) : Prop where
  s0 : Sol F F₁
  s1 : Sol F₁ E₁
  s2 : Sol F₁ E
  l1 : E₁ ≤ E
  l2 : Gal K₀ ≤ Gal F₁
  l3 : Gal E ≤ Gal K₀
  fd : FiniteDimensional ℚ K₀
  cj : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal E
  d1 : loc F₁ P₁ ≤ Gal E₁
  d2 : loc F₁ P₁ ≤ Gal k
  sur : ∀ g ∈ Gal F₁, ∃ h ∈ loc F₁ P₁, h⁻¹ * g ∈ Gal K₀
  inf : Gal K₀ ⊓ Gal E₁ ≤ Gal E
  pw : ∀ h ∈ Gal E₁, h ^ p ∈ Gal E
  ne : ∃ h ∈ loc F₁ P₁, h ∉ Gal E
  lc : loc K₀ P = loc Y P

theorem exists_realFieldData {F k Y : Fld} (hF : TR F) [FiniteDimensional ℚ k] [FiniteDimensional ℚ Y] (hY : F ≤ Y)
    (P P₁ : Ideal Zb) [hP : P.IsMaximal] [hP₁ : P₁.IsMaximal] {p p₀ : ℕ} (hp : p.Prime) (hp₀ : p₀.Prime)
    (h₁ : (p : Zb) ∈ P₁) (h : (p : Zb) ∉ P) (h₀ : (p₀ : Zb) ∈ P) (h₀' : (p₀ : Zb) ∉ P₁) :
    ∃ F₁ E₁ E K₀, RealFieldData p F k Y F₁ E₁ E K₀ P P₁ := by
  have := hF.1
  have : Fact p.Prime := ⟨hp⟩
  have gF : GalOver F F := (sol_refl F).2.1
  obtain ⟨N₀, f0, l0, n0, -⟩ := exists_normal' (N := Y) inferInstance
  obtain ⟨E₀, s0, e0, -, c0⟩ := lem2 hF ⟨hY.trans l0, fun g _ => n0 g⟩ gF P P₁ h₁ h
  have := s0.1
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional E₀
  have := Fintype.ofFinite (G ⧸ Gal E₀)
  obtain ⟨N, M, fN, fM, lN, nN, nM, χ, x1, x2⟩ := loc_chi (E₀ ⊔ k) P₁ hp h₁ (G ⧸ Gal E₀)
  obtain ⟨F₁, s1, e1, e2, c1⟩ := lem2 hF gF ⟨s0.2.1.1.trans (le_sup_left.trans lN), fun g _ => nN g⟩ P P₁ h₁ h
  have := s1.1
  have s2 := Sol.bc s0 s1.2.1.1
  have gE := s2.2.1
  have dN : loc F₁ P₁ ≤ Gal N := e2.le.trans inf_le_right
  have d1 : loc F₁ P₁ ≤ Gal (F₁ ⊔ E₀) := fun g hg =>
    mem_Gal_sup.2 ⟨hg.2, Gal_anti (le_sup_left.trans lN) (dN hg)⟩
  let q : G → G ⧸ Gal E₀ := fun y => QuotientGroup.mk y⁻¹
  have hq : ∀ y ∈ Gal F₁, ∀ y' ∈ Gal F₁, q y = q y' ↔ y * y'⁻¹ ∈ Gal (F₁ ⊔ E₀) := fun y hy y' hy' => by
    simp only [q, QuotientGroup.eq, inv_inv, mem_Gal_sup]
    exact ⟨fun a => ⟨mul_mem hy (inv_mem hy'), a⟩, fun a => a.2⟩
  obtain ⟨η, N', f', y0, y1, y2, y3⟩ := ex_eta gE nM P₁ hp hp₀ h₁ h₀' d1 dN q hq χ x1
  obtain ⟨E, s3, mE⟩ := core_field s2 η N' y0
  have hm : (Multiplicative.ofAdd 1 : Multiplicative (ZMod p)) ≠ 1 := fun c => one_ne_zero (α := ZMod p) c
  have nm : ∀ s ∈ Gal F₁, ∀ a ∈ Gal (F₁ ⊔ E₀), s⁻¹ * a * s ∈ Gal (F₁ ⊔ E₀) := fun s hs a ha => by
    simpa using gE.2 _ (inv_mem hs) a ha
  obtain ⟨f, f1, f2⟩ := ex_f (B := Gal F₁) (D := loc F₁ P) (H := loc Y P) η hm (Gal_anti le_sup_left)
    inf_le_right nm (fun g hg => ⟨hg.2.1, Gal_anti l0 (e0.le ⟨hg.2.1, (mem_Gal_sup.1 hg.1).2⟩).2⟩)
    fun s hs d hd a ha => y3 (s • P) (WeilDeligneTheory.max_smul _ hP) (Same.nat ⟨s, hs, rfl⟩ h₀) a
      (ha ▸ (PolarisedDeformation.ke.dec_conj _ _ _).2 hd.1)
  let H : Subgroup G :=
    { carrier := {g | g ∈ Gal F₁ ∧ ∀ x ∈ Gal F₁, f (x * g) = f x}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun x hx => by
        rw [← mul_assoc, hb.2 _ (mul_mem hx ha.1), ha.2 x hx]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun x hx => by
        rw [← ha.2 _ (mul_mem hx (inv_mem ha.1)), inv_mul_cancel_right]⟩ }
  have fr : ∀ x (hx : x ∈ Gal F₁) a (ha : a ∈ Gal (F₁ ⊔ E₀)), f (x * a) = η ⟨_, gE.2 x hx a ha⟩ * f x :=
    fun x hx a ha => by rw [← f1 _ x hx, inv_mul_cancel_right]
  have mH : ∀ a ∈ Gal (F₁ ⊔ E₀), a ∈ H ↔ a ∈ Gal E := fun a ha => by
    rw [mE]
    refine ⟨fun c => ⟨ha, fun s hs x e => ?_⟩, fun c => ⟨Gal_anti le_sup_left ha, fun x hx => ?_⟩⟩
    · have := c.2 _ (inv_mem hs)
      rw [fr _ (inv_mem hs) a ha, mul_eq_right] at this
      rw [← this]; congr 1; exact Subtype.ext (by simpa using e)
    · rw [fr x hx a ha, c.2 _ (inv_mem hx) _ (by simp), one_mul]
  have lE : Gal E ≤ Gal (F₁ ⊔ E₀) := fun a ha => ((mE a).1 ha).1
  obtain ⟨K₀, fK, eK⟩ := fld_of_sub H s3.1 fun a ha => (mH a (lE ha)).2 ha
  have S : ∀ v : G → Multiplicative (ZMod p), (∀ a ∈ Gal (F₁ ⊔ E₀), ∀ x ∈ Gal F₁, v (a * x) = v x) →
      ∃ g ∈ loc F₁ P₁, ∀ x ∈ Gal F₁, f (x * g) = v x * f x := fun v hv => by
    obtain ⟨g, hg, e⟩ := x2 fun i => if c : ∃ y ∈ Gal F₁, q y = i then v c.choose else 1
    have m : (g : G) ∈ loc F₁ P₁ := e2.ge ⟨hg, g.2⟩
    refine ⟨g, m, fun x hx => ?_⟩
    have c : ∃ y ∈ Gal F₁, q y = q x := ⟨x, hx, rfl⟩
    rw [fr x hx g (d1 m), y2 x hx g m _ rfl, e, dif_pos c,
      ← hv _ ((hq _ hx _ c.choose_spec.1).1 c.choose_spec.2.symm) _ c.choose_spec.1, inv_mul_cancel_right]
  refine ⟨F₁, F₁ ⊔ E₀, E, K₀, s1, s2, s3, fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (lE hg) a ha,
    fun g hg => (eK.le hg).1, fun a ha => eK.ge ((mH a (lE ha)).2 ha), fK, fun c hc => ?_, d1,
    dN.trans (Gal_anti (le_sup_right.trans lN)), fun g hg => ?_, fun a ha => (mH a ha.2).1 (eK.le ha.1),
    fun a ha => ?_, ?_, ?_⟩
  · refine (mE c).2 ⟨mem_Gal_sup.2 ⟨c1 c hc, c0 c hc⟩, fun s _ x e => ?_⟩
    obtain ⟨φ, hφ⟩ := hc
    exact y1 (φ.comp (s : Qb →+* Qb)) x fun z => by rw [e]; simp [hφ]
  · obtain ⟨a, ha, e⟩ := S (fun x => f (x * g) / f x) fun a ha x hx => by
      rw [mul_assoc, f1 ⟨a, ha⟩ _ (mul_mem hx hg), f1 ⟨a, ha⟩ _ hx, mul_div_mul_left_eq_div]
    refine ⟨a, ha, eK.ge ⟨mul_mem (inv_mem ha.2) hg, fun x hx => ?_⟩⟩
    have := e _ (mul_mem hx (inv_mem ha.2))
    rw [inv_mul_cancel_right, div_mul_cancel] at this
    rw [this, mul_assoc]
  · refine (mE _).2 ⟨pow_mem ha p, fun s hs x e => ?_⟩
    have : x = ⟨_, nm s hs a ha⟩ ^ p := Subtype.ext (by
      rw [e]; push_cast; simpa using (conj_pow (i := p) (a := s⁻¹) (b := a)).symm)
    rw [this, map_pow, pow_r]
  · obtain ⟨a, ha, e⟩ := S (fun _ => Multiplicative.ofAdd 1) fun _ _ _ _ => rfl
    refine ⟨a, ha, fun c => hm ?_⟩
    have := e 1 (one_mem _)
    rwa [((mH a (d1 ha)).2 c).2 1 (one_mem _), eq_comm, mul_eq_right] at this
  · ext g
    constructor
    · intro a
      have b := eK.le a.2
      exact (f2 g ⟨a.1, b.1⟩).1 b.2
    · intro a
      have b : g ∈ loc F₁ P := e1.ge ⟨a.1, Gal_anti hY a.2⟩
      exact ⟨a.1, eK.ge ⟨b.2, (f2 g b).2 a⟩⟩
end LocalLanglandsCorrespondence.fg
end
end
section
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence
open CharactersWithLocalConditions
namespace mr
variable {H H₀ H₁ H' : Subgroup G} {Θ Φ : Ideal Zb → G → ℂ} {P : Ideal Zb} {g : G}
def fr (Θ : Ideal Zb → G → ℂ) (P : Ideal Zb) (g r : G) : ℂ := Θ (r⁻¹ • P) (r⁻¹ * g * r)
def ind (H H₀ : Subgroup G) (Θ : Ideal Zb → G → ℂ) (P : Ideal Zb) (g : G) : ℂ :=
  ∑ᶠ t : H ⧸ H₀.subgroupOf H, fr Θ P g ((t.out : H) : G)
def Eqv (H₀ : Subgroup G) (Θ : Ideal Zb → G → ℂ) : Prop := ∀ h ∈ H₀, ∀ P g, Θ (h • P) (h * g * h⁻¹) = Θ P g
theorem fr_mul (e : Eqv H₀ Θ) {h : G} (hh : h ∈ H₀) (r : G) : fr Θ P g (r * h) = fr Θ P g r := by
  have := e h⁻¹ (inv_mem hh) (r⁻¹ • P) (r⁻¹ * g * r)
  unfold fr; rw [← this]; congr 1 <;> simp only [mul_inv_rev, inv_inv, mul_assoc, mul_smul]
theorem fr_conj (s r : G) : fr (fun Q x => Θ (s⁻¹ • Q) (s⁻¹ * x * s)) P g r = fr Θ P g (r * s) := by
  show Θ (s⁻¹ • (r⁻¹ • P)) (s⁻¹ * (r⁻¹ * g * r) * s) = Θ ((r * s)⁻¹ • P) ((r * s)⁻¹ * g * (r * s))
  simp only [mul_inv_rev, mul_smul, mul_assoc]
theorem fin_q (H H₀ : Subgroup G) [H₀.FiniteIndex] : Finite (H ⧸ H₀.subgroupOf H) := inferInstance
theorem mem_q {H H₀ : Subgroup G} {a b : H} : (QuotientGroup.mk a : H ⧸ H₀.subgroupOf H) = QuotientGroup.mk b ↔
    (a : G)⁻¹ * b ∈ H₀ := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]; rfl
theorem ind_eq_sum [Finite (H ⧸ H₀.subgroupOf H)] (e : Eqv H₀ Θ) {Y : Type} [Fintype Y] (φ : Y → H)
    (hφ : Function.Bijective fun y => (QuotientGroup.mk (φ y) : H ⧸ H₀.subgroupOf H)) :
    ind H H₀ Θ P g = ∑ y, fr Θ P g (φ y) := by
  rw [ind, ← finsum_comp_equiv (Equiv.ofBijective _ hφ), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul (H₀.subgroupOf H) (φ y)
  simp only [Equiv.ofBijective_apply, eh, Subgroup.coe_mul]
  exact fr_mul e (Subgroup.mem_subgroupOf.1 h.2) _

theorem mackey (le : H' ≤ H) [H₀.FiniteIndex] (e : Eqv H₀ Θ) :
    ∃ (D : Type) (_ : Fintype D) (s : D → G), (∀ d, s d ∈ H) ∧ ∀ C : D → Subgroup G,
      (∀ d x, x ∈ C d ↔ x ∈ H' ∧ (s d)⁻¹ * x * s d ∈ H₀) → ∀ P g,
      ind H H₀ Θ P g = ∑ d, ind H' (C d) (fun Q x => Θ ((s d)⁻¹ • Q) ((s d)⁻¹ * x * s d)) P g := by
  let A : Subgroup H := H'.subgroupOf H
  let X := H ⧸ H₀.subgroupOf H
  haveI : Finite X := fin_q H H₀
  let D := MulAction.orbitRel.Quotient A X
  haveI : Fintype D := Fintype.ofFinite D
  let r : D → H := fun d => (Quotient.out d : X).out
  refine ⟨D, inferInstance, fun d => (r d : G), fun d => (r d).2, fun C hC P g => ?_⟩
  have hr : ∀ d, (QuotientGroup.mk (r d) : X) = Quotient.out d := fun d => QuotientGroup.out_eq' _
  let φ : (Σ d : D, H' ⧸ (C d).subgroupOf H') → H :=
    fun y => ⟨((Quotient.out y.2 : H') : G) * r y.1, mul_mem (le (Quotient.out y.2).2) (r y.1).2⟩
  have key : ∀ y : (Σ d : D, H' ⧸ (C d).subgroupOf H'), (QuotientGroup.mk (φ y) : X) =
      (⟨⟨(Quotient.out y.2 : H'), le (Quotient.out y.2).2⟩, (Quotient.out y.2).2⟩ : A) • Quotient.out y.1 := by
    intro y; rw [← hr]; rfl
  have inj : Function.Injective fun y => (QuotientGroup.mk (φ y) : X) := by
    rintro ⟨d, q⟩ ⟨d', q'⟩ h
    have h1 : d = d' := by
      have h' := h
      simp only [key] at h'
      rw [← Quotient.out_eq d, ← Quotient.out_eq d']
      apply Quotient.sound
      refine MulAction.orbitRel_apply.2 ⟨(⟨⟨_, le (Quotient.out q).2⟩, (Quotient.out q).2⟩ : A)⁻¹ *
        ⟨⟨_, le (Quotient.out q').2⟩, (Quotient.out q').2⟩, ?_⟩
      show _ • _ = _
      rw [mul_smul, ← h', inv_smul_smul]
    subst h1
    obtain rfl : q = q' := by
      have m := mem_q.1 h
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      refine mem_q.2 ((hC d _).2 ⟨mul_mem (inv_mem (Quotient.out q).2) (Quotient.out q').2, ?_⟩)
      convert m using 1
      simp only [φ, mul_inv_rev, mul_assoc]
    rfl
  have surj : Function.Surjective fun y => (QuotientGroup.mk (φ y) : X) := by
    intro x
    obtain ⟨a, ha⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk'' x : D)))
    let h : H' := ⟨((a⁻¹ : A) : H), (a⁻¹).2⟩
    refine ⟨⟨Quotient.mk'' x, QuotientGroup.mk h⟩, ?_⟩
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul ((C (Quotient.mk'' x)).subgroupOf H') h
    have hx : x = QuotientGroup.mk (((a⁻¹ : A) : H) * r (Quotient.mk'' x)) := by
      have := congrArg (a⁻¹ • ·) ha
      simp only [inv_smul_smul] at this
      conv_lhs => rw [this, ← hr]
      rfl
    conv_rhs => rw [hx]
    show (QuotientGroup.mk (φ ⟨Quotient.mk'' x, QuotientGroup.mk h⟩) : X) = _
    refine mem_q.2 ?_
    have hc' := ((hC _ _).1 (Subgroup.mem_subgroupOf.1 c.2)).2
    have e1 : ((φ ⟨Quotient.mk'' x, QuotientGroup.mk h⟩ : H) : G) =
        (h : G) * ((c : H') : G) * r (Quotient.mk'' x) := by
      show ((Quotient.out (QuotientGroup.mk h : H' ⧸ _) : H') : G) * _ = _
      rw [hc]; rfl
    rw [e1]
    show ((h : G) * ((c : H') : G) * r (Quotient.mk'' x))⁻¹ * ((h : G) * r (Quotient.mk'' x)) ∈ H₀
    convert inv_mem hc' using 1
    group
  haveI : ∀ d, Fintype (H' ⧸ (C d).subgroupOf H') := fun d =>
    @Fintype.ofFinite _ (Finite.of_injective _ (inj.comp (@sigma_mk_injective _ (fun d => H' ⧸ (C d).subgroupOf H') d)))
  rw [ind_eq_sum e φ ⟨inj, surj⟩, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ind, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun q _ => (fr_conj _ _).symm

theorem fr_fr (Θ : Ideal Zb → G → ℂ) (P : Ideal Zb) (g r u : G) : fr Θ (r⁻¹ • P) (r⁻¹ * g * r) u = fr Θ P g (r * u) := by
  unfold fr; rw [mul_inv_rev, mul_smul]; simp only [mul_assoc]
theorem ind_trans (l1 : H₀ ≤ H) (l2 : H₁ ≤ H₀) [H₁.FiniteIndex] (e : Eqv H₁ Θ) :
    ind H H₀ (ind H₀ H₁ Θ) P g = ind H H₁ Θ P g := by
  haveI : H₀.FiniteIndex := Subgroup.finiteIndex_of_le l2
  haveI := fin_q H H₁; haveI := fin_q H₀ H₁; haveI := fin_q H H₀
  haveI := Fintype.ofFinite (H ⧸ H₀.subgroupOf H); haveI := Fintype.ofFinite (H₀ ⧸ H₁.subgroupOf H₀)
  let φ : (H ⧸ H₀.subgroupOf H) × (H₀ ⧸ H₁.subgroupOf H₀) → H :=
    fun y => ⟨((Quotient.out y.1 : H) : G) * ((Quotient.out y.2 : H₀) : G), mul_mem (Quotient.out y.1).2 (l1 (Quotient.out y.2).2)⟩
  have inj : Function.Injective fun y => (QuotientGroup.mk (φ y) : H ⧸ H₁.subgroupOf H) := by
    rintro ⟨t, u⟩ ⟨t', u'⟩ h
    have m := mem_q.1 h
    obtain rfl : t = t' := by
      rw [← QuotientGroup.out_eq' t, ← QuotientGroup.out_eq' t']
      refine mem_q.2 ?_
      have := mul_mem (mul_mem (Quotient.out u).2 (l2 m)) (inv_mem (Quotient.out u').2)
      convert this using 1
      simp only [φ]; group
    obtain rfl : u = u' := by
      rw [← QuotientGroup.out_eq' u, ← QuotientGroup.out_eq' u']
      refine mem_q.2 ?_
      convert m using 1
      simp only [φ]; group
    rfl
  have surj : Function.Surjective fun y => (QuotientGroup.mk (φ y) : H ⧸ H₁.subgroupOf H) := by
    intro x
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (H₀.subgroupOf H) (Quotient.out x)
    let c0 : H₀ := ⟨((c : H) : G), Subgroup.mem_subgroupOf.1 c.2⟩
    obtain ⟨c', hc'⟩ := QuotientGroup.mk_out_eq_mul (H₁.subgroupOf H₀) c0⁻¹
    refine ⟨⟨QuotientGroup.mk (Quotient.out x), QuotientGroup.mk c0⁻¹⟩, ?_⟩
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    refine mem_q.2 ?_
    show (((Quotient.out (QuotientGroup.mk (Quotient.out x) : H ⧸ H₀.subgroupOf H) : H) : G) *
      ((Quotient.out (QuotientGroup.mk c0⁻¹ : H₀ ⧸ H₁.subgroupOf H₀) : H₀) : G))⁻¹ * ((Quotient.out x : H) : G) ∈ H₁
    rw [hc, hc']
    have := inv_mem (Subgroup.mem_subgroupOf.1 c'.2)
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, c0]; group
  rw [ind_eq_sum e φ ⟨inj, surj⟩, Fintype.sum_prod_type, ind, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [fr, ind, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun u _ => fr_fr Θ P g _ _
theorem ind_self (e : Eqv H Θ) : ind H H Θ P g = Θ P g := by
  have surj : Function.Surjective fun _ : Unit => (QuotientGroup.mk (1 : H) : H ⧸ H.subgroupOf H) := fun x => ⟨(), by
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    exact mem_q.2 (by simpa using (Quotient.out x).2)⟩
  haveI : Finite (H ⧸ H.subgroupOf H) := Finite.of_surjective _ surj
  rw [ind_eq_sum e (fun _ => 1) ⟨fun _ _ _ => rfl, surj⟩]
  simp [fr]
theorem ind_eqv [H₀.FiniteIndex] (e : Eqv H₀ Θ) : Eqv H (ind H H₀ Θ) := fun h hh P g => by
  haveI := fin_q H H₀; haveI := Fintype.ofFinite (H ⧸ H₀.subgroupOf H)
  let h' : H := ⟨h, hh⟩
  have b : Function.Bijective fun t : H ⧸ H₀.subgroupOf H => (QuotientGroup.mk (h'⁻¹ * Quotient.out t) : H ⧸ H₀.subgroupOf H) := by
    convert (MulAction.bijective (h'⁻¹ : H) : Function.Bijective fun x : H ⧸ H₀.subgroupOf H => (h'⁻¹ : H) • x) using 1
    funext t; conv_rhs => rw [← QuotientGroup.out_eq' t]
    rfl
  conv_rhs => rw [ind_eq_sum e _ b]
  rw [ind, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  show Θ (_ • _) _ = Θ (_ • _) _
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_smul, h']
  simp only [mul_assoc]
theorem ind_mul [Finite (H ⧸ H₀.subgroupOf H)] (hΦ : ∀ r ∈ H, Φ (r⁻¹ • P) (r⁻¹ * g * r) = Φ P g) :
    ind H H₀ Θ P g * Φ P g = ind H H₀ (fun Q x => Θ Q x * Φ Q x) P g := by
  rw [ind, ind, finsum_mul]
  refine finsum_congr fun t => ?_
  show _ * _ = _ * _
  rw [hΦ _ (Quotient.out t).2]; rfl
theorem ind_add [Finite (H ⧸ H₀.subgroupOf H)] (Θ₁ Θ₂ : Ideal Zb → G → ℂ) :
    ind H H₀ (fun Q x => Θ₁ Q x + Θ₂ Q x) P g = ind H H₀ Θ₁ P g + ind H H₀ Θ₂ P g :=
  finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
theorem ind_sum [Finite (H ⧸ H₀.subgroupOf H)] {ι : Type} (M : Multiset ι) (Ψ : ι → Ideal Zb → G → ℂ) :
    ind H H₀ (fun Q x => (M.map fun c => Ψ c Q x).sum) P g = (M.map fun c => ind H H₀ (Ψ c) P g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [ind, fr]
  | cons a M ih => simp only [Multiset.map_cons, Multiset.sum_cons]; rw [ind_add, ih]
end mr
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace recs
variable {x : Pt}
theorem paramChar_add (φ φ' : Par x) : chP x (φ + φ') = chP x φ + chP x φ' := by
  simp [chP]
theorem paramChar_support (φ : Par x) : chP x (sup φ) = chP x φ := funext fun g => by
  rw [parameterCharacter_eq_invariant LocalCoefficients.wlf.weil x, Z_sup LocalCoefficients.wlf.weil x, ← parameterCharacter_eq_invariant LocalCoefficients.wlf.weil x]
theorem chP_tenP (φ φ' : Par x) : chP x (tenP φ φ') = chP x φ * chP x φ' := funext fun g => by
  rw [Pi.mul_apply, parameterCharacter_eq_invariant LocalCoefficients.wlf.weil x, parameterCharacter_eq_invariant LocalCoefficients.wlf.weil x, parameterCharacter_eq_invariant LocalCoefficients.wlf.weil x, z_tenP LocalCoefficients.wlf.weil x]
theorem paramChar_eq_iff_support_eq (φ φ' : Par x) : chP x φ = chP x φ' ↔ sup φ = sup φ' :=
  ⟨fun h => Z_inj LocalCoefficients.wlf.weil x (funext fun t => funext fun g => by
      rw [Z_sup LocalCoefficients.wlf.weil x, Z_sup LocalCoefficients.wlf.weil x, ← parameterCharacter_eq_invariant LocalCoefficients.wlf.weil x, ← parameterCharacter_eq_invariant LocalCoefficients.wlf.weil x, h]),
   fun h => by rw [← paramChar_support φ, ← paramChar_support φ', h]⟩
theorem isWeilChar_paramChar (φ : Par x) : IC x (parameterDim φ) (chP x φ) := by
  obtain ⟨V, -, e⟩ := LocalCoefficients.wlf.par.surj x φ
  exact ⟨V.ρ, V.smooth, (congrArg (chP x) e).symm.trans (LocalCoefficients.wlf.par.chP x _ V)⟩
theorem locP (S : SupercuspidalCorrespondenceExists) : LocalGLRepresentationTheorems :=
  have W := LocalCoefficients.wlf
  have ht := LocalCoefficients.ht S
  have z1 := LocalHarmonicAnalysis.zelevinskySegmentProducts_of_localLanglandsGL W ht
  have z97 := LocalHarmonicAnalysis.zelevinskyGenericUnlinked_of_localLanglandsGL W ht
  have z93 := LocalHarmonicAnalysis.zelevinskySquareIntegrable_of_genericUnlinked W ht z1 z97
  ⟨ht, LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds, z1, z93, z97, AutomorphicRepresentationsGL.bernsteinZelevinsky_cuspidal_support, AutomorphicRepresentationsGL.casselmanUnramifiedClassification_of_zelevinsky W ht z1 z97 AutomorphicRepresentationsGL.bernsteinZelevinsky_cuspidal_support, AutomorphicRepresentationsGL.gk W ht z1 z93 z97, AutomorphicRepresentationsGL.adm⟩
theorem rec_out (S : SupercuspidalCorrespondenceExists) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι x.v)} (g : ρ.Good) :
    wc x (cl ρ) = chP x (rec' x _ ρ) := by
  obtain ⟨e, h⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 (LocalHarmonicAnalysis.LinkedSegments.cl_out (cl ρ)).symm
  exact congrArg (chP x) (((LocalCoefficients.recs S).1 x).iso ι _ e ρ _ g h).symm
theorem paramChar_rec_eq_sum_support (S : SupercuspidalCorrespondenceExists) {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) :
    chP x (rec' x _ ρ) = ((supp (cl ρ)).map (wc x)).sum := by
  have L := locP S
  have W := LocalCoefficients.wlf
  obtain ⟨β, σ, c, m⟩ := AutomorphicRepresentationsGL.Lc.emb_sc W L g
  have h : AutomorphicRepresentationsGL.Lc.IsCuspidalSupport (rec' x _ ρ) (∑ i, rec' x _ (σ i)) := ⟨n, ρ, β, σ, g, rfl, c, m.subquotient_of_embedding, rfl⟩
  have e := AutomorphicRepresentationsGL.Lc.cs_sup W L h
  have q : LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct (cl ρ) (List.ofFn fun i => cl (σ i)) := ⟨n, ρ, β, σ, g, rfl, ⟨fun i => (c i).1, rfl⟩, m.subquotient_of_embedding⟩
  have u : ∀ a ∈ List.ofFn (fun i => cl (σ i)), Cu a := List.forall_mem_ofFn_iff.2 fun i =>
    LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (AutomorphicRepresentationsGL.Lc.ne_B β i) (c i).1 (c i).2
  have a : chP x (∑ i, rec' x _ (σ i)) = ∑ i, chP x (rec' x _ (σ i)) :=
    map_sum (⟨⟨chP x, by simp [chP]⟩, paramChar_add⟩ : Par x →+ (G → ℂ)) _ Finset.univ
  rw [q.supp_eq_of_subquotient_supercuspidal u, ← paramChar_support, ← e, a, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => (rec_out S (c i).1).symm
end recs
theorem recS (_A : GaloisWeilCharacterProperties) : RecS := fun S _ =>
  ⟨fun _ _ _ _ _ g _ => recs.paramChar_rec_eq_sum_support S g, fun φ φ' =>
    ⟨recs.paramChar_eq_iff_support_eq φ φ', recs.chP_tenP φ φ', recs.paramChar_add φ φ', recs.isWeilChar_paramChar φ⟩⟩
end LocalLanglandsCorrespondence
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.ml
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {k K : Fld} [NumberField k] [NumberField K]

lemma hq_eq (χ : Hecke K) {Q : Ideal Zb} (hQ : Q.IsMaximal) : hq χ Q = chQ (PolarisedDeformation.pt K Q hQ) (χ.loc _) := by
  rw [hq, dif_pos hQ]

lemma heckeLocalChar_mul (χ ξ : Hecke K) {Q : Ideal Zb} (hQ : Q.IsMaximal) : hq (χ.mul ξ) Q = hq χ Q * hq ξ Q := by
  rw [hq_eq _ hQ, hq_eq _ hQ, hq_eq _ hQ, show (χ.mul ξ).loc _ = _ from BaseChangeAndInduction.localCharacter_mul _ _ _, LocalCoefficients.Loc.chQ_mul]
  rfl

lemma isCharacter_sum₂ (A : GaloisWeilCharacterProperties) (x : Pt) {ι : Type} (S : Finset ι) (f : ι → G → ℂ) (h : ∀ i ∈ S, ∃ m, IC x m (f i)) :
    ∃ m, IC x m (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simpa using (A x 0 0 0 0).2.2.1⟩
  | insert a S ha ih =>
    obtain ⟨m, hm⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨m', hm'⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    exact ⟨_, ((((A x m m' (f a) _).1 hm).2.2.2.2.1 hm').1)⟩

lemma exists_isWeilChar_restrict_induced_heckeLocalChar (A : GaloisWeilCharacterProperties) (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (hP : P.IsMaximal) {s : G} (hs : s ∈ Gal k) :
    ∃ m, IC (PolarisedDeformation.pt k P hP) m
      (restrictConjCharacter (PolarisedDeformation.pt k P hP).W s⁻¹ (induceCharacter (WW k (s • P)) (WW c.K (s • P)) (hq c.χ (s • P)))) := by
  have hQ : (s • P).IsMaximal := WeilDeligneTheory.max_smul s hP
  have o : WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt c.K (s • P) hQ) s := ⟨c.le, hs, rfl⟩
  have h1 : IC (PolarisedDeformation.pt c.K (s • P) hQ) 1 (hq c.χ (s • P)) := by
    rw [hq_eq c.χ hQ]
    have := ((A (PolarisedDeformation.pt c.K (s • P) hQ) 1 0 0 0).2.2.2.2.1 (c.χ.loc _) 1 (BaseChangeAndInduction.continuous_heckeChar_localChar c.χ _)).1
    exact ((A _ 1 0 _ 0).2.1 this).2.1
  obtain ⟨ρ, r1, r2⟩ := ClassFieldsTheory.X.isCh_relIndex_mul_indC (x := PolarisedDeformation.pt k (s • P) hQ) (y := PolarisedDeformation.pt c.K (s • P) hQ) ⟨c.le, rfl⟩ h1
  exact ⟨_, (o.back WeilDeligneTheory.weil (b := False) ⟨ρ, r1, fun h => h.elim, r2⟩).isWeilCharacter₂⟩

lemma reciprocityChar_apply_one (x : Pt) (μ : x.Kˣ →* ℂˣ) : chQ x μ 1 = 1 := by
  rw [chQ, subgroupExtendByZero_of_mem₂ _ (one_mem x.W)]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) ((congrArg μ (map_one (weilReciprocityMap x))).trans (map_one μ))

lemma R_one (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (hP : P.IsMaximal) : c.R P 1 = (k.relfinrank c.K : ℂ) := by
  rw [UnitaryHeckeCharacterOver.R]
  have h1 : ∀ t : Gal k ⧸ (Gal c.K).subgroupOf (Gal k),
      hq c.χ ((t.out : G)⁻¹ • P) ((t.out : G)⁻¹ * 1 * (t.out : G)) = 1 := fun t => by
    rw [mul_one, inv_mul_cancel, hq_eq c.χ (WeilDeligneTheory.max_smul _ hP), reciprocityChar_apply_one]
  obtain ⟨e1, e2⟩ := relfinrank_eq c.le
  have : ((Gal c.K).subgroupOf (Gal k)).FiniteIndex := ⟨by rw [← Subgroup.relIndex, ← e1]; exact e2⟩
  have := Fintype.ofFinite (Gal k ⧸ (Gal c.K).subgroupOf (Gal k))
  rw [finsum_congr h1, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, e1, Subgroup.relIndex,
    Subgroup.index, Nat.card_eq_fintype_card]
  simp

lemma res_one_ind (x y : Pt) (θ : G → ℂ) :
    restrictConjCharacter x.W 1⁻¹ (induceCharacter (WW x.k x.P) (WW y.k y.P) θ) = induceCharacter x.W y.W θ := funext fun g => by
  by_cases hg : g ∈ x.W
  · rw [restrictConjCharacter_of_mem hg]; simp
  · rw [restrictConjCharacter_of_not_mem hg, ClassFieldsTheory.X.ind_not hg]

lemma res_one_ind' (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (hP : P.IsMaximal) (θ : G → ℂ) :
    restrictConjCharacter (PolarisedDeformation.pt k P hP).W 1⁻¹ (induceCharacter (WW k P) (WW c.K P) θ) = induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt c.K P hP).W θ :=
  res_one_ind (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt c.K P hP) θ

theorem _root_.LocalLanglandsCorrespondence.mLoc (A : GaloisWeilCharacterProperties) : InducedLocalCharSum := by
  intro k _ c P hP
  have hV0 : (PolarisedDeformation.pt c.K P hP).v ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v := BaseChangeAndInduction.mem_placesOver₆.2 (PolarisedDeformation.ka.under_place_point c.le P hP)
  refine ⟨?_, fun ξ u hξ => ?_⟩
  · obtain ⟨s, hs, e⟩ := decomp c P hP
    obtain ⟨m, hm⟩ : ∃ m, IC (PolarisedDeformation.pt k P hP) m (c.R P) :=
      e ▸ isCharacter_sum₂ A _ _ _ fun w hw => exists_isWeilChar_restrict_induced_heckeLocalChar A c P hP (hs w hw).1
    have h1 := ((A _ m 0 _ 0).1 hm).1
    rw [R_one c P hP] at h1
    rwa [Nat.cast_injective h1]
  · choose s0 hs0 using exists_s c P hP
    let s : AutomorphicTensorProduct.Pl c.K → G := fun w => if w = (PolarisedDeformation.pt c.K P hP).v then 1 else s0 w
    have s1 : s (PolarisedDeformation.pt c.K P hP).v = 1 := if_pos rfl
    have hs : ∀ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v, s w ∈ Gal k ∧ (s w • P).under (𝓞 c.K) = w.asIdeal := by
      intro w hw
      by_cases h : w = (PolarisedDeformation.pt c.K P hP).v
      · rw [h, s1, one_smul]; exact ⟨one_mem _, rfl⟩
      · rw [show s w = s0 w from if_neg h]; exact hs0 w hw
    rw [decomp_of ⟨c.K, c.le, c.χ.mul ξ, u⟩ P hP s hs, decomp_of c P hP s hs]
    dsimp only
    generalize hVd : BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v = V at hV0 hs ⊢
    rw [← Finset.add_sum_erase V _ hV0, ← Finset.add_sum_erase V _ hV0, s1, one_smul,
      res_one_ind' c P hP, res_one_ind' c P hP, heckeLocalChar_mul _ _ hP]
    have : ∀ w ∈ V.erase (PolarisedDeformation.pt c.K P hP).v,
        hq (c.χ.mul ξ) (s w • P) = hq c.χ (s w • P) := fun w hw => by
      obtain ⟨hne, hwV⟩ := Finset.mem_erase.1 hw
      have hQ := WeilDeligneTheory.max_smul (s w) hP
      have hv : (PolarisedDeformation.pt c.K (s w • P) hQ).v = w := IsDedekindDomain.HeightOneSpectrum.ext (hs w hwV).2
      rw [hq_eq _ hQ, hq_eq _ hQ, show (c.χ.mul ξ).loc _ = _ from BaseChangeAndInduction.localCharacter_mul _ _ _,
        show BaseChangeAndInduction.lch ξ _ = 1 from hξ _ (by rw [hv, ← hVd] at *; exact BaseChangeAndInduction.mem_placesOver₆.1 hwV) (by rw [hv]; exact hne)]
      congr 1
      ext a
      simp [BaseChangeAndInduction.lch]
    rw [Finset.sum_congr rfl fun w hw => by rw [this w hw]]
    abel
end LocalLanglandsCorrespondence.ml
end
end
