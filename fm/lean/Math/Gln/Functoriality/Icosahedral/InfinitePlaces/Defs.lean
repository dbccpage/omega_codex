import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.RealPlaceInduction
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.ArtinArchimedeanExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open SymmetricPowerDeduction (RI)
abbrev ComplexParameter₃ : Type := Multiset (ℤ × ℂ)
abbrev RealParameter₂ : Type := Multiset (RI × ℝ)
def cjC (φ : ComplexParameter₃) : ComplexParameter₃ := φ.map fun a => (-a.1, a.2)
def tensorComplexParameter (φ ψ : ComplexParameter₃) : ComplexParameter₃ := φ.bind fun a => ψ.map (a + ·)
abbrev tensorRealParameter (φ ψ : RealParameter₂) : RealParameter₂ := SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ ψ
def artinRealParameter (a b : ℕ) : RealParameter₂ := Multiset.replicate a (.inl (false, 0), 0) + Multiset.replicate b (.inl (true, 0), 0)
def W5 : Prop := (∀ φ : RealParameter₂, tensorRealParameter φ {(.inl (false, 0), 0)} = φ) ∧ ∀ φ ψ, cjC (tensorComplexParameter φ ψ) = tensorComplexParameter (cjC φ) (cjC ψ)
theorem conj_tensorComplexParameter (φ ψ : ComplexParameter₃) : cjC (tensorComplexParameter φ ψ) = tensorComplexParameter (cjC φ) (cjC ψ) := by
  simp only [cjC, tensorComplexParameter, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  congr 1
  ext a : 1
  refine Multiset.map_congr rfl fun b _ => ?_
  simp [add_comm]
theorem tensorRealParameter_singleton (a b : RI × ℝ) : tensorRealParameter {a} {b} = (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2) :=
  (Multiset.singleton_bind ..).trans (Multiset.singleton_bind ..)
theorem tensorRealParameter_unit (φ : RealParameter₂) : tensorRealParameter φ {(.inl (false, 0), 0)} = φ := by
  induction φ using Multiset.induction_on with
  | empty => exact SymmetricPowerDeduction.Loc.zero_tensorParameter (l := WeilDeligneTheory.locR) _
  | cons a φ ih =>
    rw [← Multiset.singleton_add]
    refine (SymmetricPowerDeduction.Loc.add_tensorParameter (l := WeilDeligneTheory.locR) _ _ _).trans (congrArg₂ (· + ·) ?_ ih)
    refine (tensorRealParameter_singleton a _).trans ?_
    obtain ⟨c | c, x⟩ := a
    · show (({.inl (xor c.1 false, c.2 + 0)} : Multiset RI)).map _ = _
      simp
    · show (({.inr (c.1, c.2 + 0)} : Multiset RI)).map _ = _
      simp
theorem w5 : W5 := ⟨tensorRealParameter_unit, conj_tensorComplexParameter⟩
section
variable {k : Fld} [NumberField k]
def PhR (r : BaseChangeAndInduction.UnitaryCuspFormPair k) (v : RP k) : RealParameter₂ :=
  ∑ w : RP r.K with w.1.comap (incl r.le) = v.1, tensorRealParameter (r.a.f.parR w) (r.b.f.parR w) +
  ∑ w : CP r.K with w.1.comap (incl r.le) = v.1, weilInductionComplexReal (tensorComplexParameter (r.a.f.parC w) (r.b.f.parC w))
def ComplexParameterAt (r : BaseChangeAndInduction.UnitaryCuspFormPair k) (v : CP k) : ComplexParameter₃ :=
  ∑ t : r.K →+* ℂ with t.comp (incl r.le) = v.1.embedding, tensorComplexParameter (r.a.f.parameterAtEmbedding t) (r.b.f.parameterAtEmbedding t)
end
def ArchimedeanGammaRegrouping : Prop := ∀ (k : Fld) [NumberField k] (r : BaseChangeAndInduction.UnitaryCuspFormPair k) (χ : Hecke k) (q : RP k → Bool) (p : RP k → ℂ) (l : CP k → ℤ)
  (p' : CP k → ℂ), ArchimedeanWhittakerTheory.HasHeckeInfinityType χ (fun w => (q w).toNat) p l p' → ∃ (d : TotallyRealFunctoriality.Ba.InducedArchimedeanData r.K r.a.rk) (e : TotallyRealFunctoriality.Ba.InducedArchimedeanData r.K r.b.rk),
    TotallyRealFunctoriality.RealPlaceInduction.IsInducedFromArchimedeanData r.a.f d ∧ TotallyRealFunctoriality.RealPlaceInduction.IsInducedFromArchimedeanData (r.b.f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm r.le χ)) e ∧ TotallyRealFunctoriality.Rx.IsProportional₂ (TotallyRealFunctoriality.RealPlaceInduction.gD d e) fun s =>
      (∏ v, TotallyRealFunctoriality.Rx.gW (PhR r v) (q v) (s + p v)) * ∏ v, TotallyRealFunctoriality.RealPlaceInduction.H (ComplexParameterAt r v) (l v) (s + p' v)
def GammaFactorExactness : Prop := BaseChangeAndInduction.ForallCuspPairFamilies fun k _ _ _ _ _ p q =>
  (∀ v : RP k, (∀ a ∈ ∑ i, PhR (p i) v + ∑ j, PhR (q j) v, |a.2| < 1 / 2) → ∑ i, PhR (p i) v = ∑ j, PhR (q j) v) ∧
  ∀ v : CP k, (∀ a ∈ ∑ i, ComplexParameterAt (p i) v + ∑ j, ComplexParameterAt (q j) v, |a.2.re| < 1 / 2) → ∑ i, ComplexParameterAt (p i) v = ∑ j, ComplexParameterAt (q j) v
def BrG : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (ρ : Gal k →* Mat N ℂ), SolubleTowers.HasFiniteLevel₅ ρ →
  ∃ (J : Type) (_ : Fintype J) (m : J → ℤ) (K : J → Fld) (_ : ∀ i, NumberField (K i)) (χ : ∀ i, Gal (K i) →* ℂˣ),
    (∀ i, k ≤ K i ∧ SolubleTowers.HasFiniteLevel₅ (χ i)) ∧ ∀ g ∈ Gal k, WeilDeligneTheory.ch ρ g = ∑ i, (m i : ℂ) * induceCharacter (Gal k) (Gal (K i)) (subgroupExtendByZero₃ fun g => (χ i g : ℂ)) g
def InducedCharacterValues : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (χ : Gal K →* ℂˣ),
  (∀ τ : k →+* ℂ, induceCharacter (Gal k) (Gal K) (subgroupExtendByZero₃ fun g => (χ g : ℂ)) 1 =
    (Finset.univ.filter fun t : K →+* ℂ => t.comp (incl h) = τ).card) ∧
  (∀ v : RP k, (Finset.univ.filter fun t : K →+* ℂ => t.comp (incl h) = v.1.embedding).card =
    (Finset.univ.filter fun w : RP K => w.1.comap (incl h) = v.1).card +
      2 * (Finset.univ.filter fun w : CP K => w.1.comap (incl h) = v.1).card) ∧
  (∀ w : RP K, ∃ c : Gal K, IsConjAt K w.1 c) ∧
  ∀ (v : RP k) (c : Gal k) (cw : RP K → Gal K), IsConjAt k v.1 c → (∀ w, IsConjAt K w.1 (cw w)) →
    induceCharacter (Gal k) (Gal K) (subgroupExtendByZero₃ fun g => (χ g : ℂ)) c = ∑ w : RP K with w.1.comap (incl h) = v.1, (χ (cw w) : ℂ)
def ArtinEulerFactors : Prop := ∀ (k : Fld) [NumberField k] (θ : G → ℂ) (A : AutomorphicTensorProduct.Isob k), SolubleTowers.MatchesAlmostEverywhere₂ A θ →
  ∀ (J : Type) [Fintype J] (m : J → ℤ) (K : J → Fld) [∀ i, NumberField (K i)] (h : ∀ i, k ≤ K i) (χ : ∀ i, Gal (K i) →* ℂˣ)
    (η : ∀ i, Hecke (K i)), (∀ i, SolubleTowers.HasFiniteLevel₅ (χ i) ∧ IsArt (χ i) (η i)) →
    (∀ g ∈ Gal k, θ g = ∑ i, (m i : ℂ) * induceCharacter (Gal k) (Gal (K i)) (subgroupExtendByZero₃ fun g => (χ i g : ℂ)) g) →
    ∀ᶠ v in cofinite, eulerPolynomial₂ (satI A v) * ∏ i, CMBaseChange.inducedEulerFactor (h i) (CMBaseChange.heckeCharIsobaric (η i)) v ^ (-m i).toNat =
      ∏ i, CMBaseChange.inducedEulerFactor (h i) (CMBaseChange.heckeCharIsobaric (η i)) v ^ (m i).toNat
def ArtinInfiniteComponents : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (ρ : Gal k →* Mat N ℂ) (A : AutomorphicTensorProduct.Isob k), SolubleTowers.HasFiniteLevel₅ ρ → SolubleTowers.MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ) →
  (∀ (w : RP k) (c : Gal k), IsConjAt k w.1 c → ∃ a b : ℕ, a + b = N ∧ (ρ c).trace = a - b ∧
    realParameterOfSum A w = Multiset.replicate a (.inl (false, 0), 0) + Multiset.replicate b (.inl (true, 0), 0)) ∧
  ∀ w, coI A w = Multiset.replicate N 0
end IcosahedralArtin.ArtinArchimedeanExactness
end
