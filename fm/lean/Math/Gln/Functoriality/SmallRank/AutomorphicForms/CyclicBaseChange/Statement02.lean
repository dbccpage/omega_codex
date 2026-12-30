import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.Statements.CMFields.BaseChange
import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.SpectralStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonInvariantTypes
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA TwS WhittakerFamily ArchFE GoodAt IsExactInductionWithConstants QuadraticTowerSquare)
abbrev Q0 : Fld := MaassForm.RatAsTotallyRealField.K
theorem rationals_le (k : Fld) : Q0 ≤ k := bot_le
def ForAllComplexCyclicSteps (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → Prop) : Prop :=
  Cyc fun k k' _ _ d s σ η C => (IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k')) → P k k' d s σ η C
inductive Tw : Fld → Fld → Prop
  | refl (k : Fld) : Tw k k
  | step (k k' k'' : Fld) [NumberField k'] [NumberField k''] (d : ℕ) (s σ η) (C : CycExt k' k'' d s σ η) :
      Tw k k' → d.Prime → Tw k k''
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
def AllAutomorphicInduction (h : k ≤ k') : Prop := ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction h {b}
def AllUnitaryCuspFormsHaveBaseChange (h : k ≤ k') : Prop := ∀ a : CF k, a.f.Unitary → HasBaseChange h {a}
def ov2 (k : Fld) [NumberField k] (p p' : AutomorphicTensorProduct.Pl Q0) : Finset (AutomorphicTensorProduct.Pl k) := ov (rationals_le k) p ∪ ov (rationals_le k) p'
def TemperedAtInfinityOfSupercuspidal (k : Fld) [NumberField k] : Prop := ∃ (N : Fld) (_ : NumberField N), k ≤ N ∧ ∀ p p' : AutomorphicTensorProduct.Pl Q0, p ≠ p' →
  SplitIn (rationals_le N) p → SplitIn (rationals_le N) p' → ∀ (n : ℕ) (ρ : Cusp k (Fin n)) t l, 2 ≤ n →
  IsTotallyComplex k ∨ Odd n → TwS (ov2 k p p') t ρ l → TpA ρ
def HalfIntegralSupportExponents (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : Prop := ∀ c ∈ isobaricSupport A v, ∃ m : ℤ, Ex c (m / 2)
def HalfIntegralInfinityType (A : Isob k) : Prop := ∀ φ, ∀ p ∈ isobaricInfinitesimalCharacter A φ, ∃ m : ℤ, p.re = m / 2
def IsCyclicBaseChangePair (h : k ≤ k') (η : Hecke k) (d : ℕ) (hn : 0 < n) (ρ : Cusp k (Fin n)) (T : Cusp k' (Fin n)) (c : AutomorphicTensorProduct.Pl k → ℂ) : Prop :=
  ρ.Unitary ∧ T.Unitary ∧ WBC h {cf ρ hn} {cf T hn} ∧ IsExactAtSplitPlaces h {cf ρ hn} {cf T hn} ∧
  (∀ v, c v ≠ 0) ∧ (∀ᶠ v in cofinite, c v = 1) ∧
  (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov h v, gam (localComponentClass T w) (ch (cN h w χ)) (ψv w) s)
     fun s => c v * ∏ j ∈ Finset.range d, gam (localComponentClass ρ v) (ch (χ * lch η v ^ j)) (ψv v) s) ∧
  ∀ (x y : ℂ → ℂ) (x' y' : ℕ → ℂ → ℂ), RankinSelbergTheory.Gam T ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (Hecke.one k))) x y →
    (∀ j : ℕ, j < d → RankinSelbergTheory.Gam (ρ.tw (η.pow j)) ((Hecke.one k).cusp.tw (Hecke.one k)) (x' j) (y' j)) →
    ∀ s, (∏ᶠ v, c v) * x s * ∏ j ∈ Finset.range d, y' j s = (∏ j ∈ Finset.range d, x' j s) * y s
def IsSplitOrSphericalAt (h : k ≤ k') (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : Prop := SplitIn h v ∨ SphI A v
def DwI (h : k ≤ k') (A : Isob k) (w : AutomorphicTensorProduct.Pl k') : Multiset (Cl (ptV k' w)) := A.bind fun a => CyclicBaseChange₃.BaseChangeLocalDatum h a w
end
def FieldX : Prop := ∀ (F K L : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] (h : F ≤ K), K ≤ L → SolStep F L →
  ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (k K₁ K₂ M : Fld) (_ : NumberField k) (_ : IsCMField k) (_ : NumberField K₁) (_ : NumberField K₂)
    (_ : NumberField M) (s₁ : _) (σ₁ : _) (η₁ : _) (C₁ : CycExt K K₁ 2 s₁ σ₁ η₁) (s₂ : _) (σ₂ : _) (η₂ : _)
    (C₂ : CycExt K₁ K₂ 2 s₂ σ₂ η₂), Base k ∧ IsTotallyComplex K₁ ∧ Tw K₂ M ∧ Tw k M ∧ GalOver k M ∧
    (∀ w, und h w ∈ B → SplitIn C₁.le w) ∧ ∀ w₁, und h (und C₁.le w₁) ∈ B → SplitIn C₂.le w₁
def TemperedIffHalfIntegral : Prop := ∀ (k : Fld) [NumberField k] (π : CF k), π.f.Unitary → (TpA π.f ↔ HalfIntegralInfinityType {π}) ∧
  (IsTotallyComplex k → (TensorProductLocalParameters.TpI π ↔ HalfIntegralInfinityType {π})) ∧ ∀ v, (TensorProductLocalParameters.TpF π v ↔ HalfIntegralSupportExponents {π} v)
def WeakBaseChangeInfinitesimalCharacter : Prop := ForAllComplexCyclicSteps fun k k' _ _ _ _ _ _ C => ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl C.le))) ∧ (IsTotallyComplex k → IsWeakAutomorphicInduction C.le A' A →
    ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = φ), isobaricInfinitesimalCharacter A' φ')
def UPo : Prop := ForAllComplexCyclicSteps fun k k' _ _ _ _ _ _ C => ∀ (n : ℕ) (hn : 0 < n) (ρ : Cusp k (Fin n)) (v v' : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType v n)
  (t' : SimpleTraceFormula.SimpleSupercuspidalType v' n) l l', IsTotallyComplex k ∨ Odd n → ρ.Unitary → v ≠ v' → SplitIn C.le v → SplitIn C.le v' →
  t.In (ρ.loc v) l → t'.In (ρ.loc v') l' → ∃ T : Cusp k' (Fin n), T.Unitary ∧ WBC C.le {cf ρ hn} {cf T hn} ∧
    IsExactAtSplitPlaces C.le {cf ρ hn} {cf T hn} ∧ ∀ u w (e : AdelicSymplecticBasics.Fv k u ≃+* AdelicSymplecticBasics.Fv k' w), IsSplitCompletionIso (incl C.le) u w e →
      IsIsomorphicRep (ρ.loc u) ⟨(T.loc w).Y, (T.loc w).π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)⟩
def TemperedCyclicDescent : Prop := ForAllComplexCyclicSteps fun k k' _ _ _ _ _ _ _ => TemperedAtInfinityOfSupercuspidal k' → TemperedAtInfinityOfSupercuspidal k
def TemperedFromInduction : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (M : Fld) [NumberField M] (h : k ≤ M), (∀ b : CF M, b.f.Unitary →
  ∃ A, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h {b} A ∧ ExactInductionAtSplit h {b} A ∧ (HalfIntegralInfinityType A → HalfIntegralInfinityType {b})) → TemperedAtInfinityOfSupercuspidal M
def CyclicInductionLocalCompatibility : Prop := Cyc fun k k' _ _ d _ _ η C => ∀ (b : CF k') (n : ℕ) (hn : 0 < n) (ρ : Cusp k (Fin n)) T c, b.f.Unitary →
  IsCyclicBaseChangePair C.le η d hn ρ T c → ∀ PK PdK εK, RankinSelbergTheory.AreFiniteLocalFactors T b.f PK PdK εK → ∀ v, GoodAt C.le b v →
  ∀ (P Pd : Cl (ptV k v) → Polynomial ℂ) (ε : Cl (ptV k v) → ℂ → ℂ),
    (∀ a ∈ Ai.Dat C.le η d b v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ρ.loc v) a.out.2 (ψv v) (P a) (Pd a) (ε a)) → ∀ s,
      ((Ai.Dat C.le η d b v).map fun a => evq v (P a) s).prod = ∏ w ∈ ov C.le v, evq w (PK w) s ∧
      ((Ai.Dat C.le η d b v).map fun a => evq v (Pd a) s).prod = ∏ w ∈ ov C.le v, evq w (PdK w) s ∧
      c v ^ b.rk * ((Ai.Dat C.le η d b v).map fun a => ε a s).prod = ∏ w ∈ ov C.le v, εK w s
def CyclicInductionMonomialFactors : Prop := Cyc fun k k' _ _ d _ _ η C => ∀ (b : CF k') (n : ℕ) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType v n), b.f.Unitary →
  n.Coprime d → b.rk < n → ∃ (C₀ : ℂ) (f : ℤ), C₀ ≠ 0 ∧ ∀ (ρ : Cusp k (Fin n)) T c l, IsCyclicBaseChangePair C.le η d hn ρ T c → t.In (ρ.loc v) l →
  ∀ PK PdK εK, RankinSelbergTheory.AreFiniteLocalFactors T b.f PK PdK εK → (∀ w ∈ ov C.le v, PK w = 1 ∧ PdK w = 1) ∧
    ∀ s, ∏ w ∈ ov C.le v, εK w s = c v ^ b.rk * C₀ * (l * (SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ f
def CyclicInductionLocalIrreducibility : Prop := Cyc fun k k' _ _ d _ _ η C => ∀ (b : CF k') (v : AutomorphicTensorProduct.Pl k), b.f.Unitary → GoodAt C.le b v →
  IrrM (ψv v) (Ai.Dat C.le η d b v)
def ArchAt {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (η : Hecke k) (d : ℕ) : Prop :=
  ∀ (b : CF k') (n : ℕ) (hn : 0 < n), b.f.Unitary → n + 1 = d * b.rk →
  ∃ (ω : Hecke k) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)) (α : ℝ) (C₀ : ℂ), UH ω ∧ WhittakerFamily ω 𝒲 ∧ 0 ≤ α ∧ α < 1 / 2 ∧ C₀ ≠ 0 ∧
    (∀ v, GoodAt h b v → ccM ((Ai.Dat h η d b v).bind supp) = lch ω v) ∧
    ∀ (ρ : Cusp k (Fin n)) T c x y, IsCyclicBaseChangePair h η d hn ρ T c → TpA ρ → RankinSelbergTheory.Gam T b.f x y → ∃ g, ArchFE 𝒲 ρ α g ∧
      ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s ∧ (∏ᶠ v, c v) ^ b.rk * x s = C₀ * g s * y s
def ArchInductionComplex : Prop := Cyc fun k _ _ _ d _ _ η C => IsTotallyComplex k → ArchAt C.le η d
def QuadraticArchimedeanCompatibility : Prop := Cyc fun _ k' _ _ d _ _ η C => d = 2 → IsTotallyComplex k' → ArchAt C.le η d
def AIo : Prop := ForAllComplexCyclicSteps fun k _ _ _ _ _ _ _ C => TemperedAtInfinityOfSupercuspidal k → AllAutomorphicInduction C.le
def BaseChangeMonomialFactors : Prop := ForAllComplexCyclicSteps fun k k' _ _ _ _ _ _ C => ∀ (A : Isob k) (n : ℕ) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl k), AutomorphicTensorProduct.Unit A → 2 ≤ n →
  rank A = n + 1 → (SplitIn C.le v → SphI A v) → ∃ (t : ∀ w : AutomorphicTensorProduct.Pl k', SimpleTraceFormula.SimpleSupercuspidalType w n) (C₀ : ℂ) (f : AutomorphicTensorProduct.Pl k' → ℤ), C₀ ≠ 0 ∧
  ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c (l : AutomorphicTensorProduct.Pl k' → ℂ), IsExactInductionWithConstants C.le (cf τ hn) X c → (∀ w ∈ ov C.le v, (t w).In (τ.loc w) (l w)) →
  ∀ (Q Qd : CF k → CF k → Polynomial ℂ) (ε : CF k → CF k → ℂ → ℂ),
    (∀ σ ∈ X, ∀ a ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc v) (a.f.loc v) (ψv v) (Q σ a) (Qd σ a) (ε σ a)) →
    (∀ σ ∈ X, ∀ a ∈ A, Q σ a = 1 ∧ Qd σ a = 1) ∧ ∀ s, c v ^ (n + 1) * (X.map fun σ => (A.map fun a => ε σ a s).prod).prod =
      C₀ * ∏ w ∈ ov C.le v, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f w
def BaseChangeLocalIrreducibility : Prop := Cyc fun _ k' _ _ _ _ _ _ C => ∀ A (w : AutomorphicTensorProduct.Pl k'), AutomorphicTensorProduct.Unit A → IsSplitOrSphericalAt C.le A (und C.le w) →
  IrrM (ψv w) (DwI C.le A w)
def ArchBAt {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') : Prop := ∀ (A : Isob k) (n : ℕ) (hn : 0 < n), AutomorphicTensorProduct.Unit A → rank A = n + 1 →
  ∃ (ω : Hecke k') (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k' (n + 1) → ℂ)) (α : ℝ) (C₀ : ℂ), UH ω ∧ WhittakerFamily ω 𝒲 ∧ 0 ≤ α ∧ α < 1 / 2 ∧ C₀ ≠ 0 ∧
    (∀ w, IsSplitOrSphericalAt h A (und h w) → ccM ((DwI h A w).bind supp) = lch ω w) ∧
    ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c G, IsExactInductionWithConstants h (cf τ hn) X c → TpA τ → IsIsobaricArchimedeanGamma X A G → ∃ g, ArchFE 𝒲 τ α g ∧
      (∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s) ∧ MeromorphicEq G fun s => (∏ᶠ v, c v) ^ (n + 1) * C₀ * g s
def ArchBaseChangeComplex : Prop := Cyc fun k _ _ _ _ _ _ _ C => IsTotallyComplex k → ArchBAt C.le
def ArchBaseChangeQuadratic : Prop := Cyc fun _ k' _ _ d _ _ _ C => d = 2 → IsTotallyComplex k' → ArchBAt C.le
def BaseChangeOfAutomorphicInduction : Prop := ForAllComplexCyclicSteps fun _ k' _ _ _ _ _ _ C => TemperedAtInfinityOfSupercuspidal k' → AllAutomorphicInduction C.le → AllUnitaryCuspFormsHaveBaseChange C.le
def LocEx : Prop := Cyc fun k k' _ _ _ _ _ _ C => IsTotallyComplex k → AllAutomorphicInduction C.le → AllUnitaryCuspFormsHaveBaseChange C.le → ∀ (A : Isob k) (A' : Isob k'),
  AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → ∀ w, HalfIntegralSupportExponents A (und C.le w) ↔ HalfIntegralSupportExponents A' w
def AnK : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (k' : Fld) [NumberField k'] [IsCMField k'] s σ η (C : CycExt k k' 2 s σ η), IsUnramifiedCMField k' →
  ∀ (X : Isob k) (δ : ℝ), AutomorphicTensorProduct.Unit X → 0 < δ → (∀ᶠ v in cofinite, ∀ α ∈ satI X v, ‖α‖ ≤ SymplecticTransfer.qv v ^ δ) → ∃ s : ℝ, s < 1 + 4 * δ ∧
    (Summable fun v => ‖DirichletSeriesPositivity.trPow (satI X v) 1‖ ^ 4 * (SymplecticTransfer.qv v : ℝ) ^ (-s)) ∧
    Summable fun v : {v // ¬ SplitIn C.le v} => ‖DirichletSeriesPositivity.trPow (satI X v.1) 2‖ ^ 2 * (SymplecticTransfer.qv v.1 : ℝ) ^ (-s)
def ChiE : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (M : Fld) [NumberField M] (h : k ≤ M), GalOver k M →
  ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s : _) (σ : _) (η : _) (C : CycExt k k' 2 s σ η) (ϑ : Hecke M) (r : ℕ),
    IsUnramifiedCMField k' ∧ 0 < r ∧ (∀ a, ϑ.χ a ^ r = 1) ∧ ¬ Summable fun v : {v : AutomorphicTensorProduct.Pl k // SplitIn h v ∧ ¬ SplitIn C.le v ∧
      ∀ w ∈ ov h v, ∀ w' ∈ ov h v, w ≠ w' → (lch ϑ w (SymplecticTransfer.unif w) : ℂ) ^ 2 ≠ (lch ϑ w' (SymplecticTransfer.unif w') : ℂ) ^ 2} =>
      (SymplecticTransfer.qv v.1 : ℝ)⁻¹
def Del109 : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (M : Fld) [NumberField M] (h : k ≤ M), GalOver k M → AllAutomorphicInduction h →
  ∀ b : CF M, b.f.Unitary → b.rk ≤ 5 → ∀ A, AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction h {b} A → CMBaseChange.IsTemperedAlmostEverywhere₃ A
def Core : Prop := ∀ (F K L : Fld) [NumberField F] [IsTotallyReal F] [NumberField K], F ≤ K → K ≤ L → SolStep F L →
  ∀ π : CF K, π.f.Unitary → π.rk ≤ 5 → HalfIntegralInfinityType {π} ∧ ∀ w, HalfIntegralSupportExponents {π} w
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.E8
open WeilDeligneTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
theorem nat_small (x : Pt) : ∃ c : ℕ, c ≠ 0 ∧ ‖(c : x.K)‖ < 1 := by
  refine ⟨Ideal.absNorm x.v.asIdeal, ?_, ?_⟩
  · simpa [Ideal.absNorm_eq_zero_iff] using x.v.ne_bot
  · have m : ((Ideal.absNorm x.v.asIdeal : ℕ) : 𝓞 x.k) ∈ x.v.asIdeal := Ideal.absNorm_mem _
    have h := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := x.k) x.v _).2 m
    have e := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := x.k) x.v
      ((Ideal.absNorm x.v.asIdeal : ℕ) : x.k)
    have e2 : ((Ideal.absNorm x.v.asIdeal : ℕ) : x.K) = algebraMap x.k x.K ((Ideal.absNorm x.v.asIdeal : ℕ) : x.k) :=
      (map_natCast _ _).symm
    rw [Valued.toNormedField.norm_lt_one_iff, e2]
    have h' : (IsDedekindDomain.HeightOneSpectrum.valuation x.k x.v) ((Ideal.absNorm x.v.asIdeal : ℕ) : x.k) < 1 := by
      simpa using h
    exact (show Valued.v ((algebraMap x.k x.K) ((Ideal.absNorm x.v.asIdeal : ℕ) : x.k)) = _ from e).trans_lt h'

theorem unit_pow_ne (x : Pt) (e : x.K ≃+* x.K) (he : e ≠ RingEquiv.refl _) {N : ℕ} (hN : 0 < N) :
    ∃ u : x.Kˣ, ‖(u : x.K)‖ = 1 ∧ (Units.map e.toRingHom.toMonoidHom u) ^ N ≠ u ^ N := by
  obtain ⟨c, c0, c1⟩ := nat_small x
  obtain ⟨y, hy⟩ : ∃ y, e y ≠ y := by
    by_contra! H
    exact he (RingEquiv.ext H)
  have cK : (c : x.K) ≠ 0 := Nat.cast_ne_zero.2 c0
  have t0 : Tendsto (fun M : ℕ => (c : x.K) ^ M) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one c1
  have ta := t0.mul_const y
  have tb := t0.mul_const (e y)
  rw [zero_mul] at ta tb
  have tr : Tendsto (fun M : ℕ => (1 + (c : x.K) ^ M * e y) / (1 + (c : x.K) ^ M * y)) atTop (𝓝 1) := by
    have := (tb.const_add 1).div (ta.const_add 1) (by simp)
    simp only [add_zero, div_one] at this
    exact this
  set R : Finset x.K := (Polynomial.nthRoots N (1 : x.K)).toFinset.erase 1 with hR
  have e1 : ∀ᶠ M : ℕ in atTop, (1 + (c : x.K) ^ M * e y) / (1 + (c : x.K) ^ M * y) ∈ ((R : Set x.K))ᶜ :=
    tr.eventually (R.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [hR]))
  have e2 : ∀ᶠ M : ℕ in atTop, ‖(c : x.K) ^ M * y‖ < 1 := by
    have := ta.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨M, h1, h2⟩ := (e1.and e2).exists
  set a := (c : x.K) ^ M * y with ha
  set b := (c : x.K) ^ M * e y with hb
  have n1 : ‖1 + a‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h2.ne')]
    simp only [norm_one]; exact max_eq_left h2.le
  have a0 : 1 + a ≠ 0 := fun z => by rw [z, norm_zero] at n1; exact zero_ne_one n1
  refine ⟨Units.mk0 (1 + a) a0, n1, fun E => ?_⟩
  have E1 := congrArg Units.val E
  have eu : e (1 + a) = 1 + b := by simp [ha, hb]
  simp only [Units.val_pow_eq_pow_val, Units.coe_map, Units.val_mk0] at E1
  have E2 : (1 + b) ^ N = (1 + a) ^ N := by
    rw [← eu]; exact E1
  have r1 : ((1 + b) / (1 + a)) ^ N = 1 := by
    rw [div_pow, E2, div_self (pow_ne_zero _ a0)]
  have r2 : (1 + b) / (1 + a) = 1 := by
    by_contra ne
    refine h1 ?_
    rw [hR]
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Multiset.mem_toFinset, Set.mem_singleton_iff]
    exact ⟨(Polynomial.mem_nthRoots hN).2 r1, ne⟩
  have r3 : b = a := by
    have := (div_eq_one_iff_eq a0).1 r2
    exact add_left_cancel this
  exact hy (mul_left_cancel₀ (pow_ne_zero M cK) r3)

theorem chr_unit (x : Pt) (e : x.K ≃+* x.K) (he : e ≠ RingEquiv.refl _) {N : ℕ} (hN : 0 < N) :
    ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ ∃ u : x.Kˣ, ‖(u : x.K)‖ = 1 ∧ χ (Units.map e.toRingHom.toMonoidHom u) ^ N ≠ χ u ^ N := by
  obtain ⟨u, hu, hne⟩ := unit_pow_ne x e he hN
  set h : x.Kˣ := (Units.map e.toRingHom.toMonoidHom u) ^ N / u ^ N
  have h1 : h ≠ 1 := fun e1 => hne (div_eq_one.1 e1)
  obtain ⟨χ, hc, hχ⟩ := BaseChangeAndInduction.CyclicBaseChange₃.exists_chr_ne h h1
  refine ⟨χ, hc, u, hu, fun e2 => hχ ?_⟩
  simp only [h, map_div, map_pow, e2, div_self']
section
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}
def twS (θ : (Fv K v)ˣ →* ℂˣ) (h1 : ∀ᶠ g : GLv (Fin n) v in 𝓝 1, θ (GeneralLinearGroup.det g) = 1) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) : SimpleTraceFormula.SimpleSupercuspidalType v n where
  J := t.J
  χ a := t.χ a * (θ (GeneralLinearGroup.det a) : ℂ)
  g := t.g
  op := t.op
  cpt := t.cpt
  mul := fun a ha b hb => by
    rw [t.mul a ha b hb, map_mul, map_mul, Units.val_mul]; ring
  one := by
    filter_upwards [t.one, h1] with a e1 e2
    rw [e1, e2]; simp
  le := t.le
  cen := t.cen
  nrm := fun a => ⟨(t.nrm a).1, fun ha => by
    have : GeneralLinearGroup.det (t.g⁻¹ * a * t.g) = GeneralLinearGroup.det a := by
      simp [map_mul, mul_comm]
    rw [(t.nrm a).2 ha, this]⟩
  det := t.det
  pow := t.pow
  cusp := fun c hb x => by
    obtain ⟨u, hu, e1, e2⟩ := t.cusp c hb x
    have du : GeneralLinearGroup.det u = 1 := Units.ext (SymplecticTransfer.mem_unipotentRadicalGL.1 hu).det
    have : GeneralLinearGroup.det (x * u * x⁻¹) = 1 := by
      simp [map_mul, du]
    refine ⟨u, hu, e1, ?_⟩
    rw [this]; simpa using e2
  ell := t.ell
  int := fun x h => t.int x fun a ha e1 => by
    have e2 := h a ha e1
    have dd : GeneralLinearGroup.det (x * a * x⁻¹) = GeneralLinearGroup.det a := by
      simp [map_mul]
    rw [dd] at e2
    exact mul_right_cancel₀ (Units.ne_zero _) e2
end
end UnitaryConverseTheorem.SolubleBaseChangeInduction.E8
end
end
