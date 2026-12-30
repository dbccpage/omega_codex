import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.LocalDefs
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev AdelicOddUnitary (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := GG n (AdeleRingProduct E)
abbrev AdelicEvenUnitary (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := EvenUnitaryGroup n (AdeleRingProduct E)
abbrev RealOddUnitary (n : ℕ) := UnitaryWhittaker.UC (OddFormMatrix n ℂ)
def rationalPointsToAdelic₂ : GG n E →* AdelicOddUnitary E n := oddUnitaryMap (φK E) φK_star
def pV (v : V E) : AdelicOddUnitary E n →* LocalOddUnitary n v := oddUnitaryMap (prA v) (adeleProjection_star v)
def evenFinitePlaceProjection (v : V E) : AdelicEvenUnitary E n →* LocalEvenUnitary n v := mapH (prA v) (adeleProjection_star v)
def archimedeanProjection (w : AutomorphicRepresentationsGL.CP E) : AdelicOddUnitary E n →* RealOddUnitary n := oddUnitaryMap (eC w) (eC_map_star w)
def finitePlaceInclusion (v : V E) (g : LocalOddUnitary n v) : AdelicOddUnitary E n := Classical.epsilon fun y =>
  pV v y = g ∧ (∀ v' ≠ v, pV v' y = 1) ∧ ∀ w, archimedeanProjection w y = 1
def archimedeanInclusion₂ (w : AutomorphicRepresentationsGL.CP E) (g : RealOddUnitary n) : AdelicOddUnitary E n := Classical.epsilon fun y =>
  archimedeanProjection w y = g ∧ (∀ w' ≠ w, archimedeanProjection w' y = 1) ∧ ∀ v, pV v y = 1
def FiniteAdelicSubgroup (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Subgroup (AdelicOddUnitary E n) := ⨅ w, (archimedeanProjection w).ker
def ArchimedeanUnitarySubgroup (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Subgroup (AdelicOddUnitary E n) := ⨅ v, (pV v).ker
def mA (a : AutomorphicRepresentationsGL.GA E (Fin n)) : AdelicEvenUnitary E n := mH (jG a)
def ΓG (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Subgroup (AdelicOddUnitary E n) := rationalPointsToAdelic₂.range
def 𝒩G (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Set (Subgroup (AdelicOddUnitary E n)) :=
  {U | ∃ j, 1 ≤ j ∧ j ≤ n ∧ U = UQ n j (AdeleRingProduct E)}
structure UnramifiedTraceCharacter (E : Type) [Field E] [NumberField E] [IsCMField E] where
  χ : AddChar (AdeleRingProduct E) ℂ
  ps : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ
  cj : ∀ x, χ (star x) = χ x
  loc : ∀ w : Pl E, AddChar (Fv E w) Circle
  loc_eq : ∀ w x, χ (0, AutomorphicRepresentationsGL.upd w 0 x) = loc w x
  triv : ∀ w x, ‖x‖ ≤ 1 → loc w x = 1
  unram : ∀ᶠ w in cofinite, Unram w (loc w)
abbrev UnramifiedTraceCharacter.at (ψ : UnramifiedTraceCharacter E) (v : V E) : Psi v := fun w => ψ.loc w.1
open Classical in
def UnramifiedTraceCharacter.re (ψ : UnramifiedTraceCharacter E) (w : AutomorphicRepresentationsGL.CP E) (g : RealOddUnitary n) : ℂ := ψ.χ ((0, Pi.single w (whittakerArgument (A := ℂ) g)), 0)
structure BorelRadicalQuotientMeasure (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) where
  μ : Measure (AdelicOddUnitary E n)
  haar : μ.IsHaarMeasure
  D : Set (AdelicOddUnitary E n)
  fd : IsSubgroupFundamentalDomain (ΓG E n) D μ
  ν : Measure (OddUnitaryBorelRadical n (AdeleRingProduct E))
  F : Set (OddUnitaryBorelRadical n (AdeleRingProduct E))
  q : IsQ (ΓG E n) _ ν F
def Wφ (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (φ : AdelicOddUnitary E n → ℂ) (g : AdelicOddUnitary E n) : ℂ :=
  ∫ u in m.F, φ (u.1 * g) * ψ.χ (whittakerArgument u.1) ∂m.ν
abbrev Rep (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := Submodule ℂ (AdelicOddUnitary E n → ℂ)
def IsCusp (m : BorelRadicalQuotientMeasure E n) (σ : Rep E n) : Prop := CuspRep (ΓG E n) (𝒩G E n) m.μ m.D σ
def Generic (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (σ : Rep E n) : Prop := ∃ φ ∈ σ, Wφ ψ m φ 1 ≠ 0
def Contains {H : Type} [Group H] [TopologicalSpace H] (m : BorelRadicalQuotientMeasure E n) (σ : Rep E n) (σ₀ : URep H)
    (j : H → AdelicOddUnitary E n) : Prop :=
  ∃ φ ∈ σ, ∃ u : σ₀.E, u ≠ 0 ∧ ∀ g, ∫ x in m.D, φ (x * j g) * starRingEnd ℂ (φ x) ∂m.μ = σ₀.co u u g
abbrev WMs (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := ∀ v : V E, Submodule ℂ (LocalOddUnitary n v → ℂ)
def IsPureTensorOddUnitary (𝒲 : WMs E n) (W : ∀ v : V E, LocalOddUnitary n v → ℂ) : Prop := (∀ v, W v ∈ 𝒲 v) ∧ ∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (W v)
def IsFiniteSmooth (φ : AdelicOddUnitary E n → ℂ) : Prop := IsOpen {h : FiniteAdelicSubgroup E n | rt h.1 φ = φ}
def IsComp (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (σ : Rep E n) (𝒲 : WMs E n) : Prop :=
  (∀ v, IsUnitaryWhittakerModel (ψ.at v) (𝒲 v)) ∧ (∀ᶠ v in cofinite, ∃ W ∈ 𝒲 v, IsNormalizedSphericalOddUnitary W) ∧
  ∀ φ ∈ σ, IsFiniteSmooth φ → ∀ g ∈ ArchimedeanUnitarySubgroup E n, (fun h : FiniteAdelicSubgroup E n => Wφ ψ m φ (g * h.1)) ∈ Submodule.span ℂ
    {P | ∃ W, IsPureTensorOddUnitary 𝒲 W ∧ P = fun h : FiniteAdelicSubgroup E n => ∏ᶠ v, W v (pV v h.1)}
def atO (w : Pl E) : Ov (orb w) := ⟨w, by simp [orb]⟩
structure Sigma0 (ψ : UnramifiedTraceCharacter E) (n : ℕ) (κ : ℝ) where
  re : AutomorphicRepresentationsGL.CP E → URep (RealOddUnitary n)
  decay : ∀ w, UnitaryWhittaker.Decay (re w) κ
  gen : ∀ w, UnitaryWhittaker.Gen (re w) (OddUnitaryBorelRadical n ℂ) (ψ.re w)
  S1 : Finset (Pl E)
  ne : S1.Nonempty
  sp : ∀ w ∈ S1, cP w ∉ S1
  τ0 : ∀ w : Pl E, AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w))
  sc : ∀ w ∈ S1, AutomorphicRepresentationsGL.SC (τ0 w)
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E}
open Classical in
def Sigma0.S (σ0 : Sigma0 ψ n κ) : Finset (Pl E) := σ0.S1 ∪ σ0.S1.image cP
def InT (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (σ : Rep E n) (𝒲 : WMs E n) (z : Pl E → ℂ) : Prop :=
  IsCusp m σ ∧ Generic ψ m σ ∧ IsComp ψ m σ 𝒲 ∧ (∀ w, Contains m σ (σ0.re w) (archimedeanInclusion₂ w)) ∧
  ∀ w ∈ σ0.S1, IsIsomorphicViaPlace (atO w) (𝒲 (orb w)) ((σ0.τ0 w).tw (z w))
def monomialTwistFactor (σ0 : Sigma0 ψ n κ) (k : Pl E → ℤ) (z : Pl E → ℂ) : ℂ := ∏ w ∈ σ0.S1, (qv w : ℂ) ^ (-(k w * z w))
abbrev RealSubfieldPlacesOutside (S : Finset (Pl E)) := {v : V E // ∀ w ∈ v.1, w ∉ S}
abbrev RealSubfieldPlacesOutside.pf {S : Finset (Pl E)} (v : RealSubfieldPlacesOutside S) (w : Ov v.1) : Pf E S := ⟨w.1, v.2 _ w.2⟩
structure Datum (S : Finset (Pl E)) (n : ℕ) (b0 : ℝ) where
  fam : ∀ w : Pf E S, Fam n w.1
  z : ∀ w, Fin (fam w).β.r → ℂ
  lang : ∀ w, Antitone fun i => (z w i).re
  bd : ∀ w i, |(z w i).re| ≤ b0
  unr : ∀ᶠ w in cofinite, (fam w).Unr
section
variable {S : Finset (Pl E)} (φ : Datum S n b0)
def Datum.P (ψ : UnramifiedTraceCharacter E) : UnitaryConverseTheorem.LocalFunctionSpaces S n := fun w => (φ.fam w).FamilyWhittakerModel (ψ.loc w.1) (φ.z w)
abbrev Datum.F (v : RealSubfieldPlacesOutside S) : FamilyOverPlaces n v.1 := fun w => φ.fam (v.pf w)
def Datum.Z (v : RealSubfieldPlacesOutside S) : ZZ (φ.F v) := fun j => φ.z (v.pf j.1) j.2
def Datum.DatumWhittakerModel (ψ : UnramifiedTraceCharacter E) (du : Bool) (v : RealSubfieldPlacesOutside S) := WhittakerModelOverPlaces (φ.F v) (ψ.at v.1) du (φ.Z v)
end
abbrev LT (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := Rep E n → ∀ w : Pl E, LTw n w
abbrev LT.at (ℒ : LT E n) (σ : Rep E n) (v : V E) : LTv n v := fun w => ℒ σ w.1
variable (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n)
def EntireFunctionalEquation {S : Finset (Pl E)} (φ : Datum S n b0) (σ : Rep E n) (g L : ℂ → ℂ) : Prop := Differentiable ℂ L ∧
  (∀ a b : ℝ, ∃ C c : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖L s‖ ≤ C * Real.exp (c * |s.im|)) ∧ ∀ s : ℂ, b0 + 2 ≤ s.re →
    L s = ∏' v, (iL (φ.F v) (ℒ.at σ v.1) fun j => s + φ.Z v j)⁻¹ ∧
    L (1 - s) = g s * (∏ᶠ v, eps (φ.F v) (ℒ.at σ v.1) fun j => 1 - s + φ.Z v j) *
      ∏' v, (iLd (φ.F v) (ℒ.at σ v.1) fun j => s - φ.Z v j)⁻¹
def IsNiceWithTwistFactor (φ : Datum σ0.S n b0) (g : ℂ → ℂ) (k : Pl E → ℤ) : Prop :=
  ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∃ L, EntireFunctionalEquation ℒ φ σ (fun s => g s * monomialTwistFactor σ0 k z) L
def Nice (φ : Datum σ0.S n b0) : Prop := ∃ g k, IsNiceWithTwistFactor m σ0 ℒ φ g k
structure CuspLocalWhittakerData (ψ : UnramifiedTraceCharacter E) (ρ : AutomorphicRepresentationsGL.Cusp E (Fin n)) where
  fam : ∀ w : Pl E, Fam n w
  z : ∀ w, (fam w).Z
  le : ∀ w, AutomorphicRepresentationsGL.Wh (ρ.loc w) (ψ.loc w) ≤ (fam w).FamilyWhittakerModel (ψ.loc w) (z w)
abbrev CuspLocalWhittakerData.F {ρ : AutomorphicRepresentationsGL.Cusp E (Fin n)} (p : CuspLocalWhittakerData ψ ρ) (v : V E) : FamilyOverPlaces n v := fun w => p.fam w.1
def CuspLocalWhittakerData.Z {ρ : AutomorphicRepresentationsGL.Cusp E (Fin n)} (p : CuspLocalWhittakerData ψ ρ) (v : V E) : ZZ (p.F v) := fun j => p.z j.1.1 j.2
def IsGoodUnramifiedPlace (ψ : UnramifiedTraceCharacter E) (σ : Rep E n) (𝒲 : WMs E n) (v : V E) : Prop := Odd (ψ.at v) ∧
  ∃ W ∈ 𝒲 v, ∃ t, IsNormalizedSphericalOddUnitary W ∧ UnitaryCasselmanShalikaFormula t W ∧ IsUnramifiedLocalFactor (ℒ.at σ v) t
open Classical in
def shift {v : V E} (𝔉 : FamilyOverPlaces n v) (w : Ov v) (y : ℂ) (z : ZZ 𝔉) : ZZ 𝔉 := fun j => z j + if j.1 = w then y else -y
structure Lift : Prop where
  exp : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v, ∃ θ < (1 / 2 : ℝ), OddUnitaryExponentBound (𝒲 v) θ
  good : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ᶠ v in cofinite, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v
  basic : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ w β i δ, (ℒ σ w β i δ).c ≠ 0 ∧
    ∀ Q ∈ ({(ℒ σ w β i δ).P, (ℒ σ w β i δ).Pd} : Set _), Q.eval 0 = 1 ∧
      Q.natDegree ≤ (2 * n + 1) * Fintype.card (β.B i) ∧ ∀ x, Q.eval x = 0 → qv w ^ (-1 / 2 : ℝ) ≤ ‖x‖
  mul : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v (𝔉 𝔊 : FamilyOverPlaces n v) y y', (∀ w, (𝔉 w).FamilyWhittakerModel (ψ.loc w.1) (zc y w) ⊓
    (𝔊 w).FamilyWhittakerModel (ψ.loc w.1) (zc y' w) ≠ ⊥) → ∀ s : ℂ,
    gN 𝔉 (ℒ.at σ v) (fun j => y j + s) * gD 𝔊 (ℒ.at σ v) (fun j => y' j + s) =
    gN 𝔊 (ℒ.at σ v) (fun j => y' j + s) * gD 𝔉 (ℒ.at σ v) (fun j => y j + s)
  tw : ∀ σ 𝒲 z σ' 𝒲' z', InT m σ0 σ 𝒲 z → InT m σ0 σ' 𝒲' z' → ∀ w ∈ σ0.S1, ∀ (𝔉 : FamilyOverPlaces n (orb w)) y,
    gN 𝔉 (ℒ.at σ _) y = gN 𝔉 (ℒ.at σ' _) (shift 𝔉 (atO w) (z w - z' w) y) ∧
    gD 𝔉 (ℒ.at σ _) y = gD 𝔉 (ℒ.at σ' _) (shift 𝔉 (atO w) (z w - z' w) y)
  rs : ∀ ρ : AutomorphicRepresentationsGL.Cusp E (Fin n), AutomorphicRepresentationsGL.Cen ρ.1 0 → ∃ gn gd : ℂ → ℂ, Differentiable ℂ gn ∧ Differentiable ℂ gd ∧
    gn ≠ 0 ∧ gd ≠ 0 ∧ ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ (p : CuspLocalWhittakerData ψ ρ) (S : Finset (V E)),
    (∀ v ∉ S, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v ∧ IsUnramifiedFamily (p.F v) ∧ ∀ w : Ov v, (ρ.loc w.1).Sph) →
    ∃ (D A B : ℂ → ℂ) (X : ℝ), Differentiable ℂ D ∧ D ≠ 0 ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∀ s : ℂ, X < s.re →
        A s = D s * ∏' v : {v // v ∉ S}, (iL (p.F v) (ℒ.at σ v) fun j => s + 1 / 2 + p.Z v j)⁻¹ ∧
        B (-s) = D (-s) * ∏' v : {v // v ∉ S}, (iLd (p.F v) (ℒ.at σ v) fun j => s + 1 / 2 - p.Z v j)⁻¹) ∧
      ∀ s, A s * (gd s * ∏ v ∈ S, gD (p.F v) (ℒ.at σ v) fun j => p.Z v j + s) =
        B s * (gn s * ∏ v ∈ S, gN (p.F v) (ℒ.at σ v) fun j => p.Z v j + s)
def GammaFactorProportionality : Prop := ∀ σ 𝒲 z σ' 𝒲' z', InT m σ0 σ 𝒲 z → InT m σ0 σ' 𝒲' z' → ∃ c : V E → ℂ, (∀ v, c v ≠ 0) ∧
  (∀ v, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v → IsGoodUnramifiedPlace ℒ ψ σ' 𝒲' v → c v = 1) ∧ ∏ᶠ v, c v = 1 ∧
  ∀ v (𝔉 : FamilyOverPlaces n v) Λ a b a' b', IsJacquetFunctionalOverPlaces 𝔉 (ψ.at v) Λ → IsGamma 𝔉 Λ (𝒲 v) a b → IsGamma 𝔉 Λ (𝒲' v) a' b' →
    ∀ y, a y * gN 𝔉 (ℒ.at σ v) y * (b' y * gD 𝔉 (ℒ.at σ' v) y) =
      c v * (a' y * gN 𝔉 (ℒ.at σ' v) y) * (b y * gD 𝔉 (ℒ.at σ v) y)
def SymFac {S : Finset (Pl E)} (T : Finset (RealSubfieldPlacesOutside S)) (b0 : ℝ) (sg : ℤ) (ℓ : RealSubfieldPlacesOutside S → ℂ → ℂ) : Prop :=
  (∀ v ∈ T, ℓ v = 1) ∧ (∀ v, DifferentiableOn ℂ (ℓ v) {s | b0 + 1 < sg * s.re}) ∧
  ∃ C, ∀ v (s : ℂ), b0 + 1 < sg * s.re → ℓ v s ≠ 0 ∧ ‖ℓ v s - 1‖ ≤ C * residueCardAbove v.1 ^ (-3 / 2 : ℝ)
def ZId {v : V E} (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (y : ZZ 𝔉) (b0 : ℝ) (c : ℂ) (ℓA ℓB : ℂ → ℂ)
    (fA fB : ℂ → LocalEvenUnitary n v → FnL n v) (W : LocalOddUnitary n v → ℂ) (R : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, b0 + 1 < s.re → ℓA s * EvenUnitaryZetaIntegral W (fA s) * iL 𝔉 ℓ (fun j => s + 1 / 2 + y j) = R s) ∧
  ∀ s : ℂ, b0 + 1 < -s.re → ℓB s * EvenUnitaryZetaIntegral W (fB s) * iLd 𝔉 ℓ (fun j => 1 / 2 - s - y j) =
    c * eps 𝔉 ℓ (fun j => s + 1 / 2 + y j) * R s
abbrev LocalSectionFamilies₂ (S : Finset (Pl E)) (n : ℕ) := ∀ v : RealSubfieldPlacesOutside S, ℂ → LocalEvenUnitary n v.1 → FnL n v.1
abbrev LocalFunctionFamilies (S : Finset (Pl E)) (n : ℕ) := ∀ w : Pf E S, GL (Fin n) (Fv E w.1) → ℂ
structure LocalPack (φ : Datum σ0.S n b0) where
  T : Finset (RealSubfieldPlacesOutside σ0.S)
  v2 : RealSubfieldPlacesOutside σ0.S
  ℓA : RealSubfieldPlacesOutside σ0.S → ℂ → ℂ
  ℓB : RealSubfieldPlacesOutside σ0.S → ℂ → ℂ
  hA : SymFac T b0 1 ℓA
  hB : SymFac T b0 (-1) ℓB
  p : RealSubfieldPlacesOutside σ0.S → ℂ → ℂ
  hp : ∀ v, LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v.1) (p v) ∧ p v ≠ 0 ∧ (v ∉ T → p v = 1)
  c : Rep E n → RealSubfieldPlacesOutside σ0.S → ℂ
  k : Pl E → ℤ
  hc : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → (∀ᶠ v in cofinite, c σ v = 1) ∧ ∏ᶠ v, c σ v = monomialTwistFactor σ0 k z
  𝔛 : Set (LocalFunctionFamilies σ0.S n)
  pure : ∀ ξ ∈ 𝔛, UnitaryConverseTheorem.Pure (φ.P ψ) ξ
  span : Submodule.span ℂ (UnitaryConverseTheorem.productOutside '' 𝔛) = UnitaryConverseTheorem.Pif (φ.P ψ)
variable {m σ0 ℒ}
structure LocalPack.AdmissibleSectionData {φ : Datum σ0.S n b0} (pk : LocalPack m σ0 φ) (ℒ : LT E n) (ξ : LocalFunctionFamilies σ0.S n) where
  fA : LocalSectionFamilies₂ σ0.S n
  fB : LocalSectionFamilies₂ σ0.S n
  T' : Finset (RealSubfieldPlacesOutside σ0.S)
  A : RealSubfieldPlacesOutside σ0.S → ℝ
  le : pk.T ⊆ T'
  pos : ∀ v, 0 < A v
  hol : ∀ v, HolSec (φ.DatumWhittakerModel ψ false v) b0 1 (fA v) ∧ HolSec (φ.DatumWhittakerModel ψ true v) b0 (-1) (fB v)
  sph : ∀ v ∉ T', A v = 1 ∧ Odd (ψ.at v.1) ∧ SphSec b0 1 (fA v) ∧ SphSec b0 (-1) (fB v)
  one : ∀ v (s : ℂ), b0 + 1 < s.re → fA v s 1 = (pk.p v s * (A v : ℂ) ^ s) • tensorOverPlaces fun w => ξ (v.pf w)
  supp : ∃ R : ℝ, ∀ (s : ℂ) x, b0 + 1 < -s.re → fB pk.v2 s x ≠ 0 →
    ∃ a b β, (∀ i j, ‖β.1 i j‖ ≤ R) ∧ x = mH a * nH b * wH n _ * nH β
  fe : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z →
    (∀ v : RealSubfieldPlacesOutside σ0.S, ∀ W ∈ 𝒲 v.1, ∃ R, LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v.1) R ∧
      ZId (φ.F v) (ℒ.at σ v.1) (φ.Z v) b0 (pk.c σ v) (pk.ℓA v) (pk.ℓB v) (fA v) (fB v) W R) ∧
    ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, ∀ W ∈ 𝒲 v.1, IsNormalizedSphericalOddUnitary W →
      ZId (φ.F v) (ℒ.at σ v.1) (φ.Z v) b0 (pk.c σ v) (pk.ℓA v) (pk.ℓB v) (fA v) (fB v) W 1
def LocalPack.HasAdmissibleSections {φ : Datum σ0.S n b0} (pk : LocalPack m σ0 φ) (ℒ : LT E n) : Prop := ∀ ξ ∈ pk.𝔛, Nonempty (pk.AdmissibleSectionData ℒ ξ)
def LocalPack.LocalPropertiesAtZero {φ : Datum σ0.S n b0} (pk : LocalPack m σ0 φ) (ℒ : LT E n) : Prop :=
  (∃ χ : ∀ v, ZZ (φ.F v), ∀ v ∉ pk.T, Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v) ∧ IsSat (φ.F v) (χ v) ∧ (∀ j, ‖χ v j‖ = 1) ∧
    pk.ℓA v = fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹) ∧
  ∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v ∈ pk.T, ∀ W ∈ 𝒲 v.1, ∀ R : ℂ → ℂ,
    Differentiable ℂ R → ZId (φ.F v) (ℒ.at σ v.1) (φ.Z v) b0 (pk.c σ v) (pk.ℓA v) (pk.ℓB v) (d.fA v) (d.fB v) W R →
    analyticOrderAt (pk.p v) 0 ≤ analyticOrderAt R 0
def IsTemperedDatum₂ {S : Finset (Pl E)} (φ : Datum S n b0) : Prop := ∀ w i, (φ.z w i).re = 0
def InfGood (ψ : UnramifiedTraceCharacter E) {S : Finset (Pl E)} (φ : Datum S n b0) : Prop := {v : RealSubfieldPlacesOutside S | Split v.1 ∧ IsUnramifiedFamily (φ.F v) ∧
  ∃ χ, IsSat (φ.F v) χ ∧ ∀ w i j, yV (φ.F v) χ (φ.Z v) w i * yV (φ.F v) χ (φ.Z v) (cO w) j ≠ 1}.Infinite
def AsaiLFunctionLowerBound (ψ : UnramifiedTraceCharacter E) {S : Finset (Pl E)} (φ : Datum S n b0) : Prop := ∀ (T : Finset (RealSubfieldPlacesOutside S)) (χ : ∀ v, ZZ (φ.F v)),
  (∀ v ∉ T, IsUnramifiedFamily (φ.F v) ∧ IsSat (φ.F v) (χ v)) → ∀ δ > (0 : ℝ), ∃ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), s ≤ δ *
    ‖∏' v : {v // v ∉ T}, (invAsaiLValueAtOne (yV (φ.F v.1) (χ v.1) fun j => φ.Z v.1 j + s))⁻¹‖
def ForAllUnitaryLiftData (n d n0 : ℕ) (Q : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (κ : ℝ) (ψ : UnramifiedTraceCharacter E),
    BorelRadicalQuotientMeasure E n → Sigma0 ψ n κ → LT E n → Prop) : Prop := ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → Module.finrank ℚ E = d →
  ∀ (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n), σ0.S1.card = n0 → Lift m σ0 ℒ → Q E κ ψ m σ0 ℒ
def UnitaryLiftTheorem : Prop := ∀ (n d n0 : ℕ) (b0 : ℝ), 1 ≤ n → 0 ≤ b0 → ForAllUnitaryLiftData n d n0 fun _ _ _ _ _ ψ m σ0 ℒ =>
  ∀ φ : Datum σ0.S n b0, Nice m σ0 ℒ φ → UnitaryConverseTheorem.Concl (φ.P ψ)
def Lemma57 : Prop := ∀ (n d n0 : ℕ), 1 ≤ n → ForAllUnitaryLiftData n d n0 fun _ _ _ _ _ _ m σ0 _ => ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z
def Lemma58 : Prop := ∀ (n d n0 : ℕ), 1 ≤ n → ForAllUnitaryLiftData n d n0 fun _ _ _ _ _ ψ m σ0 ℒ =>
  ∀ (φ : Datum σ0.S n 0) g k, IsNiceWithTwistFactor m σ0 ℒ φ g k → InfGood ψ φ → AsaiLFunctionLowerBound ψ φ →
    ∃ σ 𝒲 z L, InT m σ0 σ 𝒲 z ∧ EntireFunctionalEquation ℒ φ σ (fun s => g s * monomialTwistFactor σ0 k z) L ∧ L (1 / 2) ≠ 0
end UnitaryLift
