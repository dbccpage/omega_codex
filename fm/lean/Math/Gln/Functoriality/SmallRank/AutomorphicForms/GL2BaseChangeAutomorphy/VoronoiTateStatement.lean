import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Bd)
section gen
open AdelicSymplecticBasics (Pl)
variable {L : Type} [Field L] [NumberField L]
abbrev V2 (L : Type) [Field L] [NumberField L] := AdelicRowVector L (Fin 2)
def VoronoiWhittakerFunction (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (Φ : V2 L → ℂ) (a : IdeleGroup₃ L) : ℂ :=
  C.χ₁ a * √(abI a) * ∫ t, Φ ![ideleToAdele (a * t), ideleToAdele t⁻¹] * (C.χ₁ t / C.χ₂ t : ℂ) ∂m
def swappedFourierTransform (Φ : V2 L → ℂ) (p : V2 L) : ℂ := ∫ q, Φ q * χK L (p 0 * q 1 + q 0 * p 1) ∂μV L _
def D0 (C : UnitaryIdeleCharacterPair L) (Φ : V2 L → ℂ) : Prop := ∀ m : Measure (IdeleGroup₃ L), m.IsHaarMeasure →
  ∑' a : Lˣ, VoronoiWhittakerFunction C m Φ (principalIdele₂ L a) = ∑' a : Lˣ, VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a)
def tr1 (t : IdeleGroup₃ L) (Φ : V2 L → ℂ) (p : V2 L) : ℂ := Φ ![p 0 * ideleToAdele t, p 1]
def tr2 (t : IdeleGroup₃ L) (Φ : V2 L → ℂ) (p : V2 L) : ℂ := Φ ![p 0, p 1 * ideleToAdele t]
def DoubleTateIntegral (U : Set (IdeleGroup₃ L)) (m : Measure (IdeleGroup₃ L)) (α β : IdeleGroup₃ L →* ℂˣ) (Φ : V2 L → ℂ) (s : ℂ) : ℂ :=
  ∫ x in U, ∫ y in U, Φ ![ideleToAdele x, ideleToAdele y] * (α x * β y * (abI (x * y) : ℂ) ^ s) ∂m ∂m
def IdelesUnitOutside (T : Finset (Pl L)) : Set (IdeleGroup₃ L) := {x | ∀ w ∉ T, ‖ev w x.2.val‖ = 1}
def IsDoubleTateContinuation (m : Measure (IdeleGroup₃ L)) (α β : IdeleGroup₃ L →* ℂˣ) (Φ : V2 L → ℂ) (E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧
  (∀ s : ℂ, 1 < s.re → E s = DoubleTateIntegral Set.univ m α β Φ s) ∧ ∀ s : ℂ, s.re < 0 → E s = DoubleTateIntegral Set.univ m β⁻¹ α⁻¹ (swappedFourierTransform Φ) (1 - s)
def Ent (α β : IdeleGroup₃ L →* ℂˣ) (Φ : V2 L → ℂ) : Prop := ∀ m : Measure (IdeleGroup₃ L), m.IsHaarMeasure → ∃ E, RankinSelbergTheory.Poly E ∧ IsDoubleTateContinuation m α β Φ E
def IsNiceCharacterPair (α β : IdeleGroup₃ L →* ℂˣ) : Prop := ∀ Φ, IsAdelicSchwartzBruhat Φ → Ent α β Φ
def IsUnitaryHeckeCharacter₄ (ν : Hecke L) : Prop := ∀ a, ‖(ν.χ a : ℂ)‖ = 1
def UnC (T : Finset (Pl L)) (α : IdeleGroup₃ L →* ℂˣ) : Prop := Continuous α ∧ (∀ a, ‖(α a : ℂ)‖ = 1) ∧
  ∀ w ∉ T, ∀ x : (Fv L w)ˣ, ‖x.val‖ = 1 → α (localIdeleEmbedding₂ w x) = 1
def ContinuesPartialLProduct (T : Finset (Pl L)) (α β : IdeleGroup₃ L →* ℂˣ) (E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ ∀ s : ℂ, 1 < s.re →
  HasProd (fun w : {w // w ∉ T} => ((1 - α (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)) *
    (1 - β (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹) (E s)
def IsSphericalOutside (T : Finset (Pl L)) (Φ : V2 L → ℂ) : Prop := (∀ w ∉ T, ∀ x, (∀ y, ‖y‖ ≤ 1 → LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w (x * y) = 1) ↔ ‖x‖ ≤ 1) ∧
  (∀ p, Φ p ≠ 0 → ∀ w ∉ T, ‖cv w p‖ ≤ 1) ∧ ∀ p q : V2 L, inf p = inf q → (∀ w ∈ T, cv w p = cv w q) →
    (∀ w ∉ T, ‖cv w p‖ ≤ 1 ∧ ‖cv w q‖ ≤ 1) → Φ p = Φ q
def Iso (w : Pl L) (ξ : (Fv L w)ˣ →* ℂˣ) (Φ : V2 L → ℂ) : Prop := ∀ u : (Fv L w)ˣ, ‖u.val‖ = 1 →
  tr1 (localIdeleEmbedding₂ w u) Φ = (ξ u : ℂ) • Φ ∧ tr2 (localIdeleEmbedding₂ w u) Φ = (ξ u : ℂ) • Φ
def shellTestFunction (S : Finset (Pl L)) (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (c : (S → ℤ) →₀ ℂ) (p : V2 L) : ℂ := c.sum fun n a => a * ∏ w : S,
  if h : ‖cv w.1 p 0‖ = (SymplecticTransfer.qv w.1)⁻¹ ^ n w ∧ cv w.1 p 0 ≠ 0 ∧ ‖cv w.1 p 1‖ = 1 ∧ cv w.1 p 1 ≠ 0 then
    (ξ w.1 (Units.mk0 _ h.2.1 / SymplecticTransfer.unif w.1 ^ n w) * ξ w.1 (Units.mk0 _ h.2.2.2) : ℂ) else 0
def PuI (Φ : V2 L → ℂ) : Prop := ∃ (P Q : SchwartzMap (ArchimedeanCompletionProduct L) ℂ) (B : (Fin 2 → FiniteAdeles₄ L) → ℂ), ∀ p, Φ p = P (p 0).1 * Q (p 1).1 * B (fin p)
def AllL (P : ∀ (L : Type) [Field L] [NumberField L], Prop) : Prop := ∀ (L : Type) [Field L] [NumberField L], P L
end gen
def SchwartzTwoVariableClosure : Prop := AllL fun L _ _ => ∀ Φ : V2 L → ℂ, IsAdelicSchwartzBruhat Φ → IsAdelicSchwartzBruhat (swappedFourierTransform Φ) ∧ (∀ t, IsAdelicSchwartzBruhat (tr1 t Φ) ∧ IsAdelicSchwartzBruhat (tr2 t Φ)) ∧ RankinSelbergTheory.RapidDecayWithFourier Φ ∧
  (∀ p, swappedFourierTransform (swappedFourierTransform Φ) p = Φ (-p)) ∧ (∀ᶠ T in atTop, IsSphericalOutside T Φ ∧ IsSphericalOutside T (swappedFourierTransform Φ)) ∧ ∀ t, swappedFourierTransform (tr1 t Φ) = ((abI t)⁻¹ : ℂ) • tr2 t⁻¹ (swappedFourierTransform Φ) ∧
    swappedFourierTransform (tr2 t Φ) = ((abI t)⁻¹ : ℂ) • tr1 t⁻¹ (swappedFourierTransform Φ)
def VoronoiSumProperties : Prop := AllL fun L _ _ => ∀ (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (N : ℕ), m.IsHaarMeasure → 0 < N → ∀ σ : ℝ, 1 < σ → ∃ k c : ℝ,
  ∀ (Φ : V2 L → ℂ) A, Continuous Φ → Bd N k A Φ → (∀ a, Integrable (fun t => Φ ![ideleToAdele (a * t), ideleToAdele t⁻¹]) m) ∧
    (∀ t, Summable fun a : Lˣ => ‖VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * t)‖) ∧ (Continuous fun t => ∑' a : Lˣ, VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * t)) ∧
    Integrable (fun x : IdeleGroup₃ L × IdeleGroup₃ L => ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ) (m.prod m) ∧
    ∫ x : IdeleGroup₃ L × IdeleGroup₃ L, ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ ∂m.prod m ≤ c * A
def M1 : Prop := AllL fun L _ _ => ∀ (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (N : ℕ) (a b : ℝ), m.IsHaarMeasure → 0 < N → ∃ k c : ℝ,
  ∀ (ν : Hecke L) Φ A, IsUnitaryHeckeCharacter₄ ν → IsAdelicSchwartzBruhat Φ → (∀ t, D0 C (tr1 t Φ)) → Bd N k A Φ → Bd N k A (swappedFourierTransform Φ) →
    ∃ E, IsDoubleTateContinuation m (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) Φ E ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ c * A
def M2 : Prop := AllL fun L _ _ => ∀ (C : UnitaryIdeleCharacterPair L) Φ, IsAdelicSchwartzBruhat Φ → (∀ ν : Hecke L, IsUnitaryHeckeCharacter₄ ν → Ent (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) Φ) → D0 C Φ
def DoubleTateEulerProduct : Prop := AllL fun L _ _ => ∀ (T : Finset (AdelicSymplecticBasics.Pl L)) (m : Measure (IdeleGroup₃ L)) α β Φ, m.IsHaarMeasure → UnC T α → UnC T β →
  IsAdelicSchwartzBruhat Φ → IsSphericalOutside T Φ → DifferentiableOn ℂ (DoubleTateIntegral (IdelesUnitOutside T) m α β Φ) {s | 0 < s.re} ∧
  (∀ a b : ℝ, 0 < a → ∃ c, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s‖ ≤ c) ∧
  (∀ s : ℂ, 1 < s.re → ∃ e, e ≠ 0 ∧ HasProd (fun w : {w // w ∉ T} => ((1 - α (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)) *
    (1 - β (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹) e ∧ DoubleTateIntegral Set.univ m α β Φ s = DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s * e) ∧
  ∀ Ψ, IsAdelicSchwartzBruhat Ψ → IsSphericalOutside T Ψ → ∀ s : ℂ, 0 < s.re → s.re < 1 →
    DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s * DoubleTateIntegral (IdelesUnitOutside T) m β⁻¹ α⁻¹ (swappedFourierTransform Ψ) (1 - s) = DoubleTateIntegral (IdelesUnitOutside T) m β⁻¹ α⁻¹ (swappedFourierTransform Φ) (1 - s) * DoubleTateIntegral (IdelesUnitOutside T) m α β Ψ s
def OneTestFunctionSuffices : Prop := AllL fun L _ _ => ∀ (T : Finset (AdelicSymplecticBasics.Pl L)) α β E E' Ψ, UnC T α → UnC T β → ContinuesPartialLProduct T α β E → ContinuesPartialLProduct T β⁻¹ α⁻¹ E' →
  IsAdelicSchwartzBruhat Ψ → (∀ m : Measure (IdeleGroup₃ L), m.IsHaarMeasure → (∃ F, IsDoubleTateContinuation m α β Ψ F) ∧ ∃ s : ℂ, 1 < s.re ∧ DoubleTateIntegral Set.univ m α β Ψ s ≠ 0) → IsNiceCharacterPair α β
def TateIntegralCharacterIsolation : Prop := AllL fun L _ _ => ∀ w ξ (α β : IdeleGroup₃ L →* ℂˣ) (Φ : V2 L → ℂ), IsAdelicSchwartzBruhat Φ → Iso w ξ Φ → Continuous α → Continuous β →
  (∃ u : (Fv L w)ˣ, ‖u.val‖ = 1 ∧ α (localIdeleEmbedding₂ w u) * ξ u ≠ 1 ∧ β (localIdeleEmbedding₂ w u) * ξ u ≠ 1) → Ent α β Φ
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def IsNormPullbackCharacters {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L) (C : UnitaryIdeleCharacterPair k) (C' : UnitaryIdeleCharacterPair L) : Prop := letI := (incl h).toAlgebra
  ∀ a, C'.χ₁ a = C.χ₁ (nmI k a) ∧ C'.χ₂ a = C.χ₂ (nmI k a)
def ArC {L : Fld} [NumberField L] (C : UnitaryIdeleCharacterPair L) (l : Fin 2 → CP L → ℤ) (t : Fin 2 → CP L → ℝ) : Prop := ∀ x : CP L → ℂˣ,
  (C.χ₁ ((1, x), 1) : ℂ) = ∏ w, chC (l 0 w) (t 0 w * Complex.I) (x w) ∧ (C.χ₂ ((1, x), 1) : ℂ) = ∏ w, chC (l 1 w) (t 1 w * Complex.I) (x w)
def lc1 {L : Fld} [NumberField L] (χ : IdeleGroup₃ L →* ℂˣ) (w : AutomorphicTensorProduct.Pl L) : Chr (ptV L w) :=
  χ.comp (MonoidHom.mk' (localIdeleEmbedding₂ w) (localIdeleInclusion_mul w))
def NEx : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] [IsTotallyComplex k] (h : k ≤ L) (C : UnitaryIdeleCharacterPair k), ∃ C' : UnitaryIdeleCharacterPair L, IsNormPullbackCharacters h C C' ∧
  (∀ w, C'.χ₁ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) = C.χ₁ (localIdeleEmbedding₂ (und h w) (SymplecticTransfer.unif _)) ^ fd h w ∧
    C'.χ₂ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) = C.χ₂ (localIdeleEmbedding₂ (und h w) (SymplecticTransfer.unif _)) ^ fd h w) ∧ IsNormPullbackCharacters h C.dual C'.dual ∧
  ∀ l t, ArC C l t → ∃ l' t', ArC C' l' t' ∧ ∀ (π : CF k) (A : Isob L), (∀ w, π.f.parC w = {(l 0 w, (t 0 w * Complex.I : ℂ)), (l 1 w, (t 1 w * Complex.I : ℂ))}) →
    (∀ φ : L →+* ℂ, ∀ w : CP L, (φ = w.1.embedding → isobaricInfinitesimalCharacter A φ = pz {(l' 0 w, (t' 0 w * Complex.I : ℂ)), (l' 1 w, (t' 1 w * Complex.I : ℂ))}) ∧
      (φ = ComplexEmbedding.conjugate w.1.embedding → isobaricInfinitesimalCharacter A φ = antiholomorphicExponents {(l' 0 w, (t' 0 w * Complex.I : ℂ)), (l' 1 w, (t' 1 w * Complex.I : ℂ))})) →
    ∀ φ, isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter {π} (φ.comp (incl h))
def TateLocalFunctionalEquations : Prop := ∀ (L : Fld) [NumberField L] [IsTotallyComplex L] (C : UnitaryIdeleCharacterPair L) l t (ν : Hecke L) e' t' l' r' (T : Finset (AutomorphicTensorProduct.Pl L))
  (m : Measure (IdeleGroup₃ L)) (P Pd : Fin 2 → AutomorphicTensorProduct.Pl L → Polynomial ℂ) (ε : Fin 2 → AutomorphicTensorProduct.Pl L → ℂ → ℂ), ArC C l t → UH ν → AtInf ν e' t' l' r' →
  m.IsHaarMeasure → UnC T ν.χ → (∀ w ∈ T, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 C.χ₁ w)).out.2 (ψv w) (P 0 w) (Pd 0 w) (ε 0 w) ∧
    AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 C.χ₂ w)).out.2 (ψv w) (P 1 w) (Pd 1 w) (ε 1 w)) → ∀ Φ, IsAdelicSchwartzBruhat Φ → IsSphericalOutside T Φ → ∀ s : ℂ, 0 < s.re → s.re < 1 →
  DoubleTateIntegral (IdelesUnitOutside T) m (C.χ₂ * ν.χ)⁻¹ (C.χ₁ * ν.χ)⁻¹ (swappedFourierTransform Φ) (1 - s) * ∏ w ∈ T, ∏ i, evq w (Pd i w) (1 - s) =
    (∏ w, ∏ i, gC (l i w + l' w) ((t i w + r' w) * Complex.I) s) * (∏ w ∈ T, ∏ i, ε i w s * evq w (P i w) s) *
      DoubleTateIntegral (IdelesUnitOutside T) m (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) Φ s
def CharacterLocalFactors : Prop := ∀ (L : Fld) [NumberField L] (w : AutomorphicTensorProduct.Pl L) (χ : Chr (ptV L w)) (ν : Hecke L), Continuous χ →
  (∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch χ).out.2 (ψv w) P Pd ε) ∧ ∀ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch χ).out.2 (ψv w) P Pd ε →
    ((∀ u : (Fv L w)ˣ, ‖u.val‖ = 1 → χ u * ν.loc w u = 1) → P = 1 - Polynomial.C (χ (SymplecticTransfer.unif w) * ν.loc w (SymplecticTransfer.unif w) : ℂ) * Polynomial.X ∧
      Pd = 1 - Polynomial.C (χ (SymplecticTransfer.unif w) * ν.loc w (SymplecticTransfer.unif w) : ℂ)⁻¹ * Polynomial.X ∧
      ((∀ x, (∀ y, ‖y‖ ≤ 1 → LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w (x * y) = 1) ↔ ‖x‖ ≤ 1) → ε = 1)) ∧
    ((∃ u : (Fv L w)ˣ, ‖u.val‖ = 1 ∧ χ u * ν.loc w u ≠ 1) → P = 1 ∧ Pd = 1)
section cps
variable {k : Fld} [NumberField k]
def pol {S : Finset (AutomorphicTensorProduct.Pl k)} (c : (S → ℤ) →₀ ℂ) (μ : Hecke k) (s : ℂ) : ℂ :=
  c.sum fun n a => a * ∏ u : S, ((μ.loc u.1 (SymplecticTransfer.unif u.1) : ℂ) * (SymplecticTransfer.qv u.1 : ℂ) ^ (-s)) ^ n u
def Nice2P {S : Finset (AutomorphicTensorProduct.Pl k)} (φ : CD S 2) (x₀ : ℝ) (γC : CP k → ℤ → ℝ → ℂ → ℂ) : Prop :=
  ∃ c c' : (S → ℤ) →₀ ℂ, c ≠ 0 ∧ ∀ (μ : Hecke k) e t l r, UH μ → (∀ u ∈ S, μ.Unr u) → AtInf μ e t l r →
  ∃ E Ed : ℂ → ℂ, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧ ∀ P Pd ε, φ.LE μ.cusp P Pd ε →
    (∀ s : ℂ, x₀ ≤ s.re → ∃ a b,
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) a ∧ E s = pol c μ s * a ∧
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) b ∧ Ed s = pol c' (μ.pow (-1)) s * b) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 → E s = (∏ w, γC w (l w) (r w) s) *
      (∏ᶠ v : {v // v ∉ S}, ((φ.D v).map fun a => ε v a s).prod) * Ed (1 - s)
end cps
def ConverseTheoremGL2Polynomial : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (S : Finset (AutomorphicTensorProduct.Pl k)) (φ : CD S 2) (om : Hecke k) (x₀ : ℝ)
  (𝒲C : CP k → Set (GL (Fin 2) ℂ → ℂ)) γC, S.Nonempty → UH om →
  (∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind LocalHarmonicAnalysis.LinkedSegments.supp) = lch om v) →
  (∀ w, LocW (om.co w) 0 (𝒲C w) ∧ ∀ l (t : ℝ), FEk 0 (𝒲C w) (chC l (t * Complex.I)) (chC (-l) (-(t * Complex.I))) (γC w l t)) →
  Nice2P φ x₀ γC → ∃ A : Isob k, rank A = 2 ∧ ∀ v ∉ S, isobaricSupport A v = (φ.D v).bind LocalHarmonicAnalysis.LinkedSegments.supp ∧ (UnrS (φ.D v) → SphI A v)
end CyclicBaseChange.E
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero SymmetricPowerDeduction.Loc Matrix Polynomial
open AutomorphicRepresentationsGL SymplecticTransfer ClassFieldsTheory.H LocalCoefficients.Loc
open AutomorphicComparison (Rp GLv)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.TateProductIntegrals
variable {x : Pt}
theorem character_out_of_iso (χ : x.Kˣ →* ℂˣ) (Q : ∀ n, Rp (GLv (Fin n) x.v) → Prop) (h : ∀ ρ, IsIsomorphicRep ρ (LocalCoefficients.chr x χ) → Q 1 ρ) :
    Q _ (BaseChangeAndInduction.ch χ).out.2 := by
  have e := LocalHarmonicAnalysis.LinkedSegments.cl_out (BaseChangeAndInduction.ch χ)
  generalize (BaseChangeAndInduction.ch χ).out = a at e ⊢
  obtain ⟨n, ρ⟩ := a
  obtain ⟨f, i⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e
  obtain rfl : 1 = n := by simpa using Fintype.card_congr f
  obtain rfl : f = .refl _ := Subsingleton.elim _ _
  exact h ρ (ZelevinskyClassification.tr (ZelevinskyClassification.sy (ZelevinskyClassification.reidx_perm_iso _ _)) i)
theorem poly_eq {P Q : ℂ[X]} (h : ∀ s, evq x.v P s = evq x.v Q s) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ((qv x.v : ℝ) : ℂ) ^ n) (fun a b e => ?_) fun n => ?_)
  · have : qv x.v ^ a = qv x.v ^ b := by beta_reduce at e; exact_mod_cast e
    exact pow_right_injective₀ (residueCard_pos₃ _) (q1 x).ne' this
  · have := h (-n)
    simpa [evq] using this
variable {L : CharactersWithLocalConditions.Fld} [NumberField L]
def nl (ν : Hecke L) (w : AutomorphicTensorProduct.Pl L) : (ptV L w).Kˣ →* ℂˣ := ν.loc w
theorem iso (ν : Hecke L) (w : AutomorphicTensorProduct.Pl L) : IsIsomorphicRep (ν.cusp.loc w) (LocalCoefficients.chr (ptV L w) (nl ν w)) :=
  AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ w).2.2.1 _ (ν.isLoc w))
theorem data (ν : Hecke L) (w : AutomorphicTensorProduct.Pl L) {χ : (ptV L w).Kˣ →* ℂˣ} (h : Continuous χ) {P Pd ε}
    (H : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (BaseChangeAndInduction.ch χ).out.2 (AutomorphicTensorProduct.ψv w) P Pd ε) {ω : (ptV L w).Kˣ →* ℂˣ} (e : ω = χ * nl ν w) :
    P = P0 ω ∧ Pd = P0 ω⁻¹ ∧ ∀ s, ε s = tate _ ω (AutomorphicTensorProduct.ψv w) (sd _ (AutomorphicTensorProduct.ψv w)) *
      ((qv w : ℂ) ^ (-s)) ^ (WeilDeligneTheory.cond _ ω + nPsi (ptV L w) (AutomorphicTensorProduct.ψv w) : ℤ) := by
  revert H
  refine character_out_of_iso χ (fun n ρ => AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) ρ (AutomorphicTensorProduct.ψv w) P Pd ε → _) fun ρ i H => ?_
  have t := (LocalCoefficients.tate11 (ptV L w) (nl ν w) χ _ _ _ (ν.loc_cont w) h (iso ν w) i (psi_good _)).2 _ _ _ H
  have e' : nl ν w * χ = ω := e ▸ MonoidHom.ext fun a => mul_comm _ _
  have c : Continuous ω := e ▸ h.mul (ν.loc_cont w)
  have ci : Continuous ⇑ω⁻¹ := c.inv
  rw [e'] at t
  exact ⟨poly_eq (x := ptV L w) fun s => by rw [(t s).1, linv c, evq, P0_ev],
    poly_eq (x := ptV L w) fun s => by rw [(t s).2.1, linv ci, evq, P0_ev],
    fun s => by rw [(t s).2.2, eps ClassFieldsTheory.deligne41 c (psi_good _)]; rfl⟩
theorem ex (ν : Hecke L) (w : AutomorphicTensorProduct.Pl L) {χ : (ptV L w).Kˣ →* ℂˣ} (h : Continuous χ) :
    ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (BaseChangeAndInduction.ch χ).out.2 (AutomorphicTensorProduct.ψv w) P Pd ε := by
  refine character_out_of_iso χ (fun n ρ => ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) ρ (AutomorphicTensorProduct.ψv w) P Pd ε) fun ρ i => ?_
  have g {ρ : Rp (GLv (Fin 1) (ptV L w).v)} {χ} (i : IsIsomorphicRep ρ (LocalCoefficients.chr (ptV L w) χ)) (ψ) : AutomorphicRepresentationsGL.Generic ρ ψ :=
    ⟨_, (mem_whittaker_iff_eq_wf i).2 ⟨1, rfl⟩, fun e => mul_ne_zero one_ne_zero (Units.ne_zero _) (congrFun e 1)⟩
  exact LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV L w) 1 1 _ ρ _ one_pos one_pos (LocalCoefficients.locF_holds _ _ ν.cusp w).1.1
    (LocalHarmonicAnalysis.LinkedSegments.good_cl (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i).symm (good_chE h)) (psi_good _) (g (iso ν w) _) (g i _)
theorem local_additive_character_eq (w : AutomorphicTensorProduct.Pl L) : AutomorphicTensorProduct.ψv w = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w := RankinSelbergTheory.standard_characters_eq (ptV L w)
theorem unram {w : AutomorphicTensorProduct.Pl L} (h : ∀ x, (∀ y, ‖y‖ ≤ 1 → LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w (x * y) = 1) ↔ ‖x‖ ≤ 1) : nPsi (ptV L w) (AutomorphicTensorProduct.ψv w) = 0 := by
  have n := WeilGroupRankOne.psi.additiveCharacterLevel (ptV L w) (AutomorphicTensorProduct.ψv w) (psi_good _)
  refine le_antisymm (by_contra fun c => ?_) ((n 0).1 fun y hy => ?_)
  · have a := (n 1).2 (by omega)
    have u : ‖((unif w)⁻¹ : (AdelicSymplecticBasics.Fv L w)ˣ).val‖ = qv w := by rw [Units.val_inv_eq_inv_val, norm_inv, norm_unif, inv_inv]
    have := (h ((unif w)⁻¹ : (AdelicSymplecticBasics.Fv L w)ˣ).val).1 fun y hy => local_additive_character_eq w ▸ a _ ((k (x := ptV L w) _ 1).1 (by
      rw [norm_mul, u, zpow_one]; exact mul_le_of_le_one_right (residueCard_pos₃ _).le hy))
    rw [u] at this
    exact (q1 (ptV L w)).not_ge this
  · rw [local_additive_character_eq]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv _ _ (((k (x := ptV L w) y 0).2 hy).trans_eq (zpow_zero _))
theorem cz0 {ω : x.Kˣ →* ℂˣ} (c : Continuous ω) : WeilDeligneTheory.cond x ω = 0 ↔ ∀ u : x.Kˣ, ‖u.val‖ = 1 → ω u = 1 := by
  rw [cond_zero c]
  exact forall_congr' fun u => imp_congr_left ⟨fun h => by rw [norm_eq_qv_zpow_neg_od, mem_completionUnits_iff_ord.1 h]; simp, fun h => mem_completionUnits_iff_ord.2 (od_eq_of_norm_eq₂ (by simpa using h))⟩
theorem P0_inv {ω : x.Kˣ →* ℂˣ} (z : WeilDeligneTheory.cond x ω = 0) : P0 ω⁻¹ = 1 - C (ω (unif x.v) : ℂ)⁻¹ * Polynomial.X := by
  rw [P0, LocalCoefficients.Loc.al, if_pos (cond_inv.trans z)]; simp
theorem characterLocalFactors_holds : CharacterLocalFactors := by
  intro L _ w χ ν h
  refine ⟨ex ν w h, fun P Pd ε H => ?_⟩
  obtain ⟨rfl, rfl, e⟩ := data ν w h H rfl
  have c : Continuous ⇑(χ * nl ν w) := h.mul (ν.loc_cont w)
  refine ⟨fun u => ?_, fun ⟨u, a, b⟩ => ?_⟩
  · have z := (cz0 c).2 u
    refine ⟨by rw [P0, LocalCoefficients.Loc.al, if_pos z]; rfl, P0_inv z, fun p => funext fun s => ?_⟩
    have n := unram p
    rw [e, tate_unr c z (γ := 1) (by rw [n]; simp [od]), (WeilGroupRankOne.psi.sd _ _ (psi_good _)).2, z, n]; simp
  · have z : ¬ WeilDeligneTheory.cond _ (χ * nl ν w) = 0 := fun z => b ((cz0 c).1 z u a)
    exact ⟨by rw [P0, LocalCoefficients.Loc.al, if_neg z]; simp, by rw [P0, LocalCoefficients.Loc.al, cond_inv, if_neg z]; simp⟩
def gl (ω : x.Kˣ →* ℂˣ) (γ : x.Kˣ) (c s : ℂ) (n : ℤ) : ℂ :=
  c * (ω γ : ℂ)⁻¹ * (if 0 ≤ od γ + n then LocalCoefficients.Loc.al ω ^ (od γ + n).toNat else 0) * ((qv x.v : ℂ) ^ (-s)) ^ n
theorem gl_val {ω : x.Kˣ →* ℂˣ} (h : Continuous ω) (γ a : x.Kˣ) (c s : ℂ) :
    c * phi ω (γ * a) * (ω a * (‖a.val‖ : ℂ) ^ s) = gl ω γ c s (od a) := by
  have := LocalHarmonicAnalysis.MirabolicRankinSelberg.nt_eq_zpow_of_norm_eq (v := x.v) (norm_eq_qv_zpow_neg_od a) s
  rw [← _root_.inv_zpow', ← Complex.cpow_neg] at this
  rw [gl, ← completion_ord_mul, ← LocalCoefficients.Loc.phi_val h, ← this, LocalHarmonicAnalysis.MirabolicRankinSelberg.nt]
  simp only [map_mul, Units.val_mul]; field_simp
theorem gl_sum {ω : x.Kˣ →* ℂˣ} (u : ∀ a, ‖(ω a : ℂ)‖ = 1) (γ : x.Kˣ) (c : ℂ) {s : ℂ} (h : 0 < s.re) : evq x.v (P0 ω) s ≠ 0 ∧
    HasSum (gl ω γ c s) (c * (ω γ : ℂ)⁻¹ * ((qv x.v : ℂ) ^ (-s)) ^ (-od γ) * (evq x.v (P0 ω) s)⁻¹) := by
  rw [evq, P0_ev]
  have X0 := X0 (x := x) s
  unfold gl
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs] at X0
  have hX : ‖LocalCoefficients.Loc.al ω * (qv x.v : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ _)]
    refine mul_lt_one_of_nonneg_of_lt_one_right ?_ (Real.rpow_nonneg (residueCard_pos₃ _).le _)
      (Real.rpow_lt_one_of_one_lt_of_neg (q1 x) (by simpa using h))
    rw [LocalCoefficients.Loc.al]; split_ifs <;> simp [u]
  generalize (qv x.v : ℂ) ^ (-s) = X at *
  refine ⟨fun e => by rw [← sub_eq_zero.1 e] at hX; simp at hX, ?_⟩
  have g := (hasSum_geometric_of_norm_lt_one hX).mul_left (c * (ω γ : ℂ)⁻¹ * X ^ (-od γ))
  refine (Function.Injective.hasSum_iff (g := fun k : ℕ => -od γ + k) (fun _ _ e => by simpa using e) fun μ hμ => ?_).1 ?_
  · rw [if_neg fun e => hμ ⟨(od γ + μ).toNat, by simp only; omega⟩]; simp
  · refine Eq.mp (congrArg (HasSum · _) (funext fun k => Eq.symm ?_)) g
    simp only [Function.comp, add_neg_cancel_left, Nat.cast_nonneg, if_true, Int.toNat_natCast, zpow_add₀ X0, zpow_natCast, mul_pow]
    ring
theorem local_functional_equation_testFunction {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) {ω : x.Kˣ →* ℂˣ} (h : Continuous ω) : ∃ (γ : x.Kˣ) (c : ℂ),
    (∀ y, hat ψ (fun z : Fin 1 → x.K => phi ω (z 0)) y = c * phi ω⁻¹ (γ * y 0)) ∧ ∀ s : ℂ,
    c * (ω⁻¹ γ : ℂ)⁻¹ * ((qv x.v : ℂ) ^ (-(1 - s))) ^ (-od γ) =
      tate x ω ψ (sd x ψ) * ((qv x.v : ℂ) ^ (-s)) ^ (WeilDeligneTheory.cond x ω + nPsi x ψ : ℤ) := by
  obtain ⟨γ, hγ⟩ := ex_val x (-(WeilDeligneTheory.cond x ω + nPsi x ψ))
  replace hγ := completion_ord_eq_iff.2 hγ
  have := (WeilGroupRankOne.psi.sd x ψ g).1
  refine ⟨γ, _, fun y => by rw [hat_eq g, phi_hat g h hγ], fun s => ?_⟩
  rw [← hγ, ← residueCard_cast_eq]
  have q := q_ne x
  rw [Complex.ofReal_natCast, neg_sub, Complex.cpow_sub _ _ q, Complex.cpow_one, Complex.cpow_neg, div_zpow, _root_.inv_zpow']
  have : (x.q : ℂ) ^ (-od γ) ≠ 0 := zpow_ne_zero _ q
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  field_simp
theorem ind_one : (fun z : Fin 1 → x.K => ClassFieldsTheory.H.ind 0 (z 0)) = integralVectorIndicator 1 x.v := funext fun z => by
  have : ‖z‖ ≤ 1 ↔ Valued.v (z 0) ≤ exp 0 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one, ← k, zpow_zero]
  rw [ClassFieldsTheory.H.ind, integralVectorIndicator]; exact if_congr this.symm rfl rfl
theorem hat_1 {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) : hat ψ (integralVectorIndicator 1 x.v) =
    fun y : Fin 1 → x.K => (((sd x ψ).real x.O : ℝ) : ℂ) * ClassFieldsTheory.H.ind (nPsi x ψ) (y 0) := funext fun y => by
  have := (WeilGroupRankOne.psi.sd x ψ g).1
  rw [← ind_one, hat_eq g, int_ind_psi g, zpow_zero, one_mul, sub_zero]
theorem num {q : ℕ} (p : (0 : ℝ) < q) (n : ℤ) : (((q : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((q : ℂ) ^ n * (((q : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)) = 1 := by
  have : (q : ℝ) ^ (-(n : ℝ) / 2) * ((q : ℝ) ^ n * (q : ℝ) ^ (-(n : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_intCast, ← Real.rpow_add p, ← Real.rpow_add p]
    rw [show -(n : ℝ) / 2 + (n + -(n : ℝ) / 2) = 0 by ring, Real.rpow_zero]
  generalize (q : ℝ) ^ (-(n : ℝ) / 2) = a at this ⊢
  have := congrArg Complex.ofReal this
  push_cast at this
  exact this
theorem int2 {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) (y : x.K) (hy : y = 0) :
    ∫ z, (((sd x ψ).real x.O : ℝ) : ℂ) * ClassFieldsTheory.H.ind (nPsi x ψ) z * ψ (z * y) ∂sd x ψ = 1 := by
  have S := WeilGroupRankOne.psi.sd x ψ g
  have := S.1
  have e : ∀ z : x.K, (ψ (z * y) : ℂ) = 1 := fun z => by rw [hy, mul_zero, AddChar.map_zero_eq_one]; rfl
  simp only [e, mul_one]
  rw [integral_const_mul, int_ind, S.2]
  exact num (q_pos x) _
end CyclicBaseChange.E.TateProductIntegrals
end
end
