import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.ArchimedeanStatements
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
open UnitaryWhittaker.R (SmoothTestFunctionsAdmissible TraceCuspidalExpansion SphericalComponentProperties)
def Two (P : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (σ : L ≃ₐ[F] L) (m n : ℕ)
    (wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n) (c : ℝ), L2Setting F n ((m + 1) * c) → ∀ s : L2Setting L n c, (s.π.E ≃ₗᵢ[ℂ] s.π.E) → Prop) : Prop :=
  ForallQuadraticExtensions fun F L _ _ _ _ _ σ m n wI => ∀ (c : ℝ) (sF : L2Setting F n ((m + 1) * c)) (sL : L2Setting L n c) (I), 0 < c →
    sL.IsGaloisIntertwiner₂ σ.toRingEquiv I → P F L σ m n wI c sF sL I
def QuadraticPlaceDictionary : Prop := Two fun F L _ _ _ _ _ σ m n wI _ _ s I => ∀ (T N : Finset (Pl F)) (b : QuadraticBaseChangeDatum₂ σ m n T N wI), Ok L T N →
  Function.Injective (quadraticPlacesAbove b) ∧ (∀ x, x ∈ Set.range (quadraticPlacesAbove b) ↔ x ∈ b.SL) ∧
  (∀ (u : N) (g : GLv (Fin n) (b.w u)), (b.le u).θ n g = cp (b.w u) (AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL (b.w u) g)).2) ∧
  ∀ u : N, Unram L u.1 → ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv (AutomorphicRepresentationsGL.Iw (b.w u) n) h → Commute (cl I) (s.Ov (b.w u) h)
def QuadraticTraceIdentity : Prop := Two fun F L _ _ _ _ _ σ m n wI _ sF sL I => ∃ C : ℂ, C ≠ 0 ∧ ∀ (T N : Finset (Pl F))
  (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (v : T) (t : SimpleSupercuspidalType v.1 n) (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (A : ArchimedeanGL₄ L n → ℂ) (B : ArchimedeanGL₄ F n → ℂ),
  Ok L T N → (∀ u, IsCompactOpenSubgroup₄ (U u)) → SmI A → SmI B → OrbitalIntegralsMatch wI (θM σ n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleArchimedean 1 A B →
  ∀ (κ : Fin (m + 1) → ℤ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ),
    IsCoprime (∑ k, κ k) n →
    (∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mv n _) (mv n _) Sep (a u) (φ u) (f u)) →
    ∀ g : QuadraticLocalGLProduct n T, g v = 1 → ∃ x, HasTr (sL.π.L (quadraticSplitFactorEmbedding b 0 g) * (cl I * sL.R (ProductTestFunction₃ (quadraticPlacesAbove b) A (fL b U v t κ φ))))
        (C * (∏ u : T, ((mv n u.1).real (if u.1 = v.1 then (Function.update U v.1 t.J u.1 : Set _) else U u.1) / kv n u.1 : ℝ) ^ m) *
          (∏ u : N, (kv n u.1 / kv n (b.w u) : ℝ)) * (∏ u, a u) * x) ∧
      HasTr (sF.π.L (j0 b g) * sF.R (ProductTestFunction₃ (wF T N) B (fF U v t (∑ k, κ k) f))) x
def QuadraticSeparationExpansion : Prop := Two fun F L _ _ _ _ _ σ m n wI c sF sL I => ∀ (T N : Finset (Pl F)) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (v : T)
  (τ : Cusp F (Fin n)), Ok L T N → Triv ((m + 1) * c) τ → ∃ (HF : Cusp F (Fin n) → Prop) (HL : Cusp L (Fin n) → Prop),
  HF τ ∧ (∀ τ', Triv ((m + 1) * c) τ' → HF τ' → ∀ u : T, u ≠ v → IsIsomorphicRep (τ.loc u.1) (τ'.loc u.1)) ∧
  (∀ P, Triv c P → HL P → ∀ k (u : T), u ≠ v → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))) ∧
  ∀ (φ : GA L (Fin n) → ℂ) (f : GA F (Fin n) → ℂ) (C : ℂ) (xF : Cusp F (Fin n) → ℂ) (xL : Cusp L (Fin n) → ℂ),
    (∀ g : QuadraticLocalGLProduct n T, g v = 1 → ∃ x, HasTr (sL.π.L (quadraticSplitFactorEmbedding b 0 g) * (cl I * sL.R φ)) (C * x) ∧
      HasTr (sF.π.L (j0 b g) * sF.R f) x) →
    (∀ τ', Triv ((m + 1) * c) τ' → HasTr (sF.p τ' * sF.R f * sF.p τ') (xF τ')) →
    (∀ P, Triv c P → HasTr (sL.p P * (cl I * sL.R φ) * sL.p P) (xL P)) →
    ∃ y, HasSum (fun P => if Triv c P ∧ HL P then xL P else 0) (C * y) ∧
      HasSum (fun τ' => if Triv ((m + 1) * c) τ' ∧ HF τ' then xF τ' else 0) y
def BaseChangeStep : Prop := ForallQuadraticExtensions fun F L _ _ _ _ _ σ m n wI => SphericalComponentProperties F → SphericalComponentProperties L → ∀ (c : ℝ) (τ : Cusp F (Fin n)) (v : Pl F) (t : SimpleSupercuspidalType v n) (l : ℂ)
  (S₀ : Finset (Pl F)) (α : Pl F → Fin n → ℂ), 0 < c → Triv ((m + 1) * c) τ → t.In (τ.loc v) l → v ∈ S₀ →
  (∀ u ∉ S₀, Unram L u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖) →
  ∃ (aF : Cusp F (Fin n) → ℝ) (aL : Cusp L (Fin n) → ℂ) (C : ℂ), C ≠ 0 ∧ Summable aF ∧ (Summable fun P => ‖aL P‖) ∧
  (∀ τ', 0 ≤ aF τ') ∧ 0 < aF τ ∧
  ∀ (T N : Finset (Pl F)) (hv : v ∈ T) (b : QuadraticBaseChangeDatum₂ σ m n T N wI), S₀ ⊆ T ∪ N → (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) →
  ∃ (gF : Set (Cusp F (Fin n))) (gL : Set (Cusp L (Fin n))) (lF : Cusp F (Fin n) → ℂ) (lL : Cusp L (Fin n) → Fin (m + 1) → ℂ),
    τ ∈ gF ∧
    (∀ τ' ∈ gF, Triv ((m + 1) * c) τ' ∧ t.In (τ'.loc v) (lF τ') ∧ ‖lF τ'‖ = 1 ∧ (∀ u ∈ T, u ≠ v → IsIsomorphicRep (τ.loc u) (τ'.loc u)) ∧
      ∀ u ∈ N, u ∉ S₀ → ∃ β, HeckeM (τ'.loc u) β ∧ AutomorphicRepresentationsGL.ms (fun i => β i ^ (m + 1)) = AutomorphicRepresentationsGL.ms fun i => α u i ^ (m + 1)) ∧
    (∀ P ∈ gL, Triv c P ∧ (∀ k, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) (lL P k) ∧ ‖lL P k‖ = 1) ∧
      (∀ (u : T) k, u.1 ≠ v → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))) ∧
      ∀ u : N, u.1 ∉ S₀ → HeckeM (P.loc (b.w u)) fun i => α u.1 i ^ (m + 1)) ∧
    ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) n → ∃ y,
      HasSum (fun P => if P ∈ gL then aL P * ∏ k, lL P k ^ κ k else 0) (C * y) ∧
      HasSum (fun τ' => if τ' ∈ gF then aF τ' * lF τ' ^ ∑ k, κ k else 0) y
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction in
def UPm : Prop := BaseChangeAndInduction.Cyc fun k k' _ _ d _ _ _ C => d = 2 → IsTotallyComplex k' →
  ∀ (n : ℕ) (hn : 0 < n) (τ : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (l : ℂ), Odd n → τ.Unitary → SplitIn C.le v →
  t.In (τ.loc v) l → ∃ T : Cusp k' (Fin n), T.Unitary ∧ AutomorphicTensorProduct.WBC C.le {cf τ hn} {cf T hn} ∧
    ∀ u w (e : AdelicSymplecticBasics.Fv k u ≃+* AdelicSymplecticBasics.Fv k' w), IsSplitCompletionIso (incl C.le) u w e →
      IsIsomorphicRep (τ.loc u) ⟨(T.loc w).Y, (T.loc w).π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)⟩
def TTri : Prop := QuadraticGeometricComparison → QuadraticPlaceDictionary → SmoothTestFunctionsAdmissible → QuadraticTraceIdentity
def TStepG : Prop := TotallyRealFunctoriality.Atom → LF → QuadraticDescentAtOne → SmoothTestFunctionsAdmissible → R.SmoothSpectralSide → R.PositivitySmallSupport → TraceCuspidalExpansion → QuadraticPlaceDictionary → QuadraticTraceIdentity → QuadraticSeparationExpansion → BaseChangeStep
def QuadraticBaseChangeOfStep : Prop := BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → BaseChangeAndInduction.LocalExponentBounds → ExistsArchimedeanInclusion → LF → WeakBaseChangeFibres → R.QuadraticCharacterProperties →
  (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], SphericalComponentProperties k) → BaseChangeStep → UPm
end UnitaryWhittaker.M
