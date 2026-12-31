import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.ArchimedeanStatements
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
def SmoothTestFunctionsAdmissible : Prop := One fun K _ _ n c s => (∀ A, TensorTestFunction.T4 (mI K n) A → SmI A) ∧
  ∀ (ι : Type) [Fintype ι] (w : ι → Pl K) (A : ArchimedeanGL₄ K n → ℂ), Function.Injective w → SmI A →
  ∀ f, (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → (∃ i, CuspLoc (f i)) → Adm (AdelicUnipotentRadicals K n) s.hD (ProductTestFunction₃ w A f)
def SmoothSpectralSide : Prop := One fun K _ _ n c s => ∀ (ι : Type) [Fintype ι] (w : ι → Pl K) (A : ArchimedeanGL₄ K n → ℂ),
  Function.Injective w → SmI A → ∀ τ : Cusp K (Fin n), Triv c τ →
  (∀ f, (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → ((∃ i, opR (mv n _) (τ.loc (w i)) (f i) = 0) ∨ ∃ x ∉ Set.range w, ¬ (τ.loc x).Sph) →
    ∀ y ∈ s.Z τ, s.R (ProductTestFunction₃ w A f) y = 0) ∧
  (∀ f f' (a : ι → ℂ), (∀ i, IsLocallyConstantCompactSupport₂ (f i) ∧ IsLocallyConstantCompactSupport₂ (f' i) ∧
      opR (mv n _) (τ.loc (w i)) (f i) = a i • opR (mv n _) (τ.loc (w i)) (f' i)) →
    s.R (ProductTestFunction₃ w A f) * s.p τ = (∏ i, a i) • (s.R (ProductTestFunction₃ w A f') * s.p τ)) ∧
  ∀ (D : Finset ι) (U : ∀ i, Subgroup (GLv (Fin n) (w i))) (I : s.π.E →L[ℂ] s.π.E) (f₀ : ∀ i, GLv (Fin n) (w i) → ℂ),
    (∀ i ∈ D, IsCompactOpenSubgroup₄ (U i) ∧ ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv (U i) h → Commute I (s.Ov (w i) h)) →
    (∀ f, (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → (∀ i ∉ D, f i = f₀ i) → ∃ t, HasTr (I * s.R (ProductTestFunction₃ w A f)) t) →
    ∃ a : ℂ, ∀ f, (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → (∀ i ∉ D, f i = f₀ i) → (∀ i ∈ D, BiInv (U i) (f i)) →
      HasTr (s.p τ * (I * s.R (ProductTestFunction₃ w A f)) * s.p τ) (a * ∏ i ∈ D, trR (mv n _) (τ.loc (w i)) (f i))
def PositivitySmallSupport : Prop := One fun K _ _ n c s => ∀ τ : Cusp K (Fin n), Triv c τ → ∀ W ∈ 𝓝 (1 : ArchimedeanGL₄ K n), ∃ B : ArchimedeanGL₄ K n → ℂ,
  SmI B ∧ tsupport B ⊆ W ∧ ∀ (T N : Finset (Pl K)) (v : T) (t : SimpleSupercuspidalType v.1 n)
    (U J : ∀ u : Pl K, Subgroup (GLv (Fin n) u)), Disjoint T N → (∀ u, IsCompactOpenSubgroup₄ (U u) ∧ IsCompactOpenSubgroup₄ (J u)) →
    ∀ (τ' : Cusp K (Fin n)) (x : ℂ), Triv c τ' →
    HasTr (s.p τ' * s.R (ProductTestFunction₃ (wF T N) B (fF U v t 0 fun u : N => doubleCosetIndicator₄ (J u.1) 1)) * s.p τ') x →
    0 ≤ x.re ∧ x.im = 0 ∧ (τ' = τ → (∃ l, t.In (τ.loc v.1) l) → (∀ u ∈ T, u ≠ v.1 → Fixes (τ.loc u) (U u)) →
      (∀ u ∈ N, Fixes (τ.loc u) (J u)) → (∀ u ∉ T ∪ N, (τ.loc u).Sph) → x ≠ 0)
def TraceCuspidalExpansion : Prop := One fun K _ _ n c s => ∀ (T : s.π.E →L[ℂ] s.π.E) (x : ℂ), HasTr T x → ∃ t : Cusp K (Fin n) → ℂ,
  (∀ τ, Triv c τ → HasTr (s.p τ * T * s.p τ) (t τ)) ∧ (∀ τ, ¬ Triv c τ → t τ = 0) ∧ (Summable fun τ => ‖t τ‖) ∧ HasSum t x
def Two (P : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (σ : L ≃ₐ[F] L) (m n : ℕ)
    (wI : RP F ≃ CP L) (c : ℝ), L2Setting F n ((m + 1) * c) → ∀ s : L2Setting L n c, (s.π.E ≃ₗᵢ[ℂ] s.π.E) → Prop) : Prop :=
  ForallCMExtensions₃ fun F L _ _ _ _ _ σ m n wI => ∀ (c : ℝ) (sF : L2Setting F n ((m + 1) * c)) (sL : L2Setting L n c) (I), 0 < c →
    sL.IsGaloisIntertwiner₂ σ.toRingEquiv I → P F L σ m n wI c sF sL I
def CMPlaceDictionary : Prop := Two fun F L _ _ _ _ _ σ m n wI _ _ s I => ∀ (T N : Finset (Pl F)) (b : CMBaseChangeDatum σ m n T N wI), Ok L T N →
  Function.Injective (cmPlacesAbove b) ∧ (∀ x, x ∈ Set.range (cmPlacesAbove b) ↔ x ∈ b.SL) ∧
  (∀ (u : N) (g : GLv (Fin n) (b.w u)), (b.le u).θ n g = cp (b.w u) (AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL (b.w u) g)).2) ∧
  ∀ u : N, Unram L u.1 → ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv (AutomorphicRepresentationsGL.Iw (b.w u) n) h → Commute (cl I) (s.Ov (b.w u) h)
def CMTraceIdentity : Prop := Two fun F L _ _ _ _ _ σ m n wI _ sF sL I => ∃ C : ℂ, C ≠ 0 ∧ ∀ (T N : Finset (Pl F))
  (b : CMBaseChangeDatum σ m n T N wI) (v : T) (t : SimpleSupercuspidalType v.1 n) (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (A : ArchimedeanGL₄ L n → ℂ) (B : ArchimedeanGL₄ F n → ℂ),
  Ok L T N → (∀ u, IsCompactOpenSubgroup₄ (U u)) → SmI A → SmI B → OrbitalIntegralsMatch (jR n wI) (θR L n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleAtRealPlaces 1 A B →
  ∀ (κ : Fin (m + 1) → ℤ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ),
    IsCoprime (∑ k, κ k) n →
    (∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mv n _) (mv n _) Sep (a u) (φ u) (f u)) →
    ∀ g : CMLocalGLProduct n T, g v = 1 → ∃ x, HasTr (sL.π.L (cmSplitFactorEmbedding b 0 g) * (cl I * sL.R (ProductTestFunction₃ (cmPlacesAbove b) A (fL b U v t κ φ))))
        (C * (∏ u : T, ((mv n u.1).real (if u.1 = v.1 then (Function.update U v.1 t.J u.1 : Set _) else U u.1) / kv n u.1 : ℝ) ^ m) *
          (∏ u : N, (kv n u.1 / kv n (b.w u) : ℝ)) * (∏ u, a u) * x) ∧
      HasTr (sF.π.L (j0 b g) * sF.R (ProductTestFunction₃ (wF T N) B (fF U v t (∑ k, κ k) f))) x
def CMSeparationExpansion : Prop := Two fun F L _ _ _ _ _ σ m n wI c sF sL I => ∀ (T N : Finset (Pl F)) (b : CMBaseChangeDatum σ m n T N wI) (v : T)
  (τ : Cusp F (Fin n)), Ok L T N → Triv ((m + 1) * c) τ → ∃ (HF : Cusp F (Fin n) → Prop) (HL : Cusp L (Fin n) → Prop),
  HF τ ∧ (∀ τ', Triv ((m + 1) * c) τ' → HF τ' → ∀ u : T, u ≠ v → IsIsomorphicRep (τ.loc u.1) (τ'.loc u.1)) ∧
  (∀ P, Triv c P → HL P → ∀ k (u : T), u ≠ v → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))) ∧
  ∀ (φ : GA L (Fin n) → ℂ) (f : GA F (Fin n) → ℂ) (C : ℂ) (xF : Cusp F (Fin n) → ℂ) (xL : Cusp L (Fin n) → ℂ),
    (∀ g : CMLocalGLProduct n T, g v = 1 → ∃ x, HasTr (sL.π.L (cmSplitFactorEmbedding b 0 g) * (cl I * sL.R φ)) (C * x) ∧
      HasTr (sF.π.L (j0 b g) * sF.R f) x) →
    (∀ τ', Triv ((m + 1) * c) τ' → HasTr (sF.p τ' * sF.R f * sF.p τ') (xF τ')) →
    (∀ P, Triv c P → HasTr (sL.p P * (cl I * sL.R φ) * sL.p P) (xL P)) →
    ∃ y, HasSum (fun P => if Triv c P ∧ HL P then xL P else 0) (C * y) ∧
      HasSum (fun τ' => if Triv ((m + 1) * c) τ' ∧ HF τ' then xF τ' else 0) y
def CMTraceIdentityStep : Prop := ForallCMExtensions₃ fun F L _ _ _ _ _ σ m n wI => ∀ (c : ℝ) (τ : Cusp F (Fin n)) (v : Pl F) (t : SimpleSupercuspidalType v n) (l : ℂ)
  (S₀ : Finset (Pl F)) (α : Pl F → Fin n → ℂ), 0 < c → Triv ((m + 1) * c) τ → t.In (τ.loc v) l → v ∈ S₀ →
  (∀ u ∉ S₀, Unram L u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖) →
  ∃ (aF : Cusp F (Fin n) → ℝ) (aL : Cusp L (Fin n) → ℂ) (C : ℂ), C ≠ 0 ∧ Summable aF ∧ (Summable fun P => ‖aL P‖) ∧
  (∀ τ', 0 ≤ aF τ') ∧ 0 < aF τ ∧
  ∀ (T N : Finset (Pl F)) (hv : v ∈ T) (b : CMBaseChangeDatum σ m n T N wI), S₀ ⊆ T ∪ N → (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) →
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
open CharactersWithLocalConditions AutomorphicRepresentationsGL AutomorphicTensorProduct in
def QuadraticCharacterProperties : Prop := BaseChangeAndInduction.Cyc fun k k' _ _ d _ σ η C => letI := (incl C.le).toAlgebra
  IsGalois k k' ∧ Module.finrank k k' = d ∧ (∃ σ' : k' ≃ₐ[k] k', σ'.toRingEquiv = σ ∧ orderOf σ' = d) ∧
  (∀ (u : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k'), (∃ ι : Fv k u →+* Fv k' w, IsExt ι) ↔ und C.le w = u) ∧
  (∀ u, SplitIn C.le u ↔ Splits k' u) ∧ (∀ w, SymplecticTransfer.qv w = SymplecticTransfer.qv (und C.le w) ^ fd C.le w) ∧
  ∀ u x, Splits k' u → η.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ u x) = 1
def TTri : Prop := CMGeometricComparison → CMPlaceDictionary → SmoothTestFunctionsAdmissible → CMTraceIdentity
def CMBaseChangeInductionStep : Prop := BaseChangeAndInduction.Glob → BaseChangeAndInduction.LocalExponentBounds → TotallyRealFunctoriality.Atom → LF → CMDescentAtOne → SmoothTestFunctionsAdmissible → SmoothSpectralSide → PositivitySmallSupport → TraceCuspidalExpansion → CMPlaceDictionary → CMTraceIdentity → CMSeparationExpansion → CMTraceIdentityStep
def CMBaseChangeOfTraceIdentity : Prop := BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → BaseChangeAndInduction.LocalExponentBounds → ExistsInfinitePlaceMatching → LF → WeakBaseChangeFibres → QuadraticCharacterProperties → CMTraceIdentityStep → TotallyRealFunctoriality.UPr
end UnitaryWhittaker.R
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
def SphericalComponentProperties (K : Type) [Field K] [NumberField K] : Prop := ∀ (n : ℕ) (π : Cusp K (Fin n)) (v : Pl K), 0 < n → π.Unitary → (π.loc v).Sph →
  ∃ α : Fin n → ℂ, HeckeM (π.loc v) α ∧ (∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv v ∧ ‖(α i)⁻¹‖ ^ 2 < SymplecticTransfer.qv v) ∧ TotallyRealFunctoriality.IsConjInvSymmetric α ∧
    Module.finrank ℂ (Representation.invariants ((π.loc v).π.comp (SymplecticTransfer.IntegralGLSubgroup v (Fin n)).subtype)) = 1
def BaseChangeStep : Prop := ForallCMExtensions₃ fun F L _ _ _ _ _ σ m n wI => SphericalComponentProperties F → SphericalComponentProperties L → ∀ (c : ℝ) (τ : Cusp F (Fin n)) (v : Pl F) (t : SimpleSupercuspidalType v n) (l : ℂ)
  (S₀ : Finset (Pl F)) (α : Pl F → Fin n → ℂ), 0 < c → Triv ((m + 1) * c) τ → t.In (τ.loc v) l → v ∈ S₀ →
  (∀ u ∉ S₀, Unram L u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖) →
  ∃ (aF : Cusp F (Fin n) → ℝ) (aL : Cusp L (Fin n) → ℂ) (C : ℂ), C ≠ 0 ∧ Summable aF ∧ (Summable fun P => ‖aL P‖) ∧
  (∀ τ', 0 ≤ aF τ') ∧ 0 < aF τ ∧
  ∀ (T N : Finset (Pl F)) (hv : v ∈ T) (b : CMBaseChangeDatum σ m n T N wI), S₀ ⊆ T ∪ N → (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) →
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
def SphericalPropertiesOfSpectralInputs : Prop := BaseChangeAndInduction.Glob → BaseChangeAndInduction.LocalExponentBounds → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], SphericalComponentProperties k
def TStepG : Prop := TotallyRealFunctoriality.Atom → LF → CMDescentAtOne → SmoothTestFunctionsAdmissible → SmoothSpectralSide → PositivitySmallSupport → TraceCuspidalExpansion → CMPlaceDictionary → CMTraceIdentity → CMSeparationExpansion → BaseChangeStep
end UnitaryWhittaker.R
end
end
