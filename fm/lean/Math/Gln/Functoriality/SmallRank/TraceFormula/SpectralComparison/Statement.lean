import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
scoped instance iA : LG (GA K (Fin n)) := Soft.locallyCompactGroup_adelicGL
scoped instance iI : LG (ArchimedeanGL₄ K n) := Soft.locallyCompactGroup_archimedeanGL
scoped instance iF : LG (GF K n) := Soft.locallyCompactGroup_finiteAdelicGL
scoped instance iv (v : Pl K) : LG (GLv (Fin n) v) := gl_borel
scoped instance (priority := high) iv2 (v : Pl K) : SecondCountableTopology (GLv (Fin n) v) := (iv v).toSecondCountableTopology
scoped instance iC (c : ℝ) : Countable (Gam K n c) := Soft.countable_rationalLattice c
variable (K n) in
def mI : Measure (ArchimedeanGL₄ K n) := Measure.haar
variable (n) in
def mv (v : Pl K) : Measure (GLv (Fin n) v) := Measure.haar
scoped instance uI : IsTwoSidedHaarMeasure (mI K n) := Soft.isTwoSidedHaarMeasure_archimedeanGL (Measure.haar : Measure (ArchimedeanGL₄ K n))
scoped instance uv (v : Pl K) : IsTwoSidedHaarMeasure (mv n v) := Soft.isTwoSidedHaarMeasure_localGL v (Measure.haar : Measure (GLv (Fin n) v))
variable (K n) in
structure L2Setting (c : ℝ) where
  μ : Measure (GA K (Fin n))
  [uh : IsTwoSidedHaarMeasure μ]
  D : Set (GA K (Fin n))
  hD : IsFundamentalDomain (Gam K n c) D μ
attribute [instance] L2Setting.uh
variable {c : ℝ} (s : L2Setting K n c)
abbrev L2Setting.π : LocalHarmonicAnalysis.UnitaryContinuousRep (GA K (Fin n)) := LC (AdelicUnipotentRadicals K n) s.hD
abbrev L2Setting.Z (τ : Cusp K (Fin n)) : Submodule ℂ s.π.E := LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant s.hD) τ.1
def L2Setting.p (τ : Cusp K (Fin n)) : s.π.E →L[ℂ] s.π.E :=
  haveI : CompleteSpace (s.Z τ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  (s.Z τ).starProjection
abbrev L2Setting.R (φ : GA K (Fin n) → ℂ) : s.π.E →L[ℂ] s.π.E := Op s.π s.μ φ
abbrev L2Setting.Ov (w : Pl K) (h : GLv (Fin n) w → ℂ) : s.π.E →L[ℂ] s.π.E :=
  Op (s.π.comp (finitePlaceEmbeddingGL w) (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w)) (mv n w) h
def L2Setting.Eig {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (τ : Cusp K (Fin n)) (j : G →* GA K (Fin n))
    (m : Measure G) (h : G → ℂ) (lam : ℂ) : Prop :=
  ∃ hj : Continuous j, ∃ x ∈ s.Z τ, x ≠ 0 ∧ Op (s.π.comp j hj) m h x = lam • x
abbrev L2Setting.IsGaloisIntertwiner₂ (σ : K ≃+* K) (I : s.π.E ≃ₗᵢ[ℂ] s.π.E) : Prop := SimpleTraceFormula.IsCompositionOperator (AdelicUnipotentRadicals K n) s.hD (AutomorphicRepresentationsGL.cjE σ) I
abbrev cl {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (I : E ≃ₗᵢ[ℂ] E) : E →L[ℂ] E :=
  I.toContinuousLinearEquiv
def ProductTestFunction₃ {ι : Type} [Fintype ι] (w : ι → Pl K) (A : ArchimedeanGL₄ K n → ℂ) (f : ∀ i, GLv (Fin n) (w i) → ℂ) (y : GA K (Fin n)) : ℂ :=
  A y.1 * ((∏ i, f i (cp (w i) y.2)) * if ∀ x ∉ Set.range w, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0)
def IsCompactOpenSubgroup₄ {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) : Prop := IsOpen (U : Set G) ∧ IsCompact (U : Set G)
abbrev archimedeanInclusion : ArchimedeanGL₄ K n →* GA K (Fin n) := MonoidHom.inl _ _
end defs
section bc
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
  {T N : Finset (Pl F)}
abbrev pb {u : Pl F} {w : Pl L} (ρ : Rp (GLv (Fin n) w)) (ι : Fv F u ≃+* Fv L w) : Rp (GLv (Fin n) u) :=
  ⟨ρ.Y, ρ.π.comp (GeneralLinearGroup.map ι.toRingHom)⟩
abbrev pf {u : Pl F} {w : Pl L} (ι : Fv F u ≃+* Fv L w) (f : GLv (Fin n) u → ℂ) (g : GLv (Fin n) w) : ℂ :=
  f (GeneralLinearGroup.map ι.symm.toRingHom g)
abbrev wF (T N : Finset (Pl F)) : T ⊕ N → Pl F := Sum.elim (·.1) (·.1)
abbrev placesAboveIndexed (b : BaseChangeDecomposition σ m n T N) : (Fin (m + 1) × T) ⊕ N → Pl L := Sum.elim (fun p => b.wT p.2 p.1) b.w
def fT (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (v : T) (t : SimpleSupercuspidalType v.1 n) (κ : ℤ) : ∀ u : T, GLv (Fin n) u.1 → ℂ :=
  Function.update (fun u => doubleCosetIndicator₄ (U u.1) 1) v (t.f κ)
def fF (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (v : T) (t : SimpleSupercuspidalType v.1 n) (κ : ℤ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) :
    ∀ i, GLv (Fin n) (wF T N i) → ℂ
  | .inl u => fT U v t κ u
  | .inr u => f u
def fL (b : BaseChangeDecomposition σ m n T N) (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (v : T) (t : SimpleSupercuspidalType v.1 n) (κ : Fin (m + 1) → ℤ)
    (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) : ∀ i, GLv (Fin n) (placesAboveIndexed b i) → ℂ
  | .inl p => pf (b.ιT p.2 p.1) (fT U v t (κ p.1) p.2)
  | .inr u => φ u
def ArchimedeanTensorPower (b : BaseChangeDecomposition σ m n T N) (h : ArchimedeanGL₄ F n → ℂ) (y : ArchimedeanGL₄ L n) : ℂ := ∏ k, h ((b.eL (y, 1)).1.1 k).1
def splitFactorInclusion (b : BaseChangeDecomposition σ m n T N) (k : Fin (m + 1)) : G0 n T →* GA L (Fin n) := b.eL.symm.toMulEquiv.toMonoidHom.comp
  ((MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => G0 n T) k)))
def j0 (b : BaseChangeDecomposition σ m n T N) : G0 n T →* GA F (Fin n) := b.eF.symm.toMulEquiv.toMonoidHom.comp
  ((MonoidHom.inl _ _).comp (MonoidHom.inl _ _))
def Ok (L : Type) [Field L] [NumberField L] [Algebra F L] (T N : Finset (Pl F)) : Prop :=
  (∀ u ∈ T, Splits L u) ∧ (∀ u ∈ N, ¬ Splits L u) ∧ ∀ u ∉ T ∪ N, Unram L u
end bc
def One (P : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ), L2Setting K n c → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) (s : L2Setting K n c), 0 < n → 0 < c → P K n c s
def ProductOperatorOnCuspForm : Prop := One fun K _ _ n c s => ∀ (ι : Type) [Fintype ι] (w : ι → Pl K) (A : ArchimedeanGL₄ K n → ℂ),
  Function.Injective w → TensorTestFunction.T4 (mI K n) A →
  (∀ f, (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → (∃ i, CuspLoc (f i)) → Adm (AdelicUnipotentRadicals K n) s.hD (ProductTestFunction₃ w A f)) ∧
  ∀ τ : Cusp K (Fin n), Triv c τ →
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
def FinitenessAtFixedLevel : Prop := One fun K _ _ n c s => ∀ (h : ArchimedeanGL₄ K n → ℂ) (lam : ℂ) (U : ∀ w : Pl K, Subgroup (GLv (Fin n) w)),
  TensorTestFunction.T4 (mI K n) h → lam ≠ 0 → (∀ w, IsCompactOpenSubgroup₄ (U w)) → (∀ᶠ w in cofinite, U w = SymplecticTransfer.IntegralGLSubgroup w (Fin n)) →
  {τ : Cusp K (Fin n) | Triv c τ ∧ s.Eig τ archimedeanInclusion (mI K n) h lam ∧ ∀ w, Fixes (τ.loc w) (U w)}.Finite
def BaseFieldPositivity : Prop := One fun K _ _ n c s => ∀ τ : Cusp K (Fin n), Triv c τ → ∃ (h : ArchimedeanGL₄ K n → ℂ) (lam : ℂ),
  TensorTestFunction.T4 (mI K n) h ∧ lam ≠ 0 ∧ s.Eig τ archimedeanInclusion (mI K n) h lam ∧ ∀ (m : ℕ) (T N : Finset (Pl K)) (v : T) (t : SimpleSupercuspidalType v.1 n)
    (U J : ∀ u : Pl K, Subgroup (GLv (Fin n) u)), Disjoint T N → (∀ u, IsCompactOpenSubgroup₄ (U u) ∧ IsCompactOpenSubgroup₄ (J u)) →
    ∀ (τ' : Cusp K (Fin n)) (x : ℂ), Triv c τ' → HasTr (s.p τ' * s.R (ProductTestFunction₃ (wF T N) (cvF (mI K n) m fun _ => h)
      (fF U v t 0 fun u : N => doubleCosetIndicator₄ (J u.1) 1)) * s.p τ') x →
    0 ≤ x.re ∧ x.im = 0 ∧ (τ' = τ → (∃ l, t.In (τ.loc v.1) l) → (∀ u ∈ T, u ≠ v.1 → Fixes (τ.loc u) (U u)) →
      (∀ u ∈ N, Fixes (τ.loc u) (J u)) → (∀ u ∉ T ∪ N, (τ.loc u).Sph) → x ≠ 0)
def Two (P : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (σ : L ≃ₐ[F] L) (m n : ℕ)
    (c : ℝ), L2Setting F n ((m + 1) * c) → ∀ s : L2Setting L n c, (s.π.E ≃ₗᵢ[ℂ] s.π.E) → Prop) : Prop :=
  ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => ∀ (c : ℝ) (sF : L2Setting F n ((m + 1) * c)) (sL : L2Setting L n c) (I), 0 < c →
    sL.IsGaloisIntertwiner₂ σ.toRingEquiv I → P F L σ m n c sF sL I
def UpperFieldSpectralFiniteness : Prop := Two fun F L _ _ _ _ _ σ m n c _ s _ => ∀ (h : ArchimedeanGL₄ F n → ℂ) (lam : ℂ)
  (U : ∀ w : Pl L, Subgroup (GLv (Fin n) w)), TensorTestFunction.T4 (mI F n) h → lam ≠ 0 → (∀ w, IsCompactOpenSubgroup₄ (U w)) →
  (∀ᶠ w in cofinite, U w = SymplecticTransfer.IntegralGLSubgroup w (Fin n)) →
  {P : Cusp L (Fin n) | Triv c P ∧ (∃ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N),
    ∀ k, s.Eig P ((splitFactorInclusion b k).comp (MonoidHom.inl _ _)) (mI F n) h lam) ∧ ∀ w, Fixes (P.loc w) (U w)}.Finite
def ArchimedeanTestFunctions₂ : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => ∀ h : ArchimedeanGL₄ F n → ℂ, TensorTestFunction.T4 (mI F n) h →
  TensorTestFunction.T4 (mI F n) (cvF (mI F n) m fun _ => h) ∧ ∀ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N), TensorTestFunction.T4 (mI L n) (ArchimedeanTensorPower b h)
def LocalFieldTransport₂ : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] (n : ℕ) (u : Pl F) (w : Pl L)
  (ι : Fv F u ≃+* Fv L w), (∀ a, ‖ι a‖ = ‖a‖) →
  (∀ f : GLv (Fin n) u → ℂ, (IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ (pf ι f)) ∧ (IsLocallyConstantCompactSupport₂ f → CuspLoc f → CuspLoc (pf ι f))) ∧
  (∀ U : Subgroup (GLv (Fin n) u), IsCompactOpenSubgroup₄ U → IsCompactOpenSubgroup₄ (U.map (GeneralLinearGroup.map ι.toRingHom))) ∧
  (SymplecticTransfer.IntegralGLSubgroup u (Fin n)).map (GeneralLinearGroup.map ι.toRingHom) = SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧
  ∀ ρ : Rp (GLv (Fin n) w), ρ.Good → (pb ρ ι).Good ∧
    ∃ a : ℂ, ∀ f, IsLocallyConstantCompactSupport₂ f → opR (mv n w) ρ (pf ι f) = a • opR (mv n u) (pb ρ ι) f
def PlacesAndIwahoriCommutation : Prop := Two fun F L _ _ _ _ _ σ m n _ _ s I => ∀ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N), Ok L T N →
  Function.Injective (placesAboveIndexed b) ∧ (∀ x, x ∈ Set.range (placesAboveIndexed b) ↔ x ∈ b.SL) ∧
  (∀ (u : N) (g : GLv (Fin n) (b.w u)), (b.le u).θ n g = cp (b.w u) (AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL (b.w u) g)).2) ∧
  ∀ u : N, Unram L u.1 → ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv (AutomorphicRepresentationsGL.Iw (b.w u) n) h → Commute (cl I) (s.Ov (b.w u) h)
def TranslatedTraceIdentity : Prop := Two fun F L _ _ _ _ _ σ m n _ sF sL I => ∀ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N) (v : T)
  (t : SimpleSupercuspidalType v.1 n) (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (h : ArchimedeanGL₄ F n → ℂ), Ok L T N → (∀ u, IsCompactOpenSubgroup₄ (U u)) →
  TensorTestFunction.T4 (mI F n) h → ∃ C : ℂ, C ≠ 0 ∧ ∀ (κ : Fin (m + 1) → ℤ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ)
    (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ), IsCoprime (∑ k, κ k) n →
    (∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mv n _) (mv n _) Sep (a u) (φ u) (f u)) →
    ∀ g : G0 n T, g.2 v = 1 → ∃ x, HasTr (sL.π.L (splitFactorInclusion b 0 g) * (cl I * sL.R (ProductTestFunction₃ (placesAboveIndexed b) (ArchimedeanTensorPower b h) (fL b U v t κ φ))))
        (C * (∏ u, a u) * x) ∧
      HasTr (sF.π.L (j0 b g) * sF.R (ProductTestFunction₃ (wF T N) (cvF (mI F n) m fun _ => h) (fF U v t (∑ k, κ k) f))) x
def SeparationAndCuspidalExpansion : Prop := Two fun F L _ _ _ _ _ σ m n c sF sL I => ∀ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N) (v : T)
  (τ : Cusp F (Fin n)), Ok L T N → Triv ((m + 1) * c) τ → ∃ (HF : Cusp F (Fin n) → Prop) (HL : Cusp L (Fin n) → Prop),
  HF τ ∧ (∀ τ', Triv ((m + 1) * c) τ' → HF τ' → (∀ u : T, u ≠ v → IsIsomorphicRep (τ.loc u.1) (τ'.loc u.1)) ∧
    ∀ h lam, Integrable h (mI F n) → sF.Eig τ archimedeanInclusion (mI F n) h lam → sF.Eig τ' archimedeanInclusion (mI F n) h lam) ∧
  (∀ P, Triv c P → HL P → ∀ k, (∀ u : T, u ≠ v → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))) ∧
    ∀ h lam, Integrable h (mI F n) → sF.Eig τ archimedeanInclusion (mI F n) h lam →
      sL.Eig P ((splitFactorInclusion b k).comp (MonoidHom.inl _ _)) (mI F n) h lam) ∧
  ∀ (φ : GA L (Fin n) → ℂ) (f : GA F (Fin n) → ℂ) (C : ℂ) (gF : Finset (Cusp F (Fin n))) (gL : Finset (Cusp L (Fin n)))
    (xF : Cusp F (Fin n) → ℂ) (xL : Cusp L (Fin n) → ℂ),
    (∀ g : G0 n T, g.2 v = 1 → ∃ x, HasTr (sL.π.L (splitFactorInclusion b 0 g) * (cl I * sL.R φ)) (C * x) ∧
      HasTr (sF.π.L (j0 b g) * sF.R f) x) →
    (∀ τ' ∈ gF, Triv ((m + 1) * c) τ' ∧ HF τ' ∧ HasTr (sF.p τ' * sF.R f * sF.p τ') (xF τ')) →
    (∀ τ' ∉ gF, Triv ((m + 1) * c) τ' → HF τ' → ∀ y ∈ sF.Z τ', sF.R f y = 0) →
    (∀ P ∈ gL, Triv c P ∧ HL P ∧ HasTr (sL.p P * (cl I * sL.R φ) * sL.p P) (xL P)) →
    (∀ P ∉ gL, Triv c P → HL P → ∀ y ∈ sL.Z P, sL.R φ y = 0) →
    ∑ P ∈ gL, xL P = C * ∑ τ' ∈ gF, xF τ'
def TraceIdentityForChoice : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => ∀ (c : ℝ) (τ : Cusp F (Fin n)) (v : Pl F) (t : SimpleSupercuspidalType v n) (l : ℂ)
  (S₀ : Finset (Pl F)) (α : Pl F → Fin n → ℂ), 0 < c → Triv ((m + 1) * c) τ → t.In (τ.loc v) l → v ∈ S₀ →
  (∀ u ∉ S₀, Unram L u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖) →
  ∃ (CF : Set (Cusp F (Fin n))) (CL : Set (Cusp L (Fin n))), CF.Finite ∧ CL.Finite ∧
  (∀ τ' ∈ CF, Triv ((m + 1) * c) τ') ∧ (∀ P ∈ CL, Triv c P) ∧
  ∀ (T N : Finset (Pl F)) (hv : v ∈ T) (b : BaseChangeDecomposition σ m n T N), S₀ ⊆ T ∪ N → (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) →
  ∃ (gF : Finset (Cusp F (Fin n))) (gL : Finset (Cusp L (Fin n))) (aF : Cusp F (Fin n) → ℝ) (lF : Cusp F (Fin n) → ℂ)
    (aL : Cusp L (Fin n) → ℂ) (lL : Cusp L (Fin n) → Fin (m + 1) → ℂ) (C : ℂ), C ≠ 0 ∧ τ ∈ gF ∧ 0 < aF τ ∧
    (∀ τ' ∈ gF, τ' ∈ CF ∧ 0 ≤ aF τ' ∧ t.In (τ'.loc v) (lF τ') ∧ (∀ u ∈ T, u ≠ v → IsIsomorphicRep (τ.loc u) (τ'.loc u)) ∧
      ∀ u ∈ N, u ∉ S₀ → ∃ β, HeckeM (τ'.loc u) β ∧ ∀ i, β i ^ (m + 1) = α u i ^ (m + 1)) ∧
    (∀ P ∈ gL, P ∈ CL ∧ (∀ k, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) (lL P k)) ∧
      (∀ (u : T) k, u.1 ≠ v → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))) ∧
      ∀ u : N, u.1 ∉ S₀ → HeckeM (P.loc (b.w u)) fun i => α u.1 i ^ (m + 1)) ∧
    ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) n →
      ∑ P ∈ gL, aL P * ∏ k, lL P k ^ κ k = C * ∑ τ' ∈ gF, aF τ' * lF τ' ^ ∑ k, κ k
def SpectralComparisonConclusion : Prop := BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → BaseChangeAndInduction.LocalExponentBounds → CuspidalModelComparison → LF → WeakBaseChangeFibres → PrimeCyclicExtensionProperties → TraceIdentityForChoice → I1
end SimpleTraceFormula.SpectralComparison
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
def FiniteAdelesTrivialAt (S : Finset (Pl K)) : Subgroup (GA K (Fin n)) where
  carrier := {x | x.1 = 1 ∧ ∀ u ∈ S, cp u x.2 = 1}
  mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun u hu => by simp [ha.2 u hu, hb.2 u hu]⟩
  one_mem' := ⟨rfl, fun u _ => map_one _⟩
  inv_mem' := fun {a} ha => ⟨by simp [ha.1], fun u hu => by simp [ha.2 u hu]⟩
theorem mem_Cs {S : Finset (Pl K)} {x : GA K (Fin n)} : x ∈ FiniteAdelesTrivialAt S ↔ x.1 = 1 ∧ ∀ u ∈ S, cp u x.2 = 1 := Iff.rfl
theorem component_eq_one_of_mem_away {S : Finset (Pl K)} (k : FiniteAdelicGLAwayFrom₂ n S) {u} (h : u ∈ S) : cp u k.1 = 1 := by
  have := k.2
  simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf] at this
  exact this u h
theorem exists_commuting_factorization_at_place (u : Pl K) (g : GA K (Fin n)) : ∃ a c', (∀ c'' ∈ (finitePlaceEmbeddingGL (ι := Fin n) u).range, Commute a c'') ∧
    c' ∈ (finitePlaceEmbeddingGL (ι := Fin n) u).range ∧ g = a * c' :=
  ⟨g * (finitePlaceEmbeddingGL u (cp u g.2))⁻¹, finitePlaceEmbeddingGL u (cp u g.2), by
    rintro _ ⟨m, rfl⟩
    exact mul_localInclusion_comm u m _ (by simp [component_localEmbedding₂]), ⟨_, rfl⟩, by simp⟩
theorem exists_factorization_finiteAdelesTrivialAt (sf : Soft K n) (S : Finset (Pl K)) (g : GA K (Fin n)) : ∃ a c', (∀ c'' ∈ FiniteAdelesTrivialAt S, Commute a c'') ∧
    c' ∈ FiniteAdelesTrivialAt S ∧ g = a * c' := by
  obtain ⟨e, he⟩ := sf.spl S
  refine ⟨g * ((1, (e g.2).1.1) : GA K (Fin n))⁻¹, (1, (e g.2).1.1), fun x hx => ?_, ⟨rfl, fun u hu => component_eq_one_of_mem_away _ hu⟩, (inv_mul_cancel_right g _).symm⟩
  refine Prod.ext (by simp [hx.1]) (sf.ext _ _ fun w => ?_)
  show cp w ((g.2 * ((e g.2).1.1)⁻¹) * x.2) = cp w (x.2 * (g.2 * ((e g.2).1.1)⁻¹))
  by_cases hw : w ∈ S
  · simp only [map_mul, hx.2 w hw, one_mul, mul_one]
  · simp only [map_mul, map_inv, (he _).2 w hw, mul_inv_cancel, one_mul, mul_one]
def FactorSubgroups {r : Type} (Cq : r → Subgroup (GA K (Fin n))) (S : Finset (Pl K)) : r ⊕ Option S → Subgroup (GA K (Fin n))
  | .inl i => Cq i
  | .inr none => FiniteAdelesTrivialAt S
  | .inr (some u) => (finitePlaceEmbeddingGL u.1).range
theorem commute_of_snd_eq_one_of_fst_eq_one {a b : GA K (Fin n)} (h : a.2 = 1) (h' : b.1 = 1) : Commute a b :=
  Prod.ext (by simp [h']) (by simp [h])
theorem commute_localEmbedding_of_snd_eq_one {a : GA K (Fin n)} (h : a.2 = 1) (u) (m) : Commute a (finitePlaceEmbeddingGL u m) := mul_localInclusion_comm u m _ (by simp [h])
theorem CC_cc {r : Type} {Cq : r → Subgroup (GA K (Fin n))} {S : Finset (Pl K)} (q2 : ∀ i, ∀ x ∈ Cq i, x.2 = 1)
    (qc : ∀ i j, i ≠ j → ∀ a ∈ Cq i, ∀ b ∈ Cq j, Commute a b) (i j) (h : i ≠ j) (a) (ha : a ∈ FactorSubgroups Cq S i) (b)
    (hb : b ∈ FactorSubgroups Cq S j) : Commute a b := by
  rcases i with i | _ | u <;> rcases j with j | _ | u'
  · exact qc i j (fun e => h (e ▸ rfl)) a ha b hb
  · exact commute_of_snd_eq_one_of_fst_eq_one (q2 i a ha) hb.1
  · obtain ⟨m, rfl⟩ := hb; exact commute_localEmbedding_of_snd_eq_one (q2 i a ha) _ m
  · exact (commute_of_snd_eq_one_of_fst_eq_one (q2 j b hb) ha.1).symm
  · exact (h rfl).elim
  · obtain ⟨m, rfl⟩ := hb; exact mul_localInclusion_comm _ m _ (ha.2 _ u'.2)
  · obtain ⟨m, rfl⟩ := ha; exact (commute_localEmbedding_of_snd_eq_one (q2 j b hb) _ m).symm
  · obtain ⟨m, rfl⟩ := ha; exact (mul_localInclusion_comm _ m _ (hb.2 _ u.2)).symm
  · obtain ⟨m, rfl⟩ := ha; obtain ⟨m', rfl⟩ := hb
    have : u.1 ≠ u'.1 := fun e => h (by rw [Subtype.ext e])
    exact (mul_localInclusion_comm u.1 m _ (component_localInclusion_of_ne this m')).symm
theorem dec (π : UnitaryContinuousRep (GA K (Fin n))) {y : π.E} {S : Finset (Pl K)} {U : ∀ u : Pl K, Subgroup (GLv (Fin n) u)}
    {χ : ∀ u : Pl K, GLv (Fin n) u → ℂ} (hs : ∀ x ∈ FiniteAdelesTrivialAt S, (∀ w, cp w x.2 ∈ IntegralGLSubgroup w (Fin n)) → π.ρ x y = y)
    (hv : ∀ u ∈ S, ∀ a ∈ U u, π.ρ (finitePlaceEmbeddingGL u a) y = χ u a • y) (S' : Finset (Pl K)) (hS : S' ⊆ S) : ∀ g : GF K n,
    (∀ u ∈ S', cp u g ∈ U u) → (∀ u ∈ S, u ∉ S' → cp u g = 1) → (∀ w, w ∉ S → cp w g ∈ IntegralGLSubgroup w (Fin n)) →
    π.ρ ((1, g) : GA K (Fin n)) y = (∏ u ∈ S', χ u (cp u g)) • y := by
  induction S' using Finset.induction_on with
  | empty =>
    intro g _ h1 h2
    rw [Finset.prod_empty, one_smul]
    refine hs _ ⟨rfl, fun u hu => h1 u hu (by simp)⟩ fun w => ?_
    by_cases hw : w ∈ S
    · rw [h1 w hw (by simp)]; exact one_mem _
    · exact h2 w hw
  | insert u S'' hu ih =>
    intro g h0 h1 h2
    have uS := hS (Finset.mem_insert_self _ _)
    set g' := g * ((finitePlaceEmbeddingGL u (cp u g)).2)⁻¹ with hg'
    have ne : ∀ w, w ≠ u → cp w g' = cp w g := fun w hw => by
      rw [hg', map_mul, map_inv, component_localInclusion_of_ne hw, inv_one, mul_one]
    have eu : cp u g' = 1 := by rw [hg', map_mul, map_inv, component_localEmbedding₂, mul_inv_cancel]
    have E : ((1, g) : GA K (Fin n)) = (1, g') * finitePlaceEmbeddingGL u (cp u g) := by
      refine Prod.ext (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) ?_
      show g = g' * (finitePlaceEmbeddingGL u (cp u g)).2
      rw [hg', inv_mul_cancel_right]
    have e := ih (fun x hx => hS (Finset.mem_insert_of_mem hx)) g' (fun w hw => by
        rw [ne w (fun e => hu (e ▸ hw))]; exact h0 w (Finset.mem_insert_of_mem hw))
      (fun w hw hn => by
        by_cases e : w = u
        · rw [e, eu]
        · rw [ne w e]; exact h1 w hw (by simp [e, hn]))
      (fun w hw => by
        rw [ne w (fun e => hw (e ▸ uS))]; exact h2 w hw)
    rw [E, map_mul]
    show π.ρ (1, g') (π.ρ (finitePlaceEmbeddingGL u (cp u g)) y) = _
    rw [hv u uS _ (h0 u (Finset.mem_insert_self _ _)), map_smul, e, Finset.prod_insert hu, smul_smul]
    refine congrArg (fun z : ℂ => (_ * z) • y) (Finset.prod_congr rfl fun w hw => ?_)
    rw [ne w (fun e => hu (e ▸ hw))]
theorem core (sf : Soft K n) (brg : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) {r : Type} [Fintype r]
    (Cq : r → Subgroup (GA K (Fin n))) (q2 : ∀ i, ∀ x ∈ Cq i, x.2 = 1)
    (qc : ∀ i j, i ≠ j → ∀ a ∈ Cq i, ∀ b ∈ Cq j, Commute a b)
    (qs : ∀ i g, ∃ a c', (∀ c'' ∈ Cq i, Commute a c'') ∧ c' ∈ Cq i ∧ g = a * c')
    (Bq : r → Set ((s.π.E →L[ℂ] s.π.E) × ℂ))
    (hBq : ∀ i, ∀ p ∈ Bq i, ∀ D : s.π.E →L[ℂ] s.π.E, (∀ x ∈ Cq i, Commute D (s.π.L x)) → Commute D p.1)
    {τ : Cusp K (Fin n)} (t : Triv c τ) (neq : ∀ i, ∃ x ∈ s.Z τ, x ≠ 0 ∧ Sat s.π (Bq i) x)
    (S : Finset (Pl K)) (U : ∀ u : Pl K, Subgroup (GLv (Fin n) u)) (χ : ∀ u : Pl K, GLv (Fin n) u → ℂ)
    (hy : ∀ u ∈ S, ∃ y : (τ.loc u).Y, y ≠ 0 ∧ ∀ a ∈ U u, (τ.loc u).π a y = χ u a • y)
    (sph : ∀ w, w ∉ S → (τ.loc w).Sph) :
    ∃ y ∈ s.Z τ, y ≠ 0 ∧ (∀ i, Sat s.π (Bq i) y) ∧ ∀ g : GF K n, (∀ u ∈ S, cp u g ∈ U u) →
      (∀ w, w ∉ S → cp w g ∈ IntegralGLSubgroup w (Fin n)) → s.π.ρ ((1, g) : GA K (Fin n)) y = (∏ u ∈ S, χ u (cp u g)) • y := by
  have b := brg K n c s.μ s.D s.hD hn hc
  have hZ : s.π.IrrSub (s.Z τ) := (b.2.2.1 _).2 ⟨τ, t, rfl⟩
  let B : r ⊕ Option S → Set ((s.π.E →L[ℂ] s.π.E) × ℂ) := fun i => match i with
    | .inl i => Bq i
    | .inr none => {p | ∃ x ∈ FiniteAdelesTrivialAt S, (∀ w, cp w x.2 ∈ IntegralGLSubgroup w (Fin n)) ∧ p = (s.π.L x, 1)}
    | .inr (some u) => {p | ∃ a ∈ U u.1, p = (s.π.L (finitePlaceEmbeddingGL u.1 a), χ u.1 a)}
  obtain ⟨y, yZ, y0, hs⟩ := meet_all (π := s.π) hZ (FactorSubgroups Cq S) (CC_cc q2 qc) (fun i g => by
      rcases i with i | _ | u
      · exact qs i g
      · exact exists_factorization_finiteAdelesTrivialAt sf S g
      · exact exists_commuting_factorization_at_place u.1 g) B (fun i p hp D hD => by
      rcases i with i | _ | u
      · exact hBq i p hp D hD
      · obtain ⟨x, hx, -, rfl⟩ := hp; exact hD x hx
      · obtain ⟨a, -, rfl⟩ := hp; exact hD _ ⟨a, rfl⟩) (fun i => by
      rcases i with i | _ | u
      · exact neq i
      · obtain ⟨x, xZ, x0, hx⟩ := (b.2.2.2.2.2.2.2.1 τ t S).1 sph
        refine ⟨x, xZ, x0, ?_⟩
        rintro _ ⟨g, hg, hk, rfl⟩
        have e := hx ⟨g.2, by
          simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf]; exact fun v hv => hg.2 v hv⟩ (if_pos hk)
        show s.π.ρ g x = (1 : ℂ) • x
        rw [one_smul, show g = (1, g.2) from Prod.ext hg.1 rfl]
        exact e
      · obtain ⟨y, y0, hy'⟩ := hy u.1 u.2
        obtain ⟨il, φ, φ0, iφ, it⟩ := b.2.2.2.2.2.2.1 τ t u.1
        have inj : φ y ≠ 0 := fun e => by
          have := il.1.2.2 (LinearMap.ker φ) fun g z hz => by
            rw [LinearMap.mem_ker] at hz ⊢
            rw [it, hz, map_zero]
          rcases this with h | h
          · exact y0 ((Submodule.eq_bot_iff _).1 h y e)
          · exact φ0 (LinearMap.ker_eq_top.1 h)
        refine ⟨φ y, iφ y, inj, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        show s.π.ρ (finitePlaceEmbeddingGL u.1 a) (φ y) = χ u.1 a • φ y
        rw [← it, hy' a ha, map_smul]) Finset.univ
  refine ⟨y, yZ, y0, fun i => hs (.inl i) (Finset.mem_univ _), fun g h1 h2 => ?_⟩
  exact dec s.π (U := U) (fun x hx hk => by
      have := hs (.inr none) (Finset.mem_univ _) (s.π.L x, 1) ⟨x, hx, hk, rfl⟩
      simp only [one_smul] at this; exact this) (fun u hu a ha => hs (.inr (some ⟨u, hu⟩)) (Finset.mem_univ _) (s.π.L (finitePlaceEmbeddingGL u a), χ u a) ⟨a, ha, rfl⟩)
    S (Finset.Subset.refl _) g h1 (fun u hu hn => (hn hu).elim) h2
end SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.Loct
section abs
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
theorem locallyConstantCompactSupport_comp_symm (Θ : G ≃ₜ* G') {f : G → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (fun g => f (Θ.symm g)) :=
  ⟨h.1.comp_continuous Θ.symm.continuous, h.2.comp_homeomorph Θ.symm.toHomeomorph⟩
theorem co (Θ : G ≃ₜ* G') (φ : G →* G') (hφ : ∀ x, φ x = Θ x) {U : Subgroup G} (h : SpectralComparison.IsCompactOpenSubgroup₄ U) : SpectralComparison.IsCompactOpenSubgroup₄ (U.map φ) := by
  have e : ((U.map φ : Subgroup G') : Set G') = Θ.toHomeomorph '' (U : Set G) := by
    ext x; simp [hφ]; rfl
  exact ⟨by rw [e]; exact Θ.toHomeomorph.isOpenMap _ h.1, by rw [e]; exact h.2.image Θ.toHomeomorph.continuous⟩
theorem good (φ : G →* G') (hc : Continuous φ) (hs : Function.Surjective φ) {ρ : Rp G'} (h : ρ.Good) :
    (⟨ρ.Y, ρ.π.comp φ⟩ : Rp G).Good := by
  refine ⟨fun ξ => (h.1 ξ).preimage hc, h.2.1, fun W hW => h.2.2 W fun g ξ hξ => ?_⟩
  obtain ⟨x, rfl⟩ := hs g
  exact hW x ξ hξ
variable [MeasurableSpace G] [MeasurableSpace G'] [LG G] [LG G']
theorem convolutionOperator_transport_eq_smul (Θ : G ≃ₜ* G') (φ : G →* G') (hφ : ∀ x, φ x = Θ x) (μ : Measure G) [IsTwoSidedHaarMeasure μ] (μ' : Measure G') [IsTwoSidedHaarMeasure μ']
    (l : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (l' : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G') (ρ : Rp G') (hs : SymplecticTransfer.Smooth ρ.π) :
    ∃ a : ℂ, ∀ f, IsLocallyConstantCompactSupport₂ f → opR μ' ρ (fun g => f (Θ.symm g)) = a • opR μ (⟨ρ.Y, ρ.π.comp φ⟩ : Rp G) f := by
  have cφ : Continuous φ := by
    have : (φ : G → G') = Θ := funext hφ
    rw [this]; exact Θ.continuous
  have sφ : Function.Surjective φ := fun y => ⟨Θ.symm y, by rw [hφ]; simp⟩
  have hs' : SymplecticTransfer.Smooth (ρ.π.comp φ) := fun ξ => (hs ξ).preimage cφ
  have : (μ.map Θ).IsHaarMeasure := Θ.toMulEquiv.isHaarMeasure_map μ Θ.continuous Θ.symm.continuous
  have hc : μ.map Θ = Measure.haarScalarFactor (μ.map Θ) μ' • μ' := Measure.isMulLeftInvariant_eq_smul _ _
  set c := Measure.haarScalarFactor (μ.map Θ) μ' with hcd
  have c0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact (Measure.IsHaarMeasure.toIsOpenPosMeasure (μ := μ.map Θ)).open_pos Set.univ isOpen_univ Set.univ_nonempty (by rw [hc]; rfl)
  refine ⟨((c : ℂ))⁻¹, fun f hf => ?_⟩
  refine (((operatorDatum _ μ' l').2 ρ hs).2.1 _ _ (locallyConstantCompactSupport_comp_symm Θ hf) fun L y => ?_).symm
  have B := ((operatorDatum _ μ l).2 (⟨ρ.Y, ρ.π.comp φ⟩ : Rp G) hs').1 f hf L y
  have m : ∫ g, f (Θ.symm g) * L (ρ.π g y) ∂(μ.map Θ) = ∫ x, f x * L (ρ.π (φ x) y) ∂μ := by
    refine (Θ.toHomeomorph.measurableEmbedding.integral_map (μ := μ) _).trans ?_
    exact integral_congr_ae (.of_forall fun x => by
      change f (Θ.symm (Θ x)) * L (ρ.π (Θ x) y) = f x * L (ρ.π (φ x) y)
      rw [hφ, Θ.symm_apply_apply])
  rw [hc, integral_smul_nnreal_measure] at m
  have c1 : (c : ℂ) ≠ 0 := by exact_mod_cast c0
  rw [NNReal.smul_def, Complex.real_smul] at m
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, B]
  have e : ∫ g, f g * L (ρ.π (φ g) y) ∂μ = ((c : ℝ) : ℂ) * ∫ g, f (Θ.symm g) * L (ρ.π g y) ∂μ' := m.symm
  refine Eq.trans (congrArg (fun z => (c : ℂ)⁻¹ * z) e) ?_
  field_simp
theorem cusp_tr (Θ : G ≃ₜ* G') {N : Subgroup G} {N' : Subgroup G'} (hN : ∀ x, x ∈ N ↔ Θ x ∈ N') (f : G → ℂ)
    (hf : ∀ [MeasurableSpace N] [BorelSpace N] (ν : Measure N), ν.IsHaarMeasure → ∀ x y, ∫ u, f (x * u.1 * y) ∂ν = 0)
    [MeasurableSpace N'] [BorelSpace N'] (ν : Measure N') (hν : ν.IsHaarMeasure) (x y : G') :
    ∫ u, f (Θ.symm (x * u.1 * y)) ∂ν = 0 := by
  let e : N' ≃ₜ* N :=
    { toFun := fun u => ⟨Θ.symm u.1, (hN _).2 (by simp)⟩
      invFun := fun v => ⟨Θ v.1, (hN _).1 v.2⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      continuous_toFun := (Θ.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Θ.continuous.comp continuous_subtype_val).subtype_mk _ }
  letI : MeasurableSpace N := borel _
  haveI : BorelSpace N := ⟨rfl⟩
  have hh : (ν.map e).IsHaarMeasure := e.toMulEquiv.isHaarMeasure_map ν e.continuous e.symm.continuous
  have h0 := hf (ν.map e) hh (Θ.symm x) (Θ.symm y)
  have h1 := e.toHomeomorph.measurableEmbedding.integral_map (μ := ν) (fun u : N => f (Θ.symm x * u.1 * Θ.symm y))
  refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) (h1.symm.trans h0)
  change f (Θ.symm (x * u.1 * y)) = f (Θ.symm x * Θ.symm u.1 * Θ.symm y)
  simp only [map_mul]
theorem map_cl (φ : G →* G') (sφ : Function.Surjective φ) {S : Set G} {S' : Set G'} (h : ∀ g, g ∈ S ↔ φ g ∈ S') :
    (Subgroup.closure S).map φ = Subgroup.closure S' := by
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  obtain ⟨x, rfl⟩ := sφ x
  refine ⟨?_, fun hx => ⟨x, (h x).2 hx, rfl⟩⟩
  rintro ⟨y, hy, e⟩
  exact e ▸ (h y).1 hy
end abs
end SimpleTraceFormula.Loct
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
open Loct
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {n : ℕ} {u : Pl F} {w : Pl L}
def Loct.Th (n : ℕ) (ι : Fv F u ≃+* Fv L w) (h : ∀ a, ‖ι a‖ = ‖a‖) : GLv (Fin n) u ≃ₜ* GLv (Fin n) w where
  toFun := GeneralLinearGroup.map ι.toRingHom
  invFun := GeneralLinearGroup.map ι.symm.toRingHom
  left_inv := fun g => Units.ext (Matrix.ext fun _ _ => by simp)
  right_inv := fun g => Units.ext (Matrix.ext fun _ _ => by simp)
  map_mul' := map_mul _
  continuous_toFun := SymplecticTransfer.glMap_cont (AddMonoidHomClass.isometry_of_norm ι.toRingHom h).continuous
  continuous_invFun := SymplecticTransfer.glMap_cont (AddMonoidHomClass.isometry_of_norm ι.symm.toRingHom fun a => by
    have := h (ι.symm a)
    simpa using this.symm).continuous
theorem Loct.sur (ι : Fv F u ≃+* Fv L w) : Function.Surjective (GeneralLinearGroup.map (n := Fin n) ι.toRingHom) :=
  fun y => ⟨GeneralLinearGroup.map ι.symm.toRingHom y, Units.ext (Matrix.ext fun _ _ => by simp)⟩
theorem Loct.ent (ι : Fv F u ≃+* Fv L w) (g : GLv (Fin n) u) (i j) :
    (GeneralLinearGroup.map (n := Fin n) ι.toRingHom g).val i j = ι (g.val i j) := rfl
theorem Loct.map_integralGLSubgroup_of_isometry (ι : Fv F u ≃+* Fv L w) (h : ∀ a, ‖ι a‖ = ‖a‖) :
    (SymplecticTransfer.IntegralGLSubgroup u (Fin n)).map (GeneralLinearGroup.map ι.toRingHom) = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  refine map_cl _ (sur ι) fun g => ?_
  have e : ∀ g : GLv (Fin n) u, SymplecticTransfer.IsIntegralMatrix₃ u g.val ↔ SymplecticTransfer.IsIntegralMatrix₃ w (GeneralLinearGroup.map (n := Fin n) ι.toRingHom g).val :=
    fun g => forall_congr' fun i => forall_congr' fun j => by rw [ent, h]
  change (SymplecticTransfer.IsIntegralMatrix₃ u g.val ∧ SymplecticTransfer.IsIntegralMatrix₃ u (g⁻¹).val) ↔ (SymplecticTransfer.IsIntegralMatrix₃ w _ ∧ SymplecticTransfer.IsIntegralMatrix₃ w _)
  rw [e g, e g⁻¹, map_inv]
theorem Loct.nc (ι : Fv F u ≃+* Fv L w) (c : Fin n) :
    (MaximalUnipotentRadical u c).map (GeneralLinearGroup.map ι.toRingHom) = MaximalUnipotentRadical w c := by
  refine map_cl _ (sur ι) fun g => forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => ?_
  rw [ent]
  have : ((1 : Matrix (Fin n) (Fin n) (Fv L w)) a b) = ι ((1 : Matrix (Fin n) (Fin n) (Fv F u)) a b) := by
    by_cases h : a = b
    · subst h; rw [one_apply_eq, one_apply_eq, map_one]
    · rw [one_apply_ne h, one_apply_ne h, map_zero]
  rw [this]
  exact ι.injective.eq_iff.symm
end
open SimpleTraceFormula.SpectralComparison.Loct
theorem loct_holds₂ : LocalFieldTransport₂ := by
  intro F L _ _ _ _ n u w ι hι
  have hφ : ∀ x, GeneralLinearGroup.map ι.toRingHom x = Th n ι hι x := fun _ => rfl
  refine ⟨fun f => ⟨fun h => locallyConstantCompactSupport_comp_symm (Th n ι hι) h, fun h hc c hb _ _ ν hν x y => ?_⟩, fun U hU => co (Th n ι hι) _ hφ hU,
    map_integralGLSubgroup_of_isometry ι hι, fun ρ hρ => ⟨good _ (Th n ι hι).continuous (sur ι) hρ, ?_⟩⟩
  · refine cusp_tr (Th n ι hι) (N := MaximalUnipotentRadical u c) (N' := MaximalUnipotentRadical w c) (fun x => ?_) f (fun ν hν x y => hc c hb ν hν x y) ν hν x y
    rw [← nc ι c]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => (Th n ι hι).injective e ▸ h⟩
  · exact convolutionOperator_transport_eq_smul (Th n ι hι) _ hφ (mv n u) (mv n w) lGrp_GLv lGrp_GLv ρ hρ.1
end SimpleTraceFormula.SpectralComparison
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.Loct
section abs
variable {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group H] [TopologicalSpace H]
theorem map_eq (Θ : G ≃ₜ* G) (μ : Measure G) [μ.IsHaarMeasure] {K : Set G} (hc : IsCompact K) (ho : IsOpen K)
    (hn : K.Nonempty) (hK : Θ ⁻¹' K = K) : μ.map Θ = μ := by
  have : (μ.map Θ).IsHaarMeasure := Θ.toMulEquiv.isHaarMeasure_map μ Θ.continuous Θ.symm.continuous
  have e : μ.map Θ = Measure.haarScalarFactor (μ.map Θ) μ • μ := Measure.isMulLeftInvariant_eq_smul _ _
  set c := Measure.haarScalarFactor (μ.map Θ) μ
  have a : (μ.map Θ) K = μ K := by
    refine (Measure.map_apply (f := (Θ : G → G)) (map_continuous Θ).measurable ho.measurableSet).trans ?_
    rw [hK]
  have p : μ K ≠ 0 := (ho.measure_pos μ hn).ne'
  have t : μ K ≠ ∞ := hc.measure_lt_top.ne
  rw [e, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at a
  have c1 : ((c : ℝ≥0∞)) = 1 := by
    have := (ENNReal.mul_left_inj p t (a := (c : ℝ≥0∞)) (b := 1)).1 (by rw [one_mul]; exact a)
    exact this
  have : c = 1 := by exact_mod_cast c1
  rw [e, this, one_smul]
theorem op_comm (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (j : G →* H) (hj : Continuous j) (μ : Measure G) (Θ : G ≃ₜ* G) (hμ : μ.map Θ = μ)
    (h : G → ℂ) (hh : ∀ x, h (Θ x) = h x) (I : π.E ≃ₗᵢ[ℂ] π.E) (hI : ∀ g v, I (π.ρ (j (Θ g)) v) = π.ρ (j g) (I v)) :
    Commute (I.toContinuousLinearEquiv : π.E →L[ℂ] π.E) (Op (π.comp j hj) μ h) := by
  by_cases hi : Integrable h μ
  · refine ContinuousLinearMap.ext fun v => ?_
    have e : ∀ y, Op (π.comp j hj) μ h y = ∫ x, h x • π.ρ (j x) y ∂μ := fun y => by
      rw [Op, dif_pos hi]; rfl
    change I (Op (π.comp j hj) μ h v) = Op (π.comp j hj) μ h (I v)
    rw [e, e]
    have i1 : Integrable (fun x => h x • π.ρ (j x) v) μ := (π.comp j hj).op_int hi v
    have a := (I.toContinuousLinearEquiv : π.E →L[ℂ] π.E).integral_comp_comm i1
    refine a.symm.trans ?_
    have b := Θ.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
      (fun y => (I.toContinuousLinearEquiv : π.E →L[ℂ] π.E) (h y • π.ρ (j y) v))
    have hμ' : μ.map Θ.toHomeomorph = μ := hμ
    rw [hμ'] at b
    refine b.trans (integral_congr_ae (.of_forall fun x => ?_))
    change I (h (Θ x) • π.ρ (j (Θ x)) v) = h x • π.ρ (j x) (I v)
    rw [map_smul, hI, hh]
  · have : Op (π.comp j hj) μ h = 0 := by rw [Op, dif_neg hi]
    rw [this]; exact Commute.zero_right _
end abs
end SimpleTraceFormula.Loct
end
end
