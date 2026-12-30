import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AdelicMeasuresSpectralDensities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open LocalCorrespondence (lf)
section au
open UnitaryConverseTheorem
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def EigU (S : Finset (RamanujanSelberg.Pl K)) (t : RamanujanSelberg.Pl K → Fin n → ℂ) (φ : GLAdeles K n → ℂ) : Prop := ∀ v ∉ S,
  (∀ x ∈ RamanujanSelberg.KO v n, ∀ g, φ (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) = φ g) ∧ ∀ (x : GL (Fin n) (v.adicCompletion K)) g,
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) ((x : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n), φ (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v h.out) = sphericalHeckeEigenvalue₂ v (t v) x * φ g
def IsModerateGrowthHeckeModule (S : Finset (RamanujanSelberg.Pl K)) (t : RamanujanSelberg.Pl K → Fin n → ℂ) (V : Submodule ℂ (GLAdeles K n → ℂ)) : Prop := V ≠ ⊥ ∧
  (∀ φ ∈ V, UnitaryConverseTheorem.A.Sm (fun g => φ (LocalHarmonicAnalysis.FlathNumberField.tG g)) ∧ (∀ γ a, φ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * a) = φ a) ∧ ∀ g, SymplecticTransfer.rt g φ ∈ V) ∧
  V ≤ Submodule.span ℂ {ψ | ∃ φ ∈ V, EigU S t φ ∧ ∃ g, ψ = SymplecticTransfer.rt g φ}
instance instMeasurableSpaceGA_artinConjecture : MeasurableSpace (GLAdeles K n) := borel _
def IsEquivariantMapToSections (V : Submodule ℂ (GLAdeles K n → ℂ)) {l : UnitaryConverseTheorem.Lev n} (B : SymplecticTransfer.URep (L1 K l)) (H : (GLAdeles K n → ℂ) →ₗ[ℂ] (GLAdeles K n → B.E)) : Prop :=
  (∃ φ ∈ V, H φ ≠ 0) ∧ ∀ φ ∈ V, Continuous (H φ) ∧ (∀ y p a, HasLeviComponent₂ l y p → H φ (p * a) = B.ρ y (H φ a)) ∧
    (∀ g, H (SymplecticTransfer.rt g φ) = SymplecticTransfer.rt g (H φ)) ∧ ∀ (μ : Measure (GLAdeles K n)) (β : GLAdeles K n → ℂ), μ.IsHaarMeasure → Continuous β →
      HasCompactSupport β → (fun g => ∫ h, β h * φ (g * h) ∂μ) ∈ V →
      H (fun g => ∫ h, β h * φ (g * h) ∂μ) = fun g => ∫ h, β h • H φ (g * h) ∂μ
def CuspidalSupportExists : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) S t (V : Submodule ℂ (GLAdeles K n → ℂ)), 1 ≤ n → IsModerateGrowthHeckeModule S t V →
  ∃ (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (R : LeviCuspRealisation l ρ) (H : _), IsEquivariantMapToSections V R.B H ∧ TwistedTraceFormula.S.BlockCoefficientsGelfandEigenvalues l R
def CuspidalExponentExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) S t (V : Submodule ℂ (GLAdeles K n → ℂ)) (l : UnitaryConverseTheorem.Lev n)
  (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (R : LeviCuspRealisation l ρ) H, 1 ≤ n → (∀ v i, t v i ≠ 0) → IsModerateGrowthHeckeModule S t V → IsEquivariantMapToSections V R.B H →
  ∃ (s : Fin l.β.r → ℂ) (H' : _), IsEquivariantMapToSections V R.B H' ∧ ∀ φ ∈ V, ∀ x g,
    H' φ (UnitaryConverseTheorem.B.SplitCentreHom K l (.ofAdd x) * g) = exp (∑ i, s i * x i) • H' φ g
end au
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
section ts
variable [IsTotallyComplex k]
def IsArchimedeanElement (g : RamanujanSelberg.G k r) : Prop := ∀ v, cpt v g = 1
def htI (g : RamanujanSelberg.G k r) : ℝ := 1 + ∑ w : InfinitePlace k, ∑ i, ∑ j, (‖(g.val i j).1 w‖ + ‖((g⁻¹).val i j).1 w‖)
def IsSmoothAtInfinity₃ (f : RamanujanSelberg.G k r → ℂ) : Prop := ∀ l : List (LieAlgebraBasisIndex k r), Continuous (der l f) ∧ ∀ (a : LieAlgebraBasisIndex k r) g,
  DifferentiableAt ℝ (fun t : ℝ => der l f (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0
def IsSmoothAutomorphicModerateGrowth (f : RamanujanSelberg.G k r → ℂ) : Prop := IsSmoothAtInfinity₃ f ∧ (∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g) ∧ (∃ L, 0 < L ∧ Lev L f) ∧
  ∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ A : ℝ, ∀ l, ∃ C : ℝ, ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ g, IsArchimedeanElement g → ‖der l f (a * g * b)‖ ≤ C * htI g ^ A
def IsAdelicTestFunction₂ (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ) : Prop := IsSmoothAtInfinity₃ β ∧ IsSmoothAtInfinity₃ (fun g => β g⁻¹) ∧ HasCompactSupport β ∧
  (∃ L, 0 < L ∧ Lev L β ∧ Lev L fun g => β g⁻¹) ∧ ∀ v ∉ Sg, (∀ g, β g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) ∧
    ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, β (g * RamanujanSelberg.finitePlaceEmbedding v x) = β g
end ts
def Fix.R (Z : Fix k r) (β f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : ℂ := ∫ h, β h * f (g * h) ∂Z.μ
def IsHeckeEigenfunctionAt (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) (f : RamanujanSelberg.G k r → ℂ) : Prop := (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg,
  (∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ m, x v m = ∑ i, t i ^ m) ∧ (∀ y ∈ RamanujanSelberg.KO v r, ∀ g, f (g * RamanujanSelberg.finitePlaceEmbedding v y) = f g) ∧
    ∀ y g, RamanujanSelberg.hecke v y f g = evX x v y⁻¹ * f g
def Fix.L2 (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) : Prop := Continuous w ∧ (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) ∧
  (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) ∧ MemLp w 2 (Z.μ.restrict Z.D)
def Fix.IsMixedSpectralMeasure (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (w w' : RamanujanSelberg.G k r → ℂ) (ν : Measure (Dat k)) (d : Dat k → ℂ) : Prop :=
  IsFiniteMeasure ν ∧ Measurable d ∧ (∀ x, ‖d x‖ ≤ 1) ∧
  (∀ᵐ x ∂ν, (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ t : Fin r → ℂ, (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m) ∧
  ∀ l l' : LocalElementWord k r, (∀ p ∈ l ++ l', p.1 ∉ Sg) → ∫ x, evW l x * star (evW l' x) * d x ∂ν = ∫ g in Z.D, hkW l w g * star (hkW l' w' g) ∂Z.μ
def GE1 : Prop := ∀ (X G : Type) [MeasurableSpace X] [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure X) [IsFiniteMeasure ν] (μ : Measure G) [SigmaFinite μ] (κ : G → Lp ℂ 2 ν), Continuous κ →
  ∃ e : X × G → ℂ, Measurable e ∧ ∀ᵐ g ∂μ, (fun x => e (x, g)) =ᵐ[ν] κ g
def BilinearSpectralMeasure : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w w' : RamanujanSelberg.G k r → ℂ), Z.L2 Sg w → Z.L2 Sg w' →
  (∃ ν d, Z.IsMixedSpectralMeasure Sg w w' ν d ∧ ν Set.univ ≤ eLpNorm w 2 (Z.μ.restrict Z.D) * eLpNorm w' 2 (Z.μ.restrict Z.D)) ∧
  (∀ ν d ν' d', Z.IsMixedSpectralMeasure Sg w w' ν d → Z.IsMixedSpectralMeasure Sg w w' ν' d' → ∀ F, IsBoundedMeasurable₃ F → ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν') ∧
  (∀ ν, Z.IsSphericalSpectralMeasure Sg w ν → Z.IsMixedSpectralMeasure Sg w w ν 1) ∧
  (∀ ν d ν' d', Z.IsMixedSpectralMeasure Sg w w' ν d → Z.IsMixedSpectralMeasure Sg w' w ν' d' → ∀ F, IsBoundedMeasurable₃ F → ∫ x, F x * d x ∂ν = star (∫ x, star (F x) * d' x ∂ν')) ∧
  ∀ (w₁ : RamanujanSelberg.G k r → ℂ) (a : ℂ) ν d ν₁ d₁ ν₂ d₂, Z.L2 Sg w₁ → Z.IsMixedSpectralMeasure Sg w w' ν d → Z.IsMixedSpectralMeasure Sg w₁ w' ν₁ d₁ →
    Z.IsMixedSpectralMeasure Sg (a • w + w₁) w' ν₂ d₂ → ∀ F, IsBoundedMeasurable₃ F → ∫ x, F x * d₂ x ∂ν₂ = a * ∫ x, F x * d x ∂ν + ∫ x, F x * d₁ x ∂ν₁
def Key : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ)
  (F : Dat k → ℂ), IsBoundedMeasurable₃ F → (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) →
  (∀ x, F x ≠ 0 → ∀ (f : RamanujanSelberg.G k r → ℂ) (τ : ℂ), IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 →
    (∑ j, star (m j x) • Z.R (fun g => star (β j g⁻¹)) (∑ i, m i x • Z.R (β i) f)) = τ • f → τ = 0) →
  ∀ (w w' : RamanujanSelberg.G k r → ℂ) (ν : Fin n → Measure (Dat k)) (d : Fin n → Dat k → ℂ), Z.L2 Sg w → Z.L2 Sg w' →
    (∀ i, Z.IsMixedSpectralMeasure Sg (Z.R (β i) w) w' (ν i) (d i)) → ∑ i, ∫ x, F x * m i x * d i x ∂ν i = 0
def EigenfunctionCuspidalSupport₂ : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x (f : RamanujanSelberg.G k r → ℂ), IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 →
  ∃ S : RamanujanSelberg.RealIsobaricSum k, (∀ i, Sph (S.f i).φ) ∧ S.rank = r ∧ ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m
def EigenfunctionFinitePlace : Prop := AllL fun _ _ rec => ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x S (f β : RamanujanSelberg.G k r → ℂ) (v : RamanujanSelberg.Pl k)
  (U : Subgroup ((lf v).G r)) (σ σ' : LocalCorrespondence.Irr (lf v) r) (s : Finset ((lf v).G r)) (c : (lf v).G r → ℂ) (τ : ℂ),
  IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → IsDatumOfIsobaricSum Sg r S x → v ∈ Sg → IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' → IsAdelicTestFunction₂ Sg β →
  IsOpen (U : Set ((lf v).G r)) → IsCompact (U : Set ((lf v).G r)) → (∀ y : σ'.V, (∀ u ∈ U, σ'.π u y = y) → ∑ g ∈ s, c g • σ'.π g y = 0) →
  ∀ β' : RamanujanSelberg.G k r → ℂ, IsAdelicTestFunction₂ Sg β' → (∀ u ∈ U, ∀ g, β' (RamanujanSelberg.finitePlaceEmbedding v u * g) = β' g) →
  Z.R β (fun g => ∑ y ∈ s, c y * Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) = τ • f → τ = 0
def EigenfunctionInfiniteCenter : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x S (f β : RamanujanSelberg.G k r → ℂ) (p : InfinitePlace k) (cj : Bool) (u τ : ℂ),
  IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → IsDatumOfIsobaricSum Sg r S x → IsAdelicTestFunction₂ Sg β →
  let J : GL (Fin r) ℂ →* RamanujanSelberg.G k r := if cj then (complexPlaceInclusion₂ p).comp (GeneralLinearGroup.map (starRingEnd ℂ)) else complexPlaceInclusion₂ p
  let e := ∏ i, ((formInfinitesimalCharacter (S.f i) (if cj then ComplexEmbedding.conjugate p.embedding else p.embedding)).map (u - ·)).prod
  Z.R β (RamanujanSelberg.capelli J u f - e • f) = τ • f → τ = 0
def ModOf : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x (f : RamanujanSelberg.G k r → ℂ) (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r),
  RamanujanSelberg.IsAdelicModelComparison e → IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → ∃ (t : RamanujanSelberg.Pl k → Fin r → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)),
    (∀ v i, t v i ≠ 0) ∧ (∀ v ∉ Sg, ∀ m, x v m = ∑ i, (t v i)⁻¹ ^ m) ∧ f ∈ V ∧
    IsModerateGrowthHeckeModule Sg t (V.map (LinearMap.funLeft ℂ ℂ e.symm)) ∧ (∀ φ ∈ V, IsSmoothAutomorphicModerateGrowth φ ∧ (∀ l, der l φ ∈ V) ∧ ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V) ∧
    ∀ V' ≤ V, f ∈ V' → (∀ φ ∈ V', (∀ g, (fun a => φ (a * g)) ∈ V') ∧ (∀ l, der l φ ∈ V') ∧ ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V') → V' = V
def IsobaricDataBorel : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (r : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)),
  MeasurableSet {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x} ∧ MeasurableSet {x : Dat k | (∀ v ∈ Sg, x v = 0) ∧ ∃ S : RamanujanSelberg.RealIsobaricSum k,
    (∀ i, Sph (S.f i).φ) ∧ S.rank = r ∧ ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m}
def Appr : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (L : ℕ), 0 < L → Z.Unr Sg →
  ∃ α : ℕ → RamanujanSelberg.G k r → ℂ, (∀ i, IsAdelicTestFunction₂ Sg (α i) ∧ Lev L (fun g => α i g⁻¹) ∧ ∃ κ, Z.L2 Sg κ ∧
      ∀ w, Z.L2 Sg w → Z.WhittakerCoefficientAt (Z.R (α i) w) 1 = ∫ g in Z.D, w g * star (κ g) ∂Z.μ) ∧
    ∀ (w : RamanujanSelberg.G k r → ℂ) (j : ℕ) (B : ℝ), Z.L2 Sg w → Lev L w → Z.Sob j B w → ∀ e > (0 : ℝ), ∀ᶠ i in atTop,
      Z.Sob j e (Z.R (α i) w - w) ∧ (Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg (Z.R (α i) w))
def ApproximateIdentityL2 : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ), Z.L2 Sg w →
  (∀ β, IsAdelicTestFunction₂ Sg β → Z.L2 Sg (Z.R β w)) ∧
  ∀ e > (0 : ℝ), ∃ α, IsAdelicTestFunction₂ Sg α ∧ eLpNorm (Z.R α w - w) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal e
def Ker : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ), IsAdelicTestFunction₂ Sg β →
  ∃ κ : RamanujanSelberg.G k r → Lp ℂ 2 (Z.μ.restrict Z.D), Continuous κ ∧
    (∀ (w : RamanujanSelberg.G k r → ℂ), AEStronglyMeasurable w Z.μ → (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) → MemLp w 2 (Z.μ.restrict Z.D) →
      ∀ g, Z.R β w g = ∫ h in Z.D, w h * star (κ g h) ∂Z.μ) ∧
    ∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ A C : ℝ, ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ g, IsArchimedeanElement g → ‖κ (a * g * b)‖ ≤ C * htI g ^ A
def SpaceStableUnderDerivatives : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (l : List (LieAlgebraBasisIndex k r)) (B : ℝ),
  Z.InPoincareClosure Sg w → Z.Sob l.length B w → Z.InPoincareClosure Sg (der l w)
def Step3P : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (h : RamanujanSelberg.G k r → ℂ) ν, Z.Unr Sg → Continuous h →
  HasCompactSupport h → (∀ v ∉ Sg, (∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) ∧
    ∀ g, h g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) → Z.L2 Sg (Z.P h) ∧ (Z.IsSphericalSpectralMeasure Sg (Z.P h) ν → ∀ᵐ x ∂ν, ∃ S, IsDatumOfIsobaricSum Sg r S x)
end ArtinGalois.AdelicMeasuresSpectralDensities
