import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.UnitaryBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGalois.AdelicMeasuresSpectralDensities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open LocalCorrespondence (lf WD)
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
variable (k r) in
def AdelicUpperUnipotent : Subgroup (RamanujanSelberg.G k r) := Subgroup.closure {u | u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1}
variable (k r) in
def RationalGeneralLinear : Subgroup (RamanujanSelberg.G k r) := (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))).range
instance instMeasurableSpaceG_artinConjecture : MeasurableSpace (RamanujanSelberg.G k r) := borel _
instance : MeasurableSpace (AdelicUpperUnipotent k r) := borel _
variable (k r) in
structure Fix where
  ψ : AddChar (RamanujanSelberg.Ad k) Circle
  cont : Continuous ψ
  ne : ψ ≠ 1
  triv : ∀ a : k, ψ (algebraMap k _ a) = 1
  μU : Measure (AdelicUpperUnipotent k r)
  hU : μU.IsHaarMeasure
  DU : Set (AdelicUpperUnipotent k r)
  fdU : IsFundamentalDomain ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) DU μU
  one : μU DU = 1
  μ : Measure (RamanujanSelberg.G k r)
  h : μ.IsHaarMeasure
  D : Set (RamanujanSelberg.G k r)
  fd : IsFundamentalDomain (RationalGeneralLinear k r) D μ
variable (Z : Fix k r)
def Fix.χ (u : RamanujanSelberg.G k r) : ℂ := Z.ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0)
def Fix.WhittakerCoefficientAt (w : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : ℂ := ∫ u in Z.DU, w (u.1 * g) * (Z.χ u.1)⁻¹ ∂Z.μU
def Fix.P (h : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : ℂ := ∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, h (u.1⁻¹ * a.1 * g)) * Z.χ u.1 ∂Z.μU
def Fix.Unr (Sg : Finset (RamanujanSelberg.Pl k)) : Prop := ∀ v ∉ Sg, ∀ m : ℤ,
  (∀ y : v.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q v ^ m →
    Z.ψ (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v y) = 1) ↔ m ≤ 0
def Fix.InPoincareClosure (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) : Prop := Continuous w ∧ (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) ∧
  (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) ∧ MemLp w 2 (Z.μ.restrict Z.D) ∧
  ∀ e > (0 : ℝ), ∃ h : RamanujanSelberg.G k r → ℂ, Continuous h ∧ HasCompactSupport h ∧
    (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) ∧
    eLpNorm (w - Z.P h) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal e
def IsDatumOfIsobaricSum (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (S : RamanujanSelberg.RealIsobaricSum k) (x : Dat k) : Prop := IsSum S ∧ S.rank = r ∧
  (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m
def evX (x : Dat k) (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) : ℂ :=
  if h : ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ m, x v m = ∑ i, t i ^ m then sphericalHeckeEigenvalue₂ v h.choose g else 0
def Fix.IsWhittakerSpectralMeasure (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (ν : Measure (Dat k)) (d : Dat k → ℂ) : Prop :=
  IsFiniteMeasure ν ∧ Measurable d ∧ (∀ x, ‖d x‖ ≤ 1) ∧ (∀ᵐ x ∂ν, ∃ S, IsDatumOfIsobaricSum Sg r S x) ∧
  ∀ l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)), (∀ p ∈ l, p.1 ∉ Sg) →
    Integrable (fun x => (l.map fun p => evX x p.1 p.2⁻¹).prod) ν ∧
    ∫ x, (l.map fun p => evX x p.1 p.2⁻¹).prod * d x ∂ν = Z.WhittakerCoefficientAt (l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) w) 1
section arch
variable [IsTotallyComplex k]
def complexPlaceInclusion₂ (w : InfinitePlace k) : GL (Fin r) ℂ →* RamanujanSelberg.G k r :=
  RamanujanSelberg.infinitePlaceEmbedding w (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w))
abbrev LieAlgebraBasisIndex (k : Type) [Field k] (r : ℕ) : Type := InfinitePlace k × Fin r × Fin r × Bool
def LieAlgebraBasisIndex.X (a : LieAlgebraBasisIndex k r) : Matrix (Fin r) (Fin r) ℂ := single a.2.1 a.2.2.1 (if a.2.2.2 then I else 1)
def der (l : List (LieAlgebraBasisIndex k r)) (w : RamanujanSelberg.G k r → ℂ) : RamanujanSelberg.G k r → ℂ := l.foldr (fun a f => RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) w
def Fix.Sob (j : ℕ) (B : ℝ) (w : RamanujanSelberg.G k r → ℂ) : Prop := ∀ l : List (LieAlgebraBasisIndex k r), l.length ≤ j → Continuous (der l w) ∧
  eLpNorm (der l w) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal B ∧ (l.length < j → ∀ (a : LieAlgebraBasisIndex k r) g,
    DifferentiableAt ℝ (fun t : ℝ => der l w (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0)
end arch
def Lev (L : ℕ) (w : RamanujanSelberg.G k r → ℂ) : Prop := ∀ u : RamanujanSelberg.G k r, (∀ i j, (u.val i j).1 = if i = j then 1 else 0) →
  (∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k)) →
  ∀ g, w (g * u) = w g
def ForallCMFieldData (P : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (r : ℕ), Fix k r → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 0 < r → P k r Z
def Sieve : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (h : RamanujanSelberg.G k r → ℂ), Z.Unr Sg → Continuous h →
  HasCompactSupport h → (∀ v ∉ Sg, (∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) ∧
    ∀ g, h g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) → ∃ C : ℝ, ∀ (Y : ℝ) (n : ℕ) (a : Fin n → ℂ) (l : Fin n → RamanujanSelberg.Pl k → Fin r → ℤ)
    (T : Finset (RamanujanSelberg.Pl k)) (s : Fin n → ∀ v : RamanujanSelberg.Pl k, Finset (GL (Fin r) (v.adicCompletion k)))
    (c : Fin n → ∀ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k) → ℂ), Disjoint T Sg → Function.Injective l →
    (∀ i, (∀ v ∉ T, l i v = 0) ∧ (∀ v, Antitone (l i v) ∧ ∀ b : Fin r, b.val + 1 = r → l i v b = 0) ∧
      ∏ v ∈ T, RamanujanSelberg.q v ^ (∑ b, l i v b) ≤ Y ∧
      ∀ v ∈ T, ∀ t : Fin r → ℂ, (∀ b, t b ≠ 0) → weylNumeratorGL (l i v) t = (∑ g ∈ s i v, c i v g * sphericalHeckeEigenvalue₂ v t g⁻¹) * weylNumeratorGL 0 t) →
    eLpNorm (∑ i, a i • T.toList.foldr (fun v f => ∑ g ∈ s i v, c i v g • RamanujanSelberg.hecke v g f) (Z.P h)) 2 (Z.μ.restrict Z.D) ≤
      ENNReal.ofReal (C * √(Y * ∑ i, ‖a i‖ ^ 2))
def SpectralMeasureExistsBounded : Prop := ForallCMFieldData fun k _ _ _ r Z => ∃ (j : ℕ) (C : ℝ), ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
  Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob j B w →
  (∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d ∧ ν Set.univ ≤ ENNReal.ofReal (C * L ^ C * B)) ∧
  ∀ ν d ν' d', Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg w ν' d' → ∀ F : Dat k → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) →
    ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν'
def SMb : Prop := AllL fun _ _ rec => ForallCMFieldData fun k _ _ _ r Z => ∃ j : ℕ, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ)
  (v : RamanujanSelberg.Pl k) (U : Subgroup ((lf v).G r)) (n : ℕ) (m : Fin n → Dat k → ℂ) (s : Fin n → Finset ((lf v).G r))
  (c : Fin n → (lf v).G r → ℂ) (ν : Fin n → Measure (Dat k)) (d : Fin n → Dat k → ℂ),
  Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → Z.Sob j B w → v ∈ Sg → (∀ x ∈ U, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) →
  IsOpen (U : Set ((lf v).G r)) → (∀ i, Measurable (m i) ∧ ∃ M, ∀ x, ‖m i x‖ ≤ M) →
  (∀ S x (σ σ' : LocalCorrespondence.Irr (lf v) r), IsDatumOfIsobaricSum Sg r S x → IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' → ∀ y : σ'.V,
    (∀ u ∈ U, σ'.π u y = y) → ∑ i, m i x • ∑ g ∈ s i, c i g • σ'.π g y = 0) →
  (∀ i, Z.IsWhittakerSpectralMeasure Sg (fun g => ∑ x ∈ s i, c i x * w (g * RamanujanSelberg.finitePlaceEmbedding v x)) (ν i) (d i)) →
  ∀ F : Dat k → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) → ∑ i, ∫ x, F x * m i x * d i x ∂ν i = 0
def SMc : Prop := ForallCMFieldData fun k _ _ _ r Z => ∃ j : ℕ, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ)
  (p : InfinitePlace k) (cj : Bool) (u : ℂ) (e : Dat k → ℂ) ν d ν' d', Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → Z.Sob j B w →
  let J : GL (Fin r) ℂ →* RamanujanSelberg.G k r := if cj then (complexPlaceInclusion₂ p).comp (GeneralLinearGroup.map (starRingEnd ℂ)) else complexPlaceInclusion₂ p
  let τ := if cj then ComplexEmbedding.conjugate p.embedding else p.embedding
  Z.InPoincareClosure Sg (RamanujanSelberg.capelli J u w) ∧ (Measurable e → (∀ S x, IsDatumOfIsobaricSum Sg r S x → e x = ∏ i, ((formInfinitesimalCharacter (S.f i) τ).map (u - ·)).prod) →
    Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg (RamanujanSelberg.capelli J u w) ν' d' → ∀ F : Dat k → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) →
      (∃ M, ∀ x, ‖F x * e x‖ ≤ M) → ∫ x, F x * d' x ∂ν' = ∫ x, F x * e x * d x ∂ν)
end ArtinGalois.AdelicMeasuresSpectralDensities
