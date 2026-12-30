import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.AbstractStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.BorelEisenstein.BruhatDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SphericalEigenvector
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
def IsBorelLocallyBounded (φ : H → ℂ) : Prop := Measurable φ ∧ ∀ C, IsCompact C → ∃ b, ∀ g ∈ C, ‖φ g‖ ≤ b
variable (H) in
structure Oper where
  Z : Type
  [ms : MeasurableSpace Z]
  ν : Measure Z
  sf : SFinite ν
  a : Z → ℂ
  ma : Measurable a
  int : Integrable a ν
  j : Z → H
  mj : Measurable j
  C : Set H
  cpt : IsCompact C
  supp : ∀ z, a z ≠ 0 → j z ∈ C
def Oper.act (o : Oper H) (φ : H → ℂ) (g : H) : ℂ := letI := o.ms; ∫ z, o.a z * φ (g * o.j z) ∂o.ν
def Oper.IsSmoothingOrderZero (o : Oper H) : Prop := ∃ C, IsCompact C ∧ ∀ ε > (0 : ℝ), ∃ V ∈ 𝓝 (1 : H), ∀ φ, IsBorelLocallyBounded φ → ∀ y, ∀ y' ∈ V, ∀ b,
  (∀ x ∈ C, ‖φ (y * x)‖ ≤ b) → ‖o.act φ (y * y') - o.act φ y‖ ≤ ε * b
abbrev Vec (d : ℕ) := Fin d → ℂ
def Pres {d : ℕ} (sec : ℂ → Vec d →ₗ[ℂ] (H → ℂ)) (o : Oper H) (A : ℂ → Vec d →L[ℂ] Vec d) : Prop :=
  Differentiable ℂ A ∧ ∀ t w, o.act (sec t w) = sec t (A t w)
def InE (wt : H → ℝ) (φ : H → ℂ) (b : ℝ) : Prop := Measurable φ ∧ ∀ g, ‖φ g‖ ≤ b * wt g
def MemWeightedSpace (wt : H → ℝ) (φ : H → ℂ) : Prop := ∃ b, InE wt φ b
structure IsWeightedOperator (wt : H → ℝ) (P : Set H) (L : (H → ℂ) → H → ℂ) (ε : ℝ) : Prop where
  pos : 0 ≤ ε
  meas : ∀ φ, MemWeightedSpace wt φ → Measurable (L φ)
  bd : ∀ φ b, InE wt φ b → ∀ y ∈ P, ‖L φ y‖ ≤ ε * b * wt y
  add : ∀ φ ψ, MemWeightedSpace wt φ → MemWeightedSpace wt ψ → ∀ y ∈ P, L (φ + ψ) y = L φ y + L ψ y
  smul : ∀ (c : ℂ) φ, MemWeightedSpace wt φ → ∀ y ∈ P, L (c • φ) y = c * L φ y
def HasLocalParametrix {d : ℕ} (S : ℂ → (Vec d →ₗ[ℂ] (H → ℂ)) → Prop) (wt : H → ℝ) (t₀ : ℂ) (P : Set H) (δ : ℝ) : Prop :=
  ∃ (k : ℕ) (L : Fin k → (H → ℂ) → H → ℂ) (ε : Fin k → ℝ) (a : Fin k → ℂ → Vec d →L[ℂ] Vec d) (l : ℕ) (e : Fin l → H → ℂ),
    (∀ i, IsWeightedOperator wt P (L i) (ε i)) ∧ (∀ i, AnalyticAt ℂ (a i) t₀) ∧ ∑ i, ε i * ‖a i t₀‖ ≤ δ ∧
    (∀ x, Measurable (e x) ∧ ∃ b, ∀ y ∈ P, ‖e x y‖ ≤ b * wt y) ∧
    ∀ᶠ t in 𝓝 t₀, ∀ ψ, S t ψ → (∀ w, MemWeightedSpace wt (ψ w)) → ∀ w, ∃ c : Fin l → ℂ, ∀ y ∈ P,
      ψ w y - ∑ i, L i (ψ (a i t w)) y = ∑ x, c x * e x y
end gen
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def LogAbsDet (g : G K n) : ℝ := Real.log (abI (adelicDet g))
def Hgt (g : G K n) : ℝ := UnitaryWhittaker.B1.Hh (jG g)
def aSc (τ : ℝ) : G K n := scA (aI τ)
def splitTorusElement (τ : Fin n → ℝ) : G K n := tG (aT τ)
def aSh (j : ℕ) (σ : ℝ) : G K n := splitTorusElement fun a => if a.val < j then 0 else σ
def adelicUnipotent {j : ℕ} (x : RamanujanSelberg.Blk n j → AdeleRingProduct K) : G K n := tG (RamanujanSelberg.uni x)
def diagOnesScalar {A : Type} [CommRing A] (j : ℕ) (t : Aˣ) : GL (Fin n) A := RamanujanSelberg.blockScalarDiagonal n t * (RamanujanSelberg.blockScalarDiagonal j t)⁻¹
def diagonalUniformizerElement (j : ℕ) (v : Pl K) : G K n := finitePlaceEmbeddingGL v (diagOnesScalar j (SymplecticTransfer.unif v))
def omg (g : G K n) : ℝ := ⨅ p : GL (Fin n) K × ℝ, Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g)
def heightWeight₂ (c : ℝ) (r : ℕ) (g : G K n) : ℝ := Real.exp (c * LogAbsDet g) * omg g ^ r
def IsLeftRationalInvariant (φ : Fa K n) : Prop := ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g
def HasSplitCentralExponent (c : ℂ) (φ : Fa K n) : Prop := ∀ (τ : ℝ) g, φ (aSc τ * g) = exp (c * (dK K * n * τ)) * φ g
def IsSiegelDatum (Ω Ck : Set (G K n)) : Prop := IsCompact Ω ∧ IsCompact Ck ∧ ∀ u ∈ Ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL (jG u)
def Sie (Ω Ck : Set (G K n)) (c : ℝ) (y : G K n) (τ : Fin n → ℝ) : Prop :=
  ∃ u ∈ Ω, ∃ k ∈ Ck, (∀ a b, a ≤ b → -c ≤ τ a - τ b) ∧ y = u * splitTorusElement τ * k
def Gap (j : ℕ) (τ : Fin n → ℝ) (T : ℝ) : Prop := ∀ a b : Fin n, a.val < j → j ≤ b.val → T ≤ τ a - τ b
def Deep (Ω Ck : Set (G K n)) (c : ℝ) (j : ℕ) (T : ℝ) : Set (G K n) := {y | ∃ τ, Sie Ω Ck c y τ ∧ Gap j τ T}
def normOneProjection (y : G K n) : G K n := aSc (-(LogAbsDet y / (dK K * n))) * y
variable (K n) in
structure ConstantTermMeasure (j : ℕ) where
  Z : Type
  [ms : MeasurableSpace Z]
  ν : Measure Z
  prob : IsProbabilityMeasure ν
  x : Z → RamanujanSelberg.Blk n j → AdeleRingProduct K
  mx : Measurable fun z => adelicUnipotent (x z)
  Q : Set (G K n)
  cpt : IsCompact Q
  mem : ∀ z, adelicUnipotent (x z) ∈ Q
  invN : ∀ φ, IsBorelLocallyBounded φ → IsLeftRationalInvariant φ → ∀ (b : RamanujanSelberg.Blk n j → AdeleRingProduct K) y,
    ∫ z, φ (adelicUnipotent (x z) * (adelicUnipotent b * y)) ∂ν = ∫ z, φ (adelicUnipotent (x z) * y) ∂ν
  invZ : ∀ φ, IsBorelLocallyBounded φ → IsLeftRationalInvariant φ → ∀ (q : Kˣ) y,
    ∫ z, φ (adelicUnipotent (x z) * (rationalToAdelicGL₄ K _ (diagOnesScalar j q) * y)) ∂ν = ∫ z, φ (adelicUnipotent (x z) * y) ∂ν
def ConstantTermMeasure.ct {j : ℕ} (M : ConstantTermMeasure K n j) (φ : Fa K n) (y : G K n) : ℂ := letI := M.ms; ∫ z, φ (adelicUnipotent (M.x z) * y) ∂M.ν
structure Sol {d : ℕ} (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (c t : ℂ) (ψ : Vec d →ₗ[ℂ] Fa K n) : Prop where
  borelLocallyBounded : ∀ w, IsBorelLocallyBounded (ψ w)
  inv : ∀ w, IsLeftRationalInvariant (ψ w)
  cen : ∀ w, HasSplitCentralExponent c (ψ w)
  rel : ∀ o A, Pres sec o A → ∀ w, o.act (ψ w) = ψ (A t w)
def HeckePreservesFamily {d : ℕ} (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (v : Pl K) : Prop :=
  (∀ t w, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) (sec t w) = sec t w) ∧ ∀ f, SymplecticTransfer.IsHecke v f → ∃ o A, Pres sec o A ∧
    ∀ φ g, o.act φ g = ∫ y, f y * φ (g * finitePlaceEmbeddingGL v y) ∂SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v)))
def HasSmoothingBijectiveOperator {d : ℕ} (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) : Prop := ∀ t₀, ∃ o A, Pres sec o A ∧ Function.Bijective (A t₀) ∧ o.IsSmoothingOrderZero
def Lim {d : ℕ} (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) : Prop := ∃ ψ : Vec d →ₗ[ℂ] Fa K n, Function.Injective ψ ∧
  (∀ w, IsBorelLocallyBounded (ψ w) ∧ IsLeftRationalInvariant (ψ w) ∧ ∃ (C : ℝ) (r : ℕ), ∀ g, ‖ψ w g‖ ≤ C * Hgt g ^ r) ∧
  ∀ o A, Pres sec o A → ∃ A' : Vec d →ₗ[ℂ] Vec d, (∀ w, o.act (ψ w) = ψ (A' w)) ∧
    LinearMap.det A' = LinearMap.det (A 0 : Vec d →ₗ[ℂ] Vec d) ∧
    ∀ a : ℂ → ℂ, (∀ t w, A t w = a t • w) → ∀ w, A' w = a 0 • w
variable {r : ℕ} {m : Fin r → ℕ}
def blockDiagonalGL₄ {A : Type} [CommRing A] : (∀ i, GL (Fin (m i)) A) →* GL (Fin (∑ i, m i)) A :=
  (Units.map (((Matrix.reindexAlgEquiv A A finSigmaFinEquiv).toRingEquiv.toRingHom.comp
    (Matrix.blockDiagonal'RingHom (fun i => Fin (m i)) A)).toMonoidHom)).comp MulEquiv.piUnits.symm.toMonoidHom
def adelicBlockDiagonal (y : ∀ i, G K (m i)) : G K (∑ i, m i) :=
  ((fun w => blockDiagonalGL₄ fun i => (y i).1.1 w, fun w => blockDiagonalGL₄ fun i => (y i).1.2 w), blockDiagonalGL₄ fun i => (y i).2)
def blockSplitTorusElement (m : Fin r → ℕ) (τ : Fin r → ℝ) : G K (∑ i, m i) := splitTorusElement fun a => τ (finSigmaFinEquiv.symm a).1
variable (K) in
def RationalParabolic₂ (m : Fin r → ℕ) : Subgroup (GL (Fin (∑ i, m i)) K) := Subgroup.closure {γ | ∃ y, HasLeviBlocks γ y}
variable (K) in
abbrev Cos (m : Fin r → ℕ) := Quotient (QuotientGroup.rightRel (RationalParabolic₂ K m))
def IsIwasawaLogHeight (m : Fin r → ℕ) (Hf : G K (∑ i, m i) → Fin r → ℝ) : Prop :=
  Continuous Hf ∧ ∀ p y, ∀ k ∈ StandardMaximalCompactAdelic K _, HasAdelicLeviComponent p y → Hf (p * k) = fun i => LogAbsDet (y i)
def tail (h : Fin r → ℝ) (i : Fin r) : ℝ := ∑ j with i < j, h j
structure SecD (m : Fin r → ℕ) {d : ℕ} (sec : ℂ → Vec d →ₗ[ℂ] Fa K (∑ i, m i)) (c : ℂ) (x : Fin r → ℝ) : Prop where
  cont : ∀ t w, Continuous (sec t w)
  inj : ∀ t, Function.Injective (sec t)
  ratP : ∀ t w, ∀ γ ∈ RationalParabolic₂ K m, ∀ g, sec t w (rationalToAdelicGL₄ K _ γ * g) = sec t w g
  cen : ∀ t w, HasSplitCentralExponent c (sec t w)
  bd : ∀ w, ∃ C, ∀ t p y, ∀ k ∈ StandardMaximalCompactAdelic K _, HasAdelicLeviComponent p y →
    ‖sec t w (p * k)‖ ≤ C * Real.exp (∑ i, (x i + t.re * rho m i) * LogAbsDet (y i))
  cenP : ∀ t τ, ∃ χ : ℂ, ‖χ‖ = Real.exp (∑ i, (x i + t.re * rho m i) * (dK K * m i * τ i)) ∧
    ∀ w g, sec t w (blockSplitTorusElement m τ * g) = χ * sec t w g
def eis (m : Fin r → ℕ) (f : Fa K (∑ i, m i)) (g : G K (∑ i, m i)) : ℂ := ∑' x : Cos K m, f (rationalToAdelicGL₄ K _ x.out * g)
end defs
end IsobaricSumTheory
end
