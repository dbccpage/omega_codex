import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped ContDiff Classical
noncomputable section
namespace AutomorphicRepresentation
open RamanujanSelberg
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
abbrev InfiniteAdeleSpace := mixedEmbedding.mixedSpace F
abbrev FiniteAdeleRingOf := FiniteAdeleRing (𝓞 F) F
abbrev AdelicFunction := G F n → ℂ
variable {F n}
def jArch : GL (Fin n) (InfiniteAdeleSpace F) →* G F n :=
  emb (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toNonUnitalRingHom).prod (0 : _ →ₙ+* FiniteAdeleRingOf F))
def finiteAdelicInclusion : GL (Fin n) (FiniteAdeleRingOf F) →* G F n := emb ((0 : _ →ₙ+* InfiniteAdeleRing F).prod (.id _))
def rt {H : Type} [Group H] (h : H) (φ : H → ℂ) : H → ℂ := fun g => φ (g * h)
def AtInf (P : ∀ (𝕜 : Type) [RCLike 𝕜], (GL (Fin n) 𝕜 →* G F n) → Prop) : Prop := ∀ w : InfinitePlace F,
  (∀ e : w.Completion ≃+* ℝ, P ℝ (infinitePlaceEmbedding w e)) ∧ ∀ e : w.Completion ≃+* ℂ, Continuous e → P ℂ (infinitePlaceEmbedding w e)
def UnitaryMatrices (n : ℕ) (A : Type) [CommRing A] [StarRing A] : Set (GL (Fin n) A) := {k | k.val ∈ unitaryGroup (Fin n) A}
structure SmFin (φ : AdelicFunction F n) : Prop where
  level : IsOpen {k | rt (finiteAdelicInclusion k) φ = φ}
  smooth : ∀ g, ∃ Φ : (Fin n → Fin n → InfiniteAdeleSpace F) → ℂ, ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det} ∧
    ∀ h, φ (g * jArch h) = Φ h.val
  compactFinite : FiniteDimensional ℂ (Submodule.span ℂ {ψ | ∃ k ∈ UnitaryMatrices n (InfiniteAdeleSpace F), ψ = rt (jArch k) φ})
def adelicAbs (x : Ad F) : ℝ := (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) * ∏ᶠ v : Pl F, ‖x.2 v‖
def height (h : GL (Fin n) (InfiniteAdeleSpace F)) : ℝ := 1 + ∑ a, ∑ b, (‖h.val a b‖ + ‖h⁻¹.val a b‖)
structure IsAut (φ : AdelicFunction F n) : Prop extends SmFin φ where
  inv : ∀ (γ : GL (Fin n) F) g, φ (GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = φ g
  centreFinite : ∃ U : Submodule ℂ (AdelicFunction F n), FiniteDimensional ℂ U ∧ φ ∈ U ∧ AtInf fun _ _ j => ∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U
  growth : ∀ g, ∃ (C : ℝ) (N : ℕ), ∀ h, ‖φ (g * jArch h)‖ ≤ C * height h ^ N
def HasVanishingConstantTerms (φ : AdelicFunction F n) : Prop := ∀ i, 0 < i → i < n → ∀ (μ : Measure (Blk n i → Ad F)) [μ.IsAddHaarMeasure]
  (E : Set (Blk n i → Ad F)),
  IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 F) F) E μ →
  ∀ g, ∫ x in E, φ (uni x * g) ∂μ = 0
def Stable (U : Submodule ℂ (AdelicFunction F n)) : Prop := ∀ φ ∈ U, (AtInf fun _ _ j => ∀ X, lie j X φ ∈ U) ∧
  (∀ k ∈ UnitaryMatrices n (InfiniteAdeleSpace F), rt (jArch k) φ ∈ U) ∧ ∀ h, rt (finiteAdelicInclusion h) φ ∈ U
def IrrSub (W V : Submodule ℂ (AdelicFunction F n)) : Prop :=
  Stable W ∧ Stable V ∧ W < V ∧ ∀ U, Stable U → W ≤ U → U ≤ V → U = W ∨ U = V
variable (F n) in
structure Rep where
  V : Submodule ℂ (AdelicFunction F n)
  W : Submodule ℂ (AdelicFunction F n)
  aut : ∀ φ ∈ V, IsAut φ
  irr : IrrSub W V
namespace Rep
variable (π : Rep F n)
def Cuspidal : Prop := 0 < n ∧ π.W = ⊥ ∧ ∀ φ ∈ π.V, HasVanishingConstantTerms φ
def Unitary : Prop := ∀ z : (Ad F)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ φ ∈ π.V, rt (blockScalarDiagonal n z) φ - c • φ ∈ π.W
def HasCentralExponent₃ (x : ℝ) : Prop := ∀ z : (Ad F)ˣ, ∃ c : ℂ, ‖c‖ = adelicAbs z.val ^ (n * x) ∧ ∀ φ ∈ π.V, rt (blockScalarDiagonal n z) φ - c • φ ∈ π.W
def Loc (v : Pl F) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ (GL (Fin n) (v.adicCompletion F)) Y) : Prop :=
  ∃ T : Y →ₗ[ℂ] AdelicFunction F n, (∃ y, T y ∉ π.W) ∧ ∀ y, T y ∈ π.V ∧ ∀ g, T (σ g y) - rt (finitePlaceEmbedding v g) (T y) ∈ π.W
def Receives {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* G F n) (M : Set (GL (Fin n) 𝕜 → ℂ)) : Prop :=
  ∃ T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] AdelicFunction F n, (∃ f ∈ M, T f ∉ π.W) ∧ ∀ f ∈ M, T f ∈ π.V ∧
    (∀ k ∈ UnitaryMatrices n 𝕜, T (rt k f) - rt (j k) (T f) ∈ π.W) ∧ ∀ X, T (lie (.id _) X f) - lie j X (T f) ∈ π.W
def HasSatakeParameters (v : Pl F) (a : Multiset ℂ) : Prop := a.card = n ∧ ∃ φ ∈ π.V, φ ∉ π.W ∧ (∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ) ∧
  ∀ ϖ, Unif v ϖ → ∀ i ≤ n, hecke v (blockScalarDiagonal i ϖ) φ - ((√(q v) : ℂ) ^ (i * (n - i)) * a.esymm i) • φ ∈ π.W
def IsTemperedAlong {k : Type} [Field k] [TopologicalSpace k] (j : GL (Fin n) k →* G F n) : Prop := ∃ φ ∈ π.V, φ ≠ 0 ∧ HasAlmostSquareIntegrableCoefficient j φ
def Tempered : Prop := (∀ v, π.IsTemperedAlong (finitePlaceEmbedding v)) ∧ (∀ w hw, π.IsTemperedAlong (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw))) ∧
  ∀ w hw, π.IsTemperedAlong (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw))
def RepTemperedAlmostEverywhere : Prop := ∀ᶠ v in cofinite, ∃ a, π.HasSatakeParameters v a ∧ ∀ z ∈ a, ‖z‖ = 1
def IsoTo (V₀ V₁ : Submodule ℂ (AdelicFunction F n)) : Prop := ∃ T : AdelicFunction F n →ₗ[ℂ] AdelicFunction F n, V₁.map T ⊔ π.W = π.V ∧
  ∀ f ∈ V₁, (T f ∈ π.W ↔ f ∈ V₀) ∧ (AtInf fun _ _ j => ∀ X, T (lie j X f) - lie j X (T f) ∈ π.W) ∧
    (∀ k ∈ UnitaryMatrices n (InfiniteAdeleSpace F), T (rt (jArch k) f) - rt (jArch k) (T f) ∈ π.W) ∧ ∀ h, T (rt (finiteAdelicInclusion h) f) - rt (finiteAdelicInclusion h) (T f) ∈ π.W
end Rep

variable {r : ℕ} {m : Fin r → ℕ}
def HasLeviBlocks {A : Type} [CommRing A] (p : GL (Fin (∑ i, m i)) A) (y : ∀ i, GL (Fin (m i)) A) : Prop :=
  p.val.BlockTriangular (fun a => (finSigmaFinEquiv.symm a).1) ∧
  ∀ i a b, p.val (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩) = (y i).val a b
def rho (m : Fin r → ℕ) (i : Fin r) : ℝ := ((∑ j with i < j, m j : ℕ) - (∑ j with j < i, m j : ℕ) : ℝ) / 2
def AdelicMaximalCompact : Set (G F n) := {g | ∃ k ∈ UnitaryMatrices n (InfiniteAdeleSpace F), ∃ h, g = jArch k * finiteAdelicInclusion h ∧
  ∀ a b v, h.val a b v ∈ v.adicCompletionIntegers F ∧ h⁻¹.val a b v ∈ v.adicCompletionIntegers F}
def prods {H : Fin r → Type} (V : ∀ i, Set (H i → ℂ)) : Submodule ℂ ((∀ i, H i) → ℂ) :=
  Submodule.span ℂ {Φ | ∃ φ : ∀ i, H i → ℂ, (∀ i, φ i ∈ V i) ∧ Φ = fun y => ∏ i, φ i (y i)}
def InInd (σ : ∀ i, Rep F (m i)) (f : AdelicFunction F (∑ i, m i)) : Prop := SmFin f ∧ ∀ k ∈ AdelicMaximalCompact,
  ∃ Φ ∈ prods fun i => ((σ i).V : Set (AdelicFunction F (m i))), ∀ p y, HasLeviBlocks p y →
    f (p * k) = (∏ i, adelicAbs (y i).val.det ^ rho m i : ℝ) * Φ y
def Rep.Constituent (P : Rep F (∑ i, m i)) (σ : ∀ i, Rep F (m i)) : Prop :=
  ∃ V₀ V₁, IrrSub V₀ V₁ ∧ (∀ f ∈ V₁, InInd σ f) ∧ P.IsoTo V₀ V₁
def Langlands : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)),
  (∀ i, (σ i).Cuspidal) →
  (∀ V₀ V₁, IrrSub V₀ V₁ → (∀ f ∈ V₁, InInd σ f) → ∃ P : Rep F (∑ i, m i), P.IsoTo V₀ V₁) ∧
  ∃ P : Rep F (∑ i, m i), P.Constituent σ ∧ ∀ v (a : Fin r → Multiset ℂ), (∀ i, (σ i).HasSatakeParameters v (a i)) → P.HasSatakeParameters v (∑ i, a i)
end AutomorphicRepresentation
