import Mathlib

section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped ContDiff Classical
noncomputable section
namespace RamanujanSelberg
section matrices
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
def emb (ι : A →ₙ+* B) : GL (Fin n) A →* GL (Fin n) B := Units.map
  { toFun := fun g : Matrix (Fin n) (Fin n) A => (1 + (g - 1).map ι : Matrix (Fin n) (Fin n) B)
    map_one' := by simp
    map_mul' := fun g h => by
      have : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
      rw [this, Matrix.map_add _ (map_add ι), Matrix.map_add _ (map_add ι), Matrix.map_mul]; noncomm_ring }
abbrev Blk (n i : ℕ) : Type := {p : Fin n × Fin n // p.1.val < i ∧ i ≤ p.2.val}
def blk {i : ℕ} (x : Blk n i → A) : Matrix (Fin n) (Fin n) A :=
  of fun a b => if h : a.val < i ∧ i ≤ b.val then x ⟨(a, b), h⟩ else 0
theorem blk_mul {i : ℕ} (x y : Blk n i → A) : blk x * blk y = 0 := by
  ext a b; rw [mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : c.val < i <;> simp [blk, h]
def uni {i : ℕ} (x : Blk n i → A) : GL (Fin n) A :=
  ⟨1 + blk x, 1 - blk x, by simp [add_mul, mul_sub, blk_mul], by simp [mul_add, sub_mul, blk_mul]⟩
def blockScalarDiagonal (i : ℕ) (t : Aˣ) : GL (Fin n) A :=
  ⟨diagonal fun a => if a.val < i then t else 1, diagonal fun a => if a.val < i then ↑t⁻¹ else 1,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext a; split_ifs <;> simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext a; split_ifs <;> simp⟩
end matrices

variable (F : Type) [Field F] [NumberField F]
abbrev Ad := AdeleRing (𝓞 F) F
abbrev Pl := HeightOneSpectrum (𝓞 F)
abbrev G (n : ℕ) := GL (Fin n) (Ad F)
instance instMeasurableSpaceForallBlkAd (n i : ℕ) : MeasurableSpace (Blk n i → Ad F) := borel _
variable {F} {n : ℕ}

structure IsCuspForm (φ : G F n → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ (γ : GL (Fin n) F) g, φ (GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = φ g
  cen : ∀ z : (Ad F)ˣ, ∃ c : ℂ, ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : ∀ i, 0 < i → i < n → ∀ (μ : Measure (Blk n i → Ad F)) [μ.IsAddHaarMeasure] (D : Set (Blk n i → Ad F)),
    IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 F) F) D μ →
    ∀ g, ∫ x in D, φ (uni x * g) ∂μ = 0
  ne : φ ≠ 0

section finite
variable (v : Pl F)
def q : ℝ := Ideal.absNorm v.asIdeal
def Unif (ϖ : (v.adicCompletion F)ˣ) : Prop := Valued.v ϖ.val = WithZero.exp (-1 : ℤ)
def finitePlaceEmbedding : GL (Fin n) (v.adicCompletion F) →* G F n := emb
  { toFun := fun x => (0, RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v x)
    map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
    map_add' := fun x y => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
    map_mul' := fun x y => Prod.ext (mul_zero _).symm (by
      refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]) }
def KO (n : ℕ) : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
  (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range
def hecke (t : GL (Fin n) (v.adicCompletion F)) (φ : G F n → ℂ) (g : G F n) : ℂ :=
  ∑ᶠ h ∈ MulAction.orbit (KO v n) (t : _ ⧸ KO v n), φ (g * finitePlaceEmbedding v h.out)
def Sat (φ : G F n → ℂ) (a : Multiset ℂ) : Prop := a.card = n ∧ (∀ k ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) ∧
  ∀ ϖ, Unif v ϖ → ∀ i ≤ n, ∀ g, hecke v (blockScalarDiagonal i ϖ) φ g = √(q v) ^ (i * (n - i)) * a.esymm i * φ g
def IsUOperatorEigenfunction (i : ℕ) (φ : G F n → ℂ) (c : ℂ) : Prop := IsOpen {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} ∧
  (∀ (x : Blk n i → v.adicCompletionIntegers F) g, φ (g * finitePlaceEmbedding v (uni fun p => (x p).val)) = φ g) ∧
  ∃ ϖ, Unif v ϖ ∧ ∀ g, ∑ᶠ b : Blk n i → 𝓞 F ⧸ v.asIdeal,
    φ (g * finitePlaceEmbedding v (uni (fun p => algebraMap (𝓞 F) _ (b p).out) * blockScalarDiagonal i ϖ)) = c * φ g
def HasUnitarySupercuspidalSupport (φ : G F n → ℂ) : Prop := IsOpen {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} ∧ ∃ ϖ, Unif v ϖ ∧
  ∀ i, 0 < i → i < n → ∀ h, ∃ (p : Polynomial ℂ) (s : Finset (Blk n i → v.adicCompletion F)), p ≠ 0 ∧ s.Nonempty ∧
    (∀ c ∈ p.roots, ‖c‖ * √(q v) ^ (i * (n - i)) = 1) ∧
    ∀ g, ∑ x ∈ s, p.sum (fun m a => a * φ (g * finitePlaceEmbedding v (uni x * blockScalarDiagonal i ϖ ^ m * h))) = 0
end finite

section infinite
variable {𝕜 : Type} [RCLike 𝕜]
def infinitePlaceEmbedding (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) : GL (Fin n) 𝕜 →* G F n := emb
  { toFun := fun x => (Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm x), 0)
    map_zero' := Prod.ext (by simp; rfl) rfl
    map_add' := fun x y => Prod.ext (by rw [map_add]; exact Pi.single_add ..) (add_zero _).symm
    map_mul' := fun x y => Prod.ext (by rw [map_mul]; exact Pi.single_mul ..) (mul_zero _).symm }
variable {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H)
def SmoothAt (φ : H → ℂ) : Prop := ∀ g, ∃ Φ : (Fin n → Fin n → 𝕜) → ℂ,
  ContDiffOn ℝ ∞ Φ {x | (Matrix.of x).det ≠ 0} ∧ ∀ h, φ (g * j h) = Φ h.val
def lie (X : Matrix (Fin n) (Fin n) 𝕜) (φ : H → ℂ) (g : H) : ℂ :=
  deriv (fun t : ℝ => φ (g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) 0
def elementaryLieDerivative (a b : Fin n) (φ : H → ℂ) (g : H) : ℂ :=
  (lie j (single a b 1) φ g - I * lie j (single a b RCLike.I) φ g) / Module.finrank ℝ 𝕜
def capelli (u : ℂ) (φ : H → ℂ) (g : H) : ℂ := ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) *
  (List.finRange n).foldr
    (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ g
def InfAt (φ : H → ℂ) (l : Multiset ℂ) : Prop := l.card = n ∧ SmoothAt j φ ∧
  ∀ u g, capelli j u φ g = (l.map (u + ·)).prod * φ g
end infinite
def HasInfinitesimalCharacter (τ : F →+* ℂ) (φ : G F n → ℂ) (l : Multiset ℂ) : Prop :=
  (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, InfAt (infinitePlaceEmbedding _ e) φ l) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : F, e (algebraMap F _ x) = τ x) →
    InfAt (infinitePlaceEmbedding _ e) φ l

variable (F n) in
def RationalTimesCentre : Subgroup (G F n) :=
  (GeneralLinearGroup.map (algebraMap F (Ad F))).range ⊔ (GeneralLinearGroup.scalar (Fin n)).range
instance : MeasurableSpace (G F n ⧸ RationalTimesCentre F n) := borel _
instance instMeasurableSpaceSubtypeGeneralLinearGroupFinMemSubgroupKerUnitsDetOfTopologicalSpace {k : Type} [Field k] [TopologicalSpace k] :
  MeasurableSpace (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker := borel _
def HasAlmostSquareIntegrableCoefficient {k : Type} [Field k] [TopologicalSpace k] (j : GL (Fin n) k →* G F n) (φ : G F n → ℂ) : Prop :=
  ∃ μ : Measure (G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G F n) _ μ ∧
    ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker, ν.IsHaarMeasure → ∀ p : ℝ, 2 < p →
      MemLp (fun h => ∫ y, φ (y.out⁻¹ * j h.1) * star (φ y.out⁻¹) ∂μ) (ENNReal.ofReal p) ν
def IsTemperedAtPlace {k : Type} [Field k] [TopologicalSpace k] (j : GL (Fin n) k →* G F n) (φ : G F n → ℂ) : Prop :=
  ∃ ψ, IsCuspForm ψ ∧ (∀ᶠ v in cofinite, ∀ a, Sat v φ a → Sat v ψ a) ∧ HasAlmostSquareIntegrableCoefficient j ψ

variable (F) in
structure Form where
  n : ℕ
  pos : 0 < n
  φ : G F n → ℂ
  cusp : IsCuspForm φ
variable (F) in
structure RealIsobaricSum where
  r : ℕ
  f : Fin r → Form F
  x : Fin r → ℝ
def RealIsobaricSum.rank (S : RealIsobaricSum F) : ℕ := ∑ i, (S.f i).n
def RealIsobaricSum.Unitary (S : RealIsobaricSum F) : Prop := ∀ i, S.x i = 0
def RealIsobaricSum.HasIsobaricSatakeParameters (S : RealIsobaricSum F) (v : Pl F) (a : Multiset ℂ) : Prop := ∃ b : Fin S.r → Multiset ℂ,
  (∀ i, RamanujanSelberg.Sat v (S.f i).φ (b i)) ∧ a = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-S.x i) : ℝ)
def RealIsobaricSum.HasIsobaricInfinitesimalCharacter (S : RealIsobaricSum F) (τ : F →+* ℂ) (l : Multiset ℂ) : Prop := ∃ b : Fin S.r → Multiset ℂ,
  (∀ i, RamanujanSelberg.HasInfinitesimalCharacter τ (S.f i).φ (b i)) ∧ l = ∑ i, (b i).map fun z : ℂ => z + S.x i
def Form.Bounds (f : Form F) : Prop := (∀ v a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ = 1) ∧
  (∀ v i c, 0 < i → i < f.n → IsUOperatorEigenfunction v i f.φ c → ‖c‖ ≤ √(q v) ^ (i * (f.n - i))) ∧
  ∀ τ l, HasInfinitesimalCharacter τ f.φ l → ∀ z ∈ l, ∃ m : ℤ, 2 * z.re = m
def Form.Tempered (f : Form F) : Prop := (∀ v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) ∧
  (∀ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) f.φ) ∧
  (∀ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) f.φ) ∧ f.Bounds
def Form.IsTemperedAtAlmostAllPlaces (f : Form F) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1

section clauses
variable (F) (K : Type) [Field K] [NumberField K] [Algebra F K]
def C1 : Prop := ∀ f : Form K, ∃ S : RealIsobaricSum F, S.rank = f.n * Module.finrank F K ∧ S.Unitary ∧
  (∀ (v : Pl F) (b : Pl K → Multiset ℂ),
    (∀ w : Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ Sat w f.φ (b w)) →
    S.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v},
      (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))) ∧
  ∀ (τ : F →+* ℂ) (l : (K →+* ℂ) → Multiset ℂ), (∀ τ', τ'.comp (algebraMap F K) = τ → HasInfinitesimalCharacter τ' f.φ (l τ')) →
    S.HasIsobaricInfinitesimalCharacter τ (∑ τ' with τ'.comp (algebraMap F K) = τ, l τ')
def BaseChangeExists : Prop := ∀ f : Form F, ∃ S : RealIsobaricSum K, S.rank = f.n ∧ S.Unitary ∧
  (∀ (w : Pl K) a, Sat (w.under (𝓞 F)) f.φ a →
    S.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
  ∀ (τ : K →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F K)) f.φ l → S.HasIsobaricInfinitesimalCharacter τ l
def C2 : Prop := ∀ f f' : Form F, ∃ S : RealIsobaricSum F, S.rank = f.n * f'.n ∧
  (∀ v a a', Sat v f.φ a → Sat v f'.φ a' → S.HasIsobaricSatakeParameters v (a.bind fun z => a'.map (z * ·))) ∧
  (f.IsTemperedAtAlmostAllPlaces ∨ f'.IsTemperedAtAlmostAllPlaces → S.Unitary ∧
    ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → S.HasIsobaricInfinitesimalCharacter τ (l.bind fun z => l'.map (z + ·)))
def TemperednessRankLeFive : Prop := ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
  [IsGalois F L], Group.IsSolvable (L ≃ₐ[F] L) → ∀ f : Form K, f.n ≤ 5 → f.Tempered
def TemperednessOfUnitarySupport : Prop := ∀ f : Form F, (∃ v a, Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1) ∨ (∃ v, HasUnitarySupercuspidalSupport v f.φ) ∨
  (∃ τ l, HasInfinitesimalCharacter τ f.φ l ∧ ∀ z ∈ l, z.re = 0) → f.Tempered
def SymmetricPowerLifts : Prop := ∀ f : Form F, f.n = 2 → ∀ k : ℕ, ∃ S : RealIsobaricSum F, S.rank = k + 1 ∧ S.Unitary ∧
  (∀ v α β, Sat v f.φ {α, β} → S.HasIsobaricSatakeParameters v ((Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j)) ∧
  ∀ τ s t, HasInfinitesimalCharacter τ f.φ {s, t} → S.HasIsobaricInfinitesimalCharacter τ ((Multiset.range (k + 1)).map fun j : ℕ => (k - j : ℂ) * s + j * t)
def StrongArtinAllDimensions : Prop := ∀ (N : ℕ) (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin N) ℂ), Continuous ρ → 0 < N →
  (∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∀ c (ι : AlgebraicClosure F →+* ℂ), (∀ z, ι (c z) = star (ι z)) → ∃ a : ℂ, (ρ c).val = a • 1) →
  ∃ f : Form F, f.n = N ∧
    (∀ (v : Pl F) (P : Ideal (𝓞 (AlgebraicClosure F))) σ, P.IsPrime → P.under (𝓞 F) = v.asIdeal →
      (∀ s, (∀ x, s • x - x ∈ P) → ρ s = 1) → (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) →
      Sat v f.φ (ρ σ).val.charpoly.roots) ∧
    ∀ τ, HasInfinitesimalCharacter τ f.φ (Multiset.replicate N 0)
end clauses
def TotallyRealFunctorialityTheorem : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], C2 F ∧ TemperednessOfUnitarySupport F ∧ SymmetricPowerLifts F ∧ StrongArtinAllDimensions F ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], TemperednessRankLeFive F K ∧ (IsTotallyReal K ∨ IsCMField K → C1 F K ∧ BaseChangeExists F K)
end RamanujanSelberg
end
end

section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate
noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
section
variable {k : Type} [Field k] [NumberField k]
def Par (f : Form k) (S : Finset (Pl k)) (a : Pl k → Multiset ℂ) : Prop := ∀ v ∉ S, Sat v f.φ (a v)
def eulerFactorPolynomial (a : Multiset ℂ) (X : ℂ) : ℂ := (a.map fun z => 1 - z * X).prod
def ten (a b : Multiset ℂ) : Multiset ℂ := a.bind fun z => b.map (z * ·)
def qs (v : Pl k) (s : ℂ) : ℂ := (q v : ℂ) ^ (-s)
def IsEuler (S : Finset (Pl k)) (E : Pl k → ℂ → ℂ) (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 2 < s.re → HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹) (L s)
def loc (S : Finset (Pl k)) (β : Pl k → Multiset ℂ) (μ : Multiset ℂ) (s : ℂ) : ℂ :=
  (∏ v ∈ S, eulerFactorPolynomial (β v) (qs v s)) * (μ.map fun m => (Gammaℝ (s + m))⁻¹).prod
def EntireOrd (H : ℂ → ℂ) (ρ : ℝ) : Prop :=
  Differentiable ℂ H ∧ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ s, ‖H s‖ ≤ C * Real.exp (‖s‖ ^ (ρ + η))
end
section
variable (k : Type) [Field k] [NumberField k]
def RiemannHypothesisCuspForms : Prop := ∀ (f : Form k) (S : Finset (Pl k)) (a : Pl k → Multiset ℂ) (L : ℂ → ℂ), Par f S a →
  IsEuler S (fun v => eulerFactorPolynomial (a v)) L → MeromorphicOn L {s | 1 / 2 < s.re} →
  ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ L s → L s ≠ 0
def RiemannHypothesisForPairs₂ : Prop := ∀ (f g : Form k) (S : Finset (Pl k)) (a b : Pl k → Multiset ℂ) (L : ℂ → ℂ), Par f S a → Par g S b →
  IsEuler S (fun v => eulerFactorPolynomial (ten (a v) (b v))) L → MeromorphicOn L {s | 1 / 2 < s.re} →
  ∃ (β : Pl k → Multiset ℂ) (μ : Multiset ℂ), ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ L s →
    analyticOrderAt L s ≤ analyticOrderAt (loc S β μ) s
end
def Eigen {k : Type} [Field k] [NumberField k] (f : Form k) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a
end GeneralLinearForms.SatakeSystemBackground
end
end

section
open NumberField IsDedekindDomain Filter RamanujanSelberg
namespace GeneralLinearForms.SatakeSystemBackground
def ProductsExactOff {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) : Prop := ∀ (f g : Form F) (a b : Pl F → Multiset ℂ),
  Par f S a → Par g S b → ∃ Y : RealIsobaricSum F, ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (ten (a v) (b v))
def WeakBaseChange (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] : Prop := ∀ f : Form k, Eigen f →
  ∃ Y : RealIsobaricSum k', ∀ᶠ w : Pl k' in cofinite, ∀ a, Sat (w.under (𝓞 k)) f.φ a → Y.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))
def WeakBaseChangeThreeQuadraticSteps (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [IsUnramifiedAtInfinitePlaces F K], Module.finrank F K = 2 →
    WeakBaseChange F K ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsUnramifiedAtInfinitePlaces K L], Module.finrank K L = 2 →
      WeakBaseChange K L ∧ ∀ (M : Type) [Field M] [NumberField M] [Algebra L M] [IsUnramifiedAtInfinitePlaces L M], Module.finrank L M = 2 → WeakBaseChange L M
end GeneralLinearForms.SatakeSystemBackground
end

section
open NumberField IsDedekindDomain RamanujanSelberg
namespace GeneralLinearForms.SatakeSystemBackground
def Reach (K : Type) [Field K] [NumberField K] : Prop := ∀ 𝒯 : ∀ (k : Type) [Field k] [NumberField k], Prop,
  (∀ (k : Type) [Field k] [NumberField k], IsTotallyReal k ∨ IsCMField k → 𝒯 k) →
  (∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L],
    Group.IsSolvable Gal(L/k) → 𝒯 k → 𝒯 L) → 𝒯 K
def LevelPlaces {K : Type} [Field K] [NumberField K] (S : Finset (Pl K)) : Prop := ∃ N : ℕ, N ≠ 0 ∧
  (IsTotallyReal K ∨ IsCMField K ∨ discr K ∣ N) ∧ ∀ v, v ∈ S ↔ (N : 𝓞 K) ∈ v.asIdeal
def LiftsAndProducts : Prop := ∀ (K : Type) [Field K] [NumberField K], WeakBaseChangeThreeQuadraticSteps K ∧ (Reach K → ∀ S : Finset (Pl K), LevelPlaces S → ProductsExactOff S)
end GeneralLinearForms.SatakeSystemBackground
end

section
open NumberField IsDedekindDomain RamanujanSelberg
namespace GeneralLinearForms.SatakeSystemBackground
def PrimeInduction : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] (N : ℕ) (S : Finset (Pl k)) (S' : Finset (Pl K)),
  Reach k → (Module.finrank k K).Prime → N ≠ 0 → 6 * discr k ∣ N → 6 * discr K ∣ N → (∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal) → (∀ w, w ∈ S' ↔ (N : 𝓞 K) ∈ w.asIdeal) →
  ∀ (f : Form K) (b : Pl K → Multiset ℂ), Par f S' b → ∃ Y : RealIsobaricSum k, ∀ v ∉ S,
    Y.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))))
end GeneralLinearForms.SatakeSystemBackground
end

section
open NumberField IsDedekindDomain Filter RamanujanSelberg
namespace GeneralLinearForms.SatakeSystemBackground
def WeakInduction (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] : Prop := ∀ (f : Form K) (S : Finset (Pl K)) (b : Pl K → Multiset ℂ), Par f S b →
  ∃ Y : RealIsobaricSum k, ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))))
def TemperedAlmostEverywhereInRank (k : Type) [Field k] [NumberField k] (n : ℕ) : Prop := ∀ f : Form k, f.n = n → Eigen f → f.IsTemperedAtAlmostAllPlaces
end GeneralLinearForms.SatakeSystemBackground
end

section
open NumberField IsDedekindDomain RamanujanSelberg
namespace GeneralLinearForms.SatakeSystemBackground
def PrimeBaseChange : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] (N : ℕ) (S : Finset (Pl k)) (S' : Finset (Pl K)),
  Reach k → (Module.finrank k K).Prime → N ≠ 0 → 6 * discr k ∣ N → 6 * discr K ∣ N → (∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal) → (∀ w, w ∈ S' ↔ (N : 𝓞 K) ∈ w.asIdeal) →
  ∀ (f : Form k) (a : Pl k → Multiset ℂ), Par f S a → ∃ Y : RealIsobaricSum K, ∀ w ∉ S',
    Y.HasIsobaricSatakeParameters w ((a (w.under (𝓞 k))).map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))
end GeneralLinearForms.SatakeSystemBackground
end

section
open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical
namespace GeneralLinearForms.SatakeSystemBackground
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def IsSpecialOrthogonalInvariant {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (φ : H → ℂ) : Prop :=
  ∀ o : GL (Fin n) ℝ, o.val * o.valᵀ = 1 → o.val.det = 1 → ∀ g, φ (g * j o) = φ g
end
end GeneralLinearForms.SatakeSystemBackground
end

section
open NumberField IsDedekindDomain Complex RamanujanSelberg
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
def FixedBySpecialOrthogonalAt {F : Type} [Field F] [NumberField F] (τ : F →+* ℂ) (f : Form F) : Prop := ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) f.φ
end GeneralLinearForms.SatakeSystemBackground
end
end

section
open NumberField Complex RamanujanSelberg
open scoped ComplexConjugate
noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground.UnitaryFixed
def IsUnitaryFixedAt {K : Type} [Field K] [NumberField K] (τ : K →+* ℂ) (f : Form K) : Prop := ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : K, e (algebraMap K _ x) = τ x) →
  ∀ o : GL (Fin f.n) ℂ, o.val * o.val.conjTranspose = 1 → ∀ g, f.φ (g * infinitePlaceEmbedding _ e o) = f.φ g
end GeneralLinearForms.SatakeSystemBackground.UnitaryFixed
end
end

section
open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg GeneralLinearForms.SatakeSystemBackground
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.DirichletMeans
def mean {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (φ : Pl k → ℂ) (σ : ℝ) : ℂ := (σ - 1 : ℝ) * ∑' v, if v ∈ S then 0 else φ v * (Real.log (q v) * q v ^ (-σ) : ℝ)
end GeneralLinearForms.DirichletMeans
end
end

section
open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.DirichletMeans
def Corollaries (k : Type) [Field k] [NumberField k] : Prop := (∀ S : Finset (Pl k), ProductsExactOff S) ∧ (RiemannHypothesisCuspForms k → RiemannHypothesisForPairs₂ k) ∧
  (∀ (S : Finset (Pl k)) (f g : Form k) a b, Par f S a → Par g S b → (∃ v ∉ S, a v ≠ b v) →
    ∀ ε > 0, ∀ᶠ σ in 𝓝[>] (1 : ℝ), 2 / (f.n + g.n : ℝ) ^ 2 - ε ≤ (mean S (fun v => if (a v).sum = (b v).sum then 0 else 1) σ).re) ∧
  (∀ (S : Finset (Pl k)) (r : ℕ) (f : Fin r → Form k) (a : Fin r → Pl k → Multiset ℂ), (∀ i, Par (f i) S (a i)) →
    (∀ φ : (Fin r → ℂ) → ℂ, Continuous φ → ∃ c, Tendsto (mean S fun v => φ fun i => (a i v).sum) (𝓝[>] 1) (𝓝 c)) ∧
    ∀ e e' : Fin r → ℕ, ∃ m : ℕ, Tendsto (mean S fun v => ∏ i, (a i v).sum ^ e i * conj (a i v).sum ^ e' i) (𝓝[>] 1) (𝓝 m)) ∧
  ∀ (τ : k →+* ℂ) (f : Form k) (l : Multiset ℂ), HasInfinitesimalCharacter τ f.φ l → (IsTotallyReal k ∧ FixedBySpecialOrthogonalAt τ f ∨ IsTotallyComplex k ∧ Eigen f ∧ UnitaryFixed.IsUnitaryFixedAt τ f) → ∀ z ∈ l, z.re = 0
end GeneralLinearForms.SatakeSystemBackground
end
end

section
open NumberField Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups
noncomputable section
namespace GeneralLinearForms.ClassicalForms
open GeneralLinearForms.SatakeSystemBackground
abbrev integralToRealGL {n : ℕ} (γ : SpecialLinearGroup (Fin n) ℤ) : GL (Fin n) ℝ := SpecialLinearGroup.mapGL ℝ γ
structure CuspFn {n : ℕ} (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) : Prop where
  hn : ∀ (g o : GL (Fin n) ℝ) (t : ℝ), o.val * o.valᵀ = t • 1 → φ (g * o) = φ g
  inv : ∀ γ : SpecialLinearGroup (Fin n) ℤ, (∀ a b, (N : ℤ) ∣ (γ.val - 1) a b) → ∀ g, φ (integralToRealGL γ * g) = φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : ∀ (σ : SpecialLinearGroup (Fin n) ℤ) i, 0 < i → i < n → ∀ g, ∫ x in Set.Icc (0 : Blk n i → ℝ) fun _ => N, φ (integralToRealGL σ * uni x * g) = 0
  ne : φ ≠ 0
def MaassFn {n : ℕ} (N : ℕ) (l : Multiset ℂ) (φ : GL (Fin n) ℝ → ℂ) : Prop := 0 < n ∧ N ≠ 0 ∧ CuspFn N φ ∧ InfAt (MonoidHom.id _) φ l
end GeneralLinearForms.ClassicalForms
end
end

section
open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups
noncomputable section
namespace GeneralLinearForms.ClassicalForms
open GeneralLinearForms.SatakeSystemBackground
def HermiteNormalForms (n m : ℕ) : Finset (Fin n → Fin n → ℕ) := (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.range (m + 1)).filter fun C =>
  ∏ a, C a a = m ∧ ∀ a b, (b < a → C a b = 0) ∧ (a < b → C a b < C b b)
def realGLOfMatrix {n : ℕ} (C : Fin n → Fin n → ℕ) : GL (Fin n) ℝ := if h : IsUnit (of fun a b => (C a b : ℝ)) then h.unit else 1
section
variable {n N : ℕ} (χ : DirichletCharacter ℂ N)
def Tm (m : ℕ) (φ : GL (Fin (n + 1)) ℝ → ℂ) (g : GL (Fin (n + 1)) ℝ) : ℂ := ((√m : ℝ) : ℂ)⁻¹ ^ n * ∑ C ∈ HermiteNormalForms (n + 1) m, χ (∏ a : Fin n, C a.castSucc a.castSucc : ℕ) * φ (realGLOfMatrix C * g)
def IsMaassCuspFormGammaZero (l : Multiset ℂ) (φ : GL (Fin (n + 1)) ℝ → ℂ) : Prop := 0 < n ∧ MaassFn N l φ ∧ ∀ γ : SpecialLinearGroup (Fin (n + 1)) ℤ,
  (∀ b : Fin n, (N : ℤ) ∣ γ.val (Fin.last n) b.castSucc) → ∀ g, φ (integralToRealGL γ * g) = χ (γ.val (Fin.last n) (Fin.last n) : ℤ) * φ g
def HeckeEigen (m : ℕ) (φ : GL (Fin (n + 1)) ℝ → ℂ) (c : ℂ) : Prop := m ≠ 0 ∧ m.Coprime N ∧ ∀ g, Tm χ m φ g = c * φ g
end
def IsInverseEulerSeries (c : ℕ → ℂ) (β : Multiset ℂ) : Prop := PowerSeries.mk c * (β.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod = 1
def dn (n m : ℕ) : ℕ := (ArithmeticFunction.zeta ^ n) m
end GeneralLinearForms.ClassicalForms
end
end

section
open NumberField Complex RamanujanSelberg Matrix
open scoped Classical
noncomputable section
namespace GeneralLinearForms.ClassicalForms
open GeneralLinearForms.SatakeSystemBackground
def glLaplacian {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (φ : H → ℂ) (g : H) : ℂ := -(1 / 2) * ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a φ) g
def LapAt {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (φ : H → ℂ) (c : ℂ) : Prop := SmoothAt j φ ∧ ∀ g, glLaplacian j φ g = c * φ g
def LapFn {n : ℕ} (N : ℕ) (c : ℂ) (φ : GL (Fin n) ℝ → ℂ) : Prop := 0 < n ∧ N ≠ 0 ∧ CuspFn N φ ∧ LapAt (MonoidHom.id _) φ c
end GeneralLinearForms.ClassicalForms
end
end

section
open NumberField RamanujanSelberg
namespace GeneralLinearForms.SatakeSystemBackground
def SphericalAt {k : Type} [Field k] [NumberField k] (τ : k →+* ℂ) (f : Form k) : Prop := ComplexEmbedding.IsReal τ ∧ FixedBySpecialOrthogonalAt τ f ∨ ¬ ComplexEmbedding.IsReal τ ∧ UnitaryFixed.IsUnitaryFixedAt τ f
end GeneralLinearForms.SatakeSystemBackground
end

section
open NumberField IsDedekindDomain RamanujanSelberg
namespace GeneralLinearForms.SatakeSystemBackground
def AllWeakTransfers : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], WeakInduction k K ∧ WeakBaseChange k K
end GeneralLinearForms.SatakeSystemBackground
end

section
open Complex
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.GammaFactors
structure GammaFactorData where
  K : ℝ
  l : List (ℝ × ℂ)
def GammaFactorData.Ok (γ : GammaFactorData) (d : ℝ) : Prop := 0 < γ.K ∧ (∀ x ∈ γ.l, 0 < x.1 ∧ 0 ≤ x.2.re) ∧ 2 * (γ.l.map Prod.fst).sum = d
def GammaFactorData.val (γ : GammaFactorData) (s : ℂ) : ℂ := (γ.K : ℂ) ^ s * (γ.l.map fun x => Gamma (x.1 * s + x.2)).prod
end GeneralLinearForms.GammaFactors
end
end

section
open NumberField IsDedekindDomain Complex RamanujanSelberg
open scoped ComplexConjugate
noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
structure Selberg (d : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) : Prop where
  one : a 1 = 1
  ram : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n ≠ 0, ‖a n‖ ≤ C * (n : ℝ) ^ ε
  ser : ∀ s : ℂ, 1 < s.re → F s = LSeries a s
  ent : ∃ (m : ℕ) (G : ℂ → ℂ) (ρ : ℝ), EntireOrd G ρ ∧ ∀ s ≠ 1, G s = (s - 1) ^ m * F s
  fe : ∃ (γ : GammaFactors.GammaFactorData) (ε : ℂ), γ.Ok d ∧ ‖ε‖ = 1 ∧ ∀ s : ℂ, 0 < s.re → s.re < 1 → γ.val s * F s = ε * conj (γ.val (1 - conj s) * F (1 - conj s))
  eul : ∃ (b : ℕ → ℂ) (θ C : ℝ), θ < 1 / 2 ∧ (∀ n, ¬ IsPrimePow n → b n = 0) ∧ (∀ n, ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧ ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ F s = exp (LSeries b s)
end GeneralLinearForms.SatakeSystemBackground
end
end

section
open NumberField IsDedekindDomain RamanujanSelberg
namespace GeneralLinearForms.SatakeSystemBackground
def PlacesOver {k : Type} [Field k] [NumberField k] (N : ℕ) (S : Finset (Pl k)) : Prop :=
  N ≠ 0 ∧ 6 * discr k ∣ N ∧ ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal
def StepExactOff {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (S : Finset (Pl k)) (S' : Finset (Pl K)) : Prop :=
  (∀ (f : Form k) (a : Pl k → Multiset ℂ), Par f S a → ∃ Y : RealIsobaricSum K, ∀ w ∉ S',
    Y.HasIsobaricSatakeParameters w ((a (w.under (𝓞 k))).map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))) ∧
  ∀ (f : Form K) (b : Pl K → Multiset ℂ), Par f S' b → ∃ Y : RealIsobaricSum k, ∀ v ∉ S,
    Y.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))))
structure TowerClass (𝒯 : ∀ (k : Type) [Field k] [NumberField k], Prop) : Prop where
  up : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → 𝒯 k → 𝒯 K
  prod : ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (S : Finset (Pl k)), 𝒯 k → PlacesOver N S → ProductsExactOff S
  step : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] (N : ℕ) (S : Finset (Pl k)) (S' : Finset (Pl K)),
    𝒯 k → (Module.finrank k K).Prime → PlacesOver N S → PlacesOver N S' → StepExactOff S S'
end GeneralLinearForms.SatakeSystemBackground
end

section
open NumberField
namespace GeneralLinearForms.SatakeSystemBackground
def TowerTransfers : Prop := TowerClass Reach
end GeneralLinearForms.SatakeSystemBackground
end

section
open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.Main
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans
section
variable (k : Type) [Field k] [NumberField k]
def Unramified : Prop := ∀ (f : Form k) v a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ = 1
def MultOne : Prop := ∀ (S : Finset (Pl k)) (f g : Form k) a b, Par f S a → Par g S b → (∃ v ∉ S, a v ≠ b v) →
  ∀ ε > 0, ∀ᶠ σ in 𝓝[>] (1 : ℝ), 2 / (f.n + g.n : ℝ) ^ 2 - ε ≤ (mean S (fun v => if (a v).sum = (b v).sum then 0 else 1) σ).re
def FinitePlaces : Prop := ∀ (f : Form k) v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ ∧ ∀ i c, 0 < i → i < f.n → IsUOperatorEigenfunction v i f.φ c → ‖c‖ ≤ √(q v) ^ (i * (f.n - i))
def SelbergConj : Prop := ∀ (τ : k →+* ℂ) (f : Form k) (l : Multiset ℂ), HasInfinitesimalCharacter τ f.φ l → SphericalAt τ f → ∀ z ∈ l, z.re = 0
def Products : Prop := ∀ f f' : Form k, ∃ S : RealIsobaricSum k, S.rank = f.n * f'.n ∧ S.Unitary ∧
  (∀ v a a', Sat v f.φ a → Sat v f'.φ a' → S.HasIsobaricSatakeParameters v (a.bind fun z => a'.map (z * ·))) ∧ ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → S.HasIsobaricInfinitesimalCharacter τ (l.bind fun z => l'.map (z + ·))
def Polys : Prop := ∀ (S : Finset (Pl k)) (r : ℕ) (f : Fin r → Form k) (a : Fin r → Pl k → Multiset ℂ), (∀ i, Par (f i) S (a i)) →
  ∀ (P : MvPolynomial (Fin r ⊕ Fin r) ℤ) (p : Pl k → ℂ) (M : ℝ), (∀ v, p v = MvPolynomial.aeval (Sum.elim (fun i => (a i v).sum) fun i => conj (a i v).sum) P) → (∀ v ∉ S, ‖p v‖ ≤ M) →
  (∀ v ∉ S, p v = 0) ∨ ∀ ε > 0, ∀ᶠ σ in 𝓝[>] (1 : ℝ), 1 / M ^ 2 - ε ≤ (mean S (fun v => if p v = 0 then 0 else 1) σ).re
def Everywhere : Prop := (∀ f : Form k, f.Tempered) ∧ SelbergConj k ∧ Products k ∧ Corollaries k ∧ Polys k
def SelbergClass (K : Type) [Field K] [NumberField K] [Algebra k K] : Prop := ∀ (r : ℕ) (f : Fin r → Form K),
  ∃ (T : Multiset ℝ) (c : ℕ → ℂ) (F : ℂ → ℂ) (β : Pl k → Multiset ℂ), 0 ∉ T ∧ Selberg ((Module.finrank ℚ K * ∏ i, (f i).n : ℕ) - (Module.finrank ℚ k * T.card : ℕ)) c F ∧
    (∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → F s ≠ 0) ∧ IsEuler ∅ (fun v => eulerFactorPolynomial (β v)) F ∧ ∀ (v : Pl k) (a : Fin r → Pl K → Multiset ℂ),
      (∀ w : Pl K, w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ ∀ i, Sat w (f i).φ (a i w)) → β v + T.map (fun u : ℝ => qs v (u * I)) =
        ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, ((List.ofFn fun i => a i w).foldr ten {1}).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))
end
def Hecke : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (l : Multiset ℂ) (φ : GL (Fin (n + 1)) ℝ → ℂ), ClassicalForms.IsMaassCuspFormGammaZero χ l φ →
  (∀ m c, ClassicalForms.HeckeEigen χ m φ c → ‖c‖ ≤ ClassicalForms.dn (n + 1) m) ∧
  ∀ (p : ℕ) (c : ℕ → ℂ), p.Prime → (∀ j, ClassicalForms.HeckeEigen χ (p ^ j) φ (c j)) → ∃ β : Multiset ℂ, β.card = n + 1 ∧ ClassicalForms.IsInverseEulerSeries c β ∧ ∀ z ∈ β, ‖z‖ = 1
def Laplace : Prop := ∀ (n N : ℕ) (φ : GL (Fin n) ℝ → ℂ), (∀ l, ClassicalForms.MaassFn N l φ → ∀ z ∈ l, z.re = 0) ∧
  ∀ c, ClassicalForms.LapFn N c φ → ∃ x : ℝ, c = x ∧ ((n : ℝ) ^ 3 - n) / 24 ≤ x
def NoPremise : Prop := Hecke ∧ ∀ (k : Type) [Field k] [NumberField k], Unramified k ∧ (∀ n, TemperedAlmostEverywhereInRank k n) ∧ MultOne k
def OnProducts : Prop := LiftsAndProducts → ∀ (k : Type) [Field k] [NumberField k], IsTotallyReal k ∨ PrimeInduction ∧ Reach k → FinitePlaces k
def OnSoluble : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → Laplace ∧ ∀ (k : Type) [Field k] [NumberField k], Reach k → Everywhere k ∧ (IsTotallyReal k → SelbergClass k k) ∧
  (∃ (k₀ : Type) (_ : Field k₀) (_ : NumberField k₀) (_ : Algebra k₀ k), IsTotallyReal k₀ ∧ SelbergClass k₀ k) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → C1 k K ∧ BaseChangeExists k K
def OnTransfers : Prop := LiftsAndProducts → AllWeakTransfers → Laplace ∧ ∀ (k : Type) [Field k] [NumberField k], Everywhere k ∧ SelbergClass ℚ k ∧ (RiemannHypothesisCuspForms ℚ → RiemannHypothesisCuspForms k ∧ RiemannHypothesisForPairs₂ k) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra k K], C1 k K ∧ BaseChangeExists k K
def EveryPlaceTotallyRealConditional : Prop := RamanujanSelberg.TotallyRealFunctorialityTheorem → Laplace ∧ ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], Everywhere k ∧ SelbergClass k k
def All : Prop := NoPremise ∧ OnProducts ∧ OnSoluble ∧ OnTransfers ∧ EveryPlaceTotallyRealConditional
end GeneralLinearForms.Main
end
end
