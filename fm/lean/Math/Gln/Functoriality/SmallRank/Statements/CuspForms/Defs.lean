import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.ChevalleyEilenberg
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
abbrev SquareMatrix₇ (n : ℕ) (A : Type) := Matrix (Fin n) (Fin n) A
abbrev GLFin (n : ℕ) (A : Type) [CommRing A] := GL (Fin n) A
abbrev GK (K : Type) [Field K] [NumberField K] (n : ℕ) := GA K (Fin n)
section glob
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure Cb (φ : GK K n → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g
  cen : ∀ z : IdeleGroup₃ K, ∃ c : ℂ, ∀ g, φ (scA z * g) = c * φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : SymplecticTransfer.Cuspidal (Γ1 K (Fin n)) (𝒩 K (Fin n)) (res1 φ)
  ne : φ ≠ 0
def evI (w : InfinitePlace K) : Ad K →+* w.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) w).comp (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeles₄ K))
def IsAdelicModelComparison (e : G K n ≃ₜ* GK K n) : Prop := ∀ g,
  (∀ w : RP K, (e g).1.1 w = GeneralLinearGroup.map ((ringEquivRealOfIsReal w.2).toRingHom.comp (evI w.1)) g) ∧
  (∀ w : CP K, (e g).1.2 w = GeneralLinearGroup.map ((ringEquivComplexOfIsComplex w.2).toRingHom.comp (evI w.1)) g) ∧
  (e g).2 = GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)) g
def ipK (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))) (a b : GK K n → ℂ) : ℂ := ∫ y in D, a y.1 * conj (b y.1) ∂μ
def PairsWithCuspidal (φ : GK K n → ℂ) (π : Cusp K (Fin n)) (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))) : Prop :=
  μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K _) D μ ∧ SymplecticTransfer.CuspRep (Γ1 K _) (𝒩 K _) μ D (π.1.map res1) ∧
  ∃ s : ℂ, s.re = 0 ∧ Cen π.1 s ∧ Cen (Submodule.span ℂ {φ}) s
def TranslateSpanSup (φ : GK K n → ℂ) (π : Cusp K (Fin n)) : Submodule ℂ (GK K n → ℂ) := Submodule.span ℂ (Set.range fun x => rt x φ) ⊔ π.1
structure PeterssonProductProperties (φ : GK K n → ℂ) (π : Cusp K (Fin n)) (B : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ) →ₗ⋆[ℂ] ℂ) : Prop where
  inv : ∀ x, ∀ a ∈ TranslateSpanSup φ π, ∀ b ∈ π.1, B (rt x a) (rt x b) = B a b
  herm : ∀ a ∈ π.1, ∀ b ∈ π.1, B a b = conj (B b a)
  pos : ∀ b ∈ π.1, b ≠ 0 → 0 < (B b b).re
  cont : ∀ a ∈ TranslateSpanSup φ π, ∀ b ∈ π.1, Continuous fun x => B (rt x a) b
  der : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) P T, Continuous j → IsGK P → IsGKModuleMap j P π.1 T → ∀ f ∈ P, ∀ X, ∀ a ∈ TranslateSpanSup φ π,
    HasDerivAt (fun t : ℝ => B a (rt (j (matrixExpGL X t)) (T f))) (B a (T (lieDerivativeAlong (MonoidHom.id _) X f))) 0
  fubini₃ : ∀ (Z : Type) [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z)
    [SFinite ν] (α : Z → ℂ) (j : Z → GK K n), Integrable α ν → Continuous j → (∀ g, ∫ z, α z * φ (g * j z) ∂ν = 0) →
    ∀ b ∈ π.1, ∫ z, α z * B (rt (j z) φ) b ∂ν = 0
def satR (π : Cusp K (Fin n)) (v : Pl K) : Multiset ℂ := Classical.epsilon fun t => ∃ α, HeckeM (π.loc v) α ∧ t = ms α
def cj (n : ℕ) : GLFin n ℂ →* GLFin n ℂ := GeneralLinearGroup.map (starRingEnd ℂ)
def HasInfCharProductModel (τ : K →+* ℂ) (φ : GK K n → ℂ) (l : Multiset ℂ) : Prop :=
  if h : (InfinitePlace.mk τ).IsReal then InfAt (jR ⟨_, h⟩) φ l else
  if τ = (InfinitePlace.mk τ).embedding then InfAt (jC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩) φ l
  else InfAt ((jC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).comp (cj n)) φ l
def JOk {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (π : Cusp K (Fin n)) : Prop := Continuous j ∧
  π.fin ⊆ Submodule.span ℂ {φ | ∃ M T, IsGK M ∧ IsGKModuleMap j M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T}
def Ann (φ : G K n → ℂ) (v : Pl K) (ρ : Rp (GLv (Fin n) v)) (y : ρ.Y) : Prop := ∀ (ι : Type) [Fintype ι] (c : ι → ℂ)
  (g : ι → GLv (Fin n) v), (∀ x, ∑ i, c i * φ (x * finitePlaceEmbedding v (g i)) = 0) → ∑ i, c i • ρ.π (g i) y = 0
def Link (φ : G K n → ℂ) (π : Cusp K (Fin n)) : Prop :=
  (∀ v, IsOpen {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} → ∃ y : (π.loc v).Y, y ≠ 0 ∧ Ann φ v (π.loc v) y) ∧
  ∀ τ l, HasInfinitesimalCharacter τ φ l → π.inf τ = l
def IsSupercuspidalFormAt (v : Pl K) (φ : G K n → ℂ) : Prop := IsOpen {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} ∧
  ∀ i, 0 < i → i < n → ∀ h, ∃ s : Finset (Blk n i → v.adicCompletion K), s.Nonempty ∧
    ∀ g, ∑ x ∈ s, φ (g * finitePlaceEmbedding v (uni x * h)) = 0
def IsUOperatorEigenvalue {v : Pl K} (ρ : Rp (GLv (Fin n) v)) (i : ℕ) (c : ℂ) : Prop := ∃ y : ρ.Y, y ≠ 0 ∧
  (∀ x : Blk n i → v.adicCompletionIntegers K, ρ.π (uni fun p => (x p).val) y = y) ∧ ∃ ϖ, Unif v ϖ ∧
  ∑ᶠ b : Blk n i → 𝓞 K ⧸ v.asIdeal, ρ.π (uni (fun p => algebraMap (𝓞 K) _ (b p).out) * blockScalarDiagonal i ϖ) y = c • y
def JacquetModuleKernel {v : Pl K} (ρ : Rp (GLv (Fin n) v)) (i : ℕ) : Submodule ℂ ρ.Y :=
  Submodule.span ℂ {x | ∃ (u : Blk n i → Fv K v) (y : ρ.Y), x = ρ.π (uni u) y - y}
def CasselmanExponentBound₂ {v : Pl K} (ρ : Rp (GLv (Fin n) v)) : Prop := ∀ i, 0 < i → i < n → ∀ ϖ, Unif v ϖ → ∀ (y : ρ.Y) (c : ℂ),
  y ∉ JacquetModuleKernel ρ i → ρ.π (blockScalarDiagonal i ϖ) y - c • y ∈ JacquetModuleKernel ρ i → ‖c‖ * √(q v) ^ (i * (n - i)) ≤ 1
end glob
def AdelicModelComparisonExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ e : G K n ≃ₜ* GK K n, IsAdelicModelComparison e
def AdelicModelComparisonProperties : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (e : G K n ≃ₜ* GK K n), IsAdelicModelComparison e →
  (∀ γ, e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ) ∧ (∀ v k, e (finitePlaceEmbedding v k) = finitePlaceEmbeddingGL v k) ∧
  (∀ (w : RP K) h, e (infinitePlaceEmbedding w.1 (ringEquivRealOfIsReal w.2) h) = jR w h) ∧
  (∀ (w : CP K) h, e (infinitePlaceEmbedding w.1 (ringEquivComplexOfIsComplex w.2) h) = jC w h) ∧
  (∀ z : IdeleGroup₃ K, ∃ z', e (blockScalarDiagonal n z') = scA z) ∧ ∀ z', ∃ z : IdeleGroup₃ K, e (blockScalarDiagonal n z') = scA z
def FundamentalDomainCuspidalityTest : Prop := ∀ (F : Type) [Field F] [NumberField F] (n i : ℕ),
  (∃ (μ : Measure (Blk n i → Ad F)) (D : Set (Blk n i → Ad F)), μ.IsAddHaarMeasure ∧
    IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 F) F) D μ) ∧
  ∀ (μ μ' : Measure (Blk n i → Ad F)) [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] (D D' : Set (Blk n i → Ad F)),
    IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 F) F) D μ →
    IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 F) F) D' μ' →
    0 < μ D ∧ μ D < ⊤ ∧ ∀ f : (Blk n i → Ad F) → ℂ, Continuous f →
      (∀ (a : Blk n i → F) x, f ((fun p => algebraMap F _ (a p)) + x) = f x) → ∫ x in D, f x ∂μ = 0 → ∫ x in D', f x ∂μ' = 0
def AdelicModelFunctionTransfer : Prop := AdelicModelComparisonProperties → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (e : G K n ≃ₜ* GK K n) (φ : GK K n → ℂ), IsAdelicModelComparison e →
  IsCuspForm (fun g => φ (e g)) → Cb φ
def AdelicModelCuspidalityTransfer : Prop := AdelicModelComparisonProperties → FundamentalDomainCuspidalityTest → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (e : G K n ≃ₜ* GK K n) (φ : GK K n → ℂ),
  IsAdelicModelComparison e → Cb φ → IsCuspForm fun g => φ (e g)
def AdelicModelInfCharTransfer : Prop := AdelicModelComparisonProperties → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (e : G K n ≃ₜ* GK K n) (φ : GK K n → ℂ) τ l, IsAdelicModelComparison e →
  (HasInfinitesimalCharacter τ (fun g => φ (e g)) l ↔ HasInfCharProductModel τ φ l)
def CuspFormPairsWithCuspidal : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : GK K n → ℂ), 0 < n → Cb φ →
  ∃ π μ D, PairsWithCuspidal φ π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0
def Spec2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : GK K n → ℂ) π μ D, 0 < n → Cb φ → PairsWithCuspidal φ π μ D →
  ∃ B, PeterssonProductProperties φ π B ∧ ∀ ψ ∈ π.1, B φ ψ = ipK μ D φ ψ
def FinV : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : GK K n → ℂ) (π : Cusp K (Fin n)) B (v : Pl K), PeterssonProductProperties φ π B →
  (∃ ψ ∈ π.fin, B φ ψ ≠ 0) → IsOpen {k | rt (finitePlaceEmbeddingGL v k) φ = φ} → ∃ y : (π.loc v).Y, y ≠ 0 ∧
    ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → GLv (Fin n) v), ∑ i, c i • rt (finitePlaceEmbeddingGL v (g i)) φ = 0 → ∑ i, c i • (π.loc v).π (g i) y = 0
def Bdd : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary → ∀ ψ ∈ π.fin, ψ ≠ 0 → Cb ψ
def LieClosedFamilySmooth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (V : Type) (C : V → GLFin n 𝕜 → ℂ) (d : SquareMatrix₇ n 𝕜 → V → V), (∀ v, Continuous (C v)) →
  (∀ v X g, HasDerivAt (fun t : ℝ => C v (g * matrixExpGL X t)) (C (d X v) g) 0) →
  (∀ v g, IsLinearMap ℝ fun X => C (d X v) g) → ∀ v, SmoothG (C v)
def SmT : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) P T,
  Continuous j → IsGK P → IsGKModuleMap j P π.1 T → ∀ f ∈ P, SmoothAt j (T f)
def HkL : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K), KO v n = SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧
  IsOpen (KO v n : Set (GLv (Fin n) v)) ∧ (∃ ϖ, Unif v ϖ) ∧ ∀ ϖ, Unif v ϖ → ∀ i ≤ n,
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GLv (Fin n) v) : _ ⧸ KO v n)).Finite ∧
    ∀ (ρ : Rp (GLv (Fin n) v)) α y, HeckeM ρ α → (∀ k ∈ KO v n, ρ.π k y = y) →
      ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GLv (Fin n) v) : _ ⧸ KO v n), ρ.π h.out y =
        ((√(q v) : ℂ) ^ (i * (n - i)) * (ms α).esymm i) • y
def SatakeLocalComponentProperties : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (v : Pl K), (π.loc v).Good ∧
  π.IsLoc v (π.loc v) ∧ ((π.loc v).Sph ↔ ∃ α, HeckeM (π.loc v) α) ∧ ∀ α, HeckeM (π.loc v) α → satR π v = ms α
def LinkedFormLocalComparison : Prop := HkL → SatakeLocalComponentProperties → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : G K n → ℂ) (π : Cusp K (Fin n)) (v : Pl K),
  Link φ π → (∀ a, Sat v φ a → (π.loc v).Sph ∧ satR π v = a) ∧ (IsSupercuspidalFormAt v φ → AutomorphicRepresentationsGL.SCusp (π.loc v)) ∧
    ∀ i c, IsUOperatorEigenfunction v i φ c → IsUOperatorEigenvalue (π.loc v) i c
def JacquetContractingOperatorEigenvalueBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) (ρ : Rp (GLv (Fin n) v)), SymplecticTransfer.Smooth ρ.π → CasselmanExponentBound₂ ρ →
  ∀ i c, 0 < i → i < n → IsUOperatorEigenvalue ρ i c → ‖c‖ ≤ √(q v) ^ (i * (n - i))
def UpV : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), ∃ ψ ∈ π.fin, ψ ≠ 0 ∧
  ∀ v, (π.loc v).Sph → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) ψ = ψ
def UpH : Prop := HkL → SatakeLocalComponentProperties → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (v : Pl K) α, HeckeM (π.loc v) α →
  ∀ ψ ∈ π.fin, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) ψ = ψ) → ∀ ϖ, Unif v ϖ → ∀ i ≤ n, ∀ g,
    ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GLv (Fin n) v) : _ ⧸ KO v n), ψ (g * finitePlaceEmbeddingGL v h.out) =
      (√(q v) : ℂ) ^ (i * (n - i)) * (ms α).esymm i * ψ g
section cap
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
def capelliColumnDet (E : Fin n → Fin n → A) (u : ℂ) : A := ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b =>
  E (σ b) b + if σ b = b then algebraMap ℂ A (u + ((n : ℂ) - 1) / 2 - b.val) else 0).prod
def capelliReversedDet (E : Fin n → Fin n → A) (u : ℂ) : A := ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b =>
  E (σ b.rev) b.rev + if σ b.rev = b.rev then algebraMap ℂ A (u + ((n : ℂ) - 1) / 2 - b.val) else 0).prod
end cap
def CapAlg : Prop := ∀ (n : ℕ) (A : Type) [Ring A] [Algebra ℂ A] (E : Fin n → Fin n → A) (u : ℂ), UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E →
  capelliColumnDet E u = capelliReversedDet E u ∧ ∀ g : GLFin n ℂ, capelliColumnDet (fun a b => ∑ c, ∑ d, (g.val c a * g⁻¹.val b d) • E c d) u = capelliColumnDet E u
def CapCalc : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), ∃ (W : Submodule ℂ (GLFin n 𝕜 → ℂ)) (E : Fin n → Fin n → Module.End ℂ W)
  (θ : 𝕜 →+* ℂ), (∀ f, f ∈ W ↔ SmoothG f) ∧ (∀ a b f, (E a b f).1 = elementaryLieDerivative (.id _) a b f.1) ∧ UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E ∧
  (∀ u f, (capelliColumnDet E u f).1 = capelli (.id _) u f.1) ∧ (∀ g, ∀ f ∈ W, rt g f ∈ W) ∧
  ∀ g a b, ∀ f ∈ W, rt g (elementaryLieDerivative (.id _) a b f) = ∑ c, ∑ d, (θ (g.val c a) * θ (g⁻¹.val b d)) • elementaryLieDerivative (.id _) c d (rt g f)
def CapelliOnPrincipalSeries : Prop := CapAlg → CapCalc → ∀ n : ℕ,
  (∀ (e : Fin n → ℕ) (u : Fin n → ℂ), ∀ f ∈ principalSeriesKFinite (fun a => chR (e a) (u a)), ∀ z g,
    capelli (.id _) z f g = (∏ a, (z + u a)) * f g) ∧
  ∀ (k : Fin n → ℤ) (u : Fin n → ℂ), ∀ f ∈ principalSeriesKFinite (fun a => chC (k a) (u a)), ∀ z g,
    capelli (.id _) z f g = (∏ a, (z + (u a + k a / 2))) * f g ∧ capelli (cj n) z f g = (∏ a, (z + (u a - k a / 2))) * f g
def Weak : Prop := CapCalc → ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (U : Set (GLFin n 𝕜 → ℂ)) (m : GLFin n 𝕜 → ℂ) (u c : ℂ),
  (∀ f ∈ U, SmoothG f ∧ ∀ g, capelli (.id _) u f g = c * f g) → SmoothG m →
  (∀ [MeasurableSpace (GLFin n 𝕜)] [BorelSpace (GLFin n 𝕜)] (ν : Measure (GLFin n 𝕜)) [SFinite ν] (α : GLFin n 𝕜 → ℂ), Integrable α ν →
    (∀ f ∈ U, ∫ h, α h * f h ∂ν = 0) → ∫ h, α h * m h ∂ν = 0) → ∀ g, capelli (.id _) u m g = c * m g
def ArchimedeanEmbeddingConditions : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)),
  (∀ w, JOk (jR w) π) ∧ ∀ w, JOk (jC w) π ∧ JOk ((jC w).comp (cj n)) π
def KFiniteSpannedByStandardModules : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)),
  (∀ w, π.fin ⊆ Submodule.span ℂ {φ | ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (T : _),
    (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧ π.parR w = Finset.univ.val.map a ∧ IsGK (realStandardModule β a ε) ∧
    IsGKModuleMap (jR w) (realStandardModule β a ε) π.1 T ∧ φ ∈ (realStandardModule β a ε).map T}) ∧
  ∀ w, π.fin ⊆ Submodule.span ℂ {φ | ∃ (a : Fin n → ℤ × ℂ) (T : _), π.parC w = Finset.univ.val.map a ∧
    IsGK (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) ∧
    IsGKModuleMap (jC w) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) π.1 T ∧
    φ ∈ (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)).map T}
def KFiniteVectorInfChar₂ : Prop := CapAlg → CapCalc → CapelliOnPrincipalSeries → KFiniteSpannedByStandardModules → SmT → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)),
  ∀ ψ ∈ π.fin, ∀ τ, HasInfCharProductModel τ ψ (π.inf τ)
def PairedInfCharTransfer : Prop := CapCalc → Weak → LieClosedFamilySmooth → SmT → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : GK K n → ℂ) (π : Cusp K (Fin n)) B
  (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) l l', PeterssonProductProperties φ π B → (∃ ψ ∈ π.fin, B φ ψ ≠ 0) → JOk j π → InfAt j φ l →
  (∀ ψ ∈ π.fin, InfAt j ψ l') → l = l'
def Down : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : Form K), ∃ π : Cusp K (Fin f.n), π.Unitary ∧ Link f.φ π
def Up : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : UC K), ∃ f : Form K, f.n = π.1.1 ∧
  (∀ v, (π.1.2.loc v).Sph → Sat v f.φ (satR π.1.2 v)) ∧ ∀ τ, HasInfinitesimalCharacter τ f.φ (π.1.2.inf τ)
def FunctionToRepresentationDescent : Prop := AdelicModelComparisonExists → AdelicModelComparisonProperties → AdelicModelFunctionTransfer → AdelicModelInfCharTransfer → CuspFormPairsWithCuspidal → Spec2 → FinV → ArchimedeanEmbeddingConditions →
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), ∀ ψ ∈ π.fin, ∀ τ, HasInfCharProductModel τ ψ (π.inf τ)) →
  CapCalc → Weak → LieClosedFamilySmooth → SmT → PairedInfCharTransfer → Down
def AsU : Prop := AdelicModelComparisonExists → AdelicModelComparisonProperties → FundamentalDomainCuspidalityTest → AdelicModelCuspidalityTransfer → AdelicModelInfCharTransfer → Bdd → HkL → SatakeLocalComponentProperties → UpV → UpH →
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), ∀ ψ ∈ π.fin, ∀ τ, HasInfCharProductModel τ ψ (π.inf τ)) → Up
end RamanujanSelberg
