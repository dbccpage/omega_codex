import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
def C3two : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : UC F), TotallyRealFunctoriality.IsTotallyRealOrCM₂ F → π.1.1 = 2 → TotallyRealAndCMFunctoriality.Tempered π
abbrev M2 (A : Type) := Matrix (Fin 2) (Fin 2) A
abbrev G2 (A : Type) [CommRing A] := GL (Fin 2) A
abbrev AdelicGLTwo₄ (K : Type) [Field K] [NumberField K] := GA K (Fin 2)
section glob
variable {K : Type} [Field K] [NumberField K]
structure IsAdelicCuspFormGLTwo (φ : AdelicGLTwo₄ K → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g
  cen : ∀ z : IdeleGroup₃ K, ∃ c : ℂ, ∀ g, φ (scA z * g) = c * φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : SymplecticTransfer.Cuspidal (Γ1 K (Fin 2)) (𝒩 K (Fin 2)) (res1 φ)
  ne : φ ≠ 0
def evI (w : InfinitePlace K) : Ad K →+* w.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) w).comp (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeles₄ K))
def IsE (e : G K ≃ₜ* AdelicGLTwo₄ K) : Prop := ∀ g,
  (∀ w : RP K, (e g).1.1 w = GeneralLinearGroup.map ((ringEquivRealOfIsReal w.2).toRingHom.comp (evI w.1)) g) ∧
  (∀ w : CP K, (e g).1.2 w = GeneralLinearGroup.map ((ringEquivComplexOfIsComplex w.2).toRingHom.comp (evI w.1)) g) ∧
  (e g).2 = GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)) g
def ipK (μ : Measure (G1 K (Fin 2))) (D : Set (G1 K (Fin 2))) (a b : AdelicGLTwo₄ K → ℂ) : ℂ := ∫ y in D, a y.1 * conj (b y.1) ∂μ
def InSameSquareIntegrableSpace (φ : AdelicGLTwo₄ K → ℂ) (π : Cusp K (Fin 2)) (μ : Measure (G1 K (Fin 2))) (D : Set (G1 K (Fin 2))) : Prop :=
  μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K _) D μ ∧ SymplecticTransfer.CuspRep (Γ1 K _) (𝒩 K _) μ D (π.1.map res1) ∧
  ∃ s : ℂ, s.re = 0 ∧ Cen π.1 s ∧ Cen (Submodule.span ℂ {φ}) s
def TranslateSpanSup₂ (φ : AdelicGLTwo₄ K → ℂ) (π : Cusp K (Fin 2)) : Submodule ℂ (AdelicGLTwo₄ K → ℂ) := Submodule.span ℂ (Set.range fun x => rt x φ) ⊔ π.1
structure Ses (φ : AdelicGLTwo₄ K → ℂ) (π : Cusp K (Fin 2)) (B : (AdelicGLTwo₄ K → ℂ) →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ) →ₗ⋆[ℂ] ℂ) : Prop where
  inv : ∀ x, ∀ a ∈ TranslateSpanSup₂ φ π, ∀ b ∈ π.1, B (rt x a) (rt x b) = B a b
  herm : ∀ a ∈ π.1, ∀ b ∈ π.1, B a b = conj (B b a)
  pos : ∀ b ∈ π.1, b ≠ 0 → 0 < (B b b).re
  cont : ∀ b ∈ π.1, Continuous fun x => B (rt x φ) b
  der : ∀ (𝕜 : Type) [RCLike 𝕜] (j : G2 𝕜 →* AdelicGLTwo₄ K) P T, Continuous j → IsGK P → IsGKModuleMap j P π.1 T → ∀ f ∈ P, ∀ X x,
    HasDerivAt (fun t : ℝ => B (rt x φ) (rt (j (matrixExpGL X t)) (T f))) (B (rt x φ) (T (lieDerivativeAlong (MonoidHom.id _) X f))) 0
  fubini₂ : ∀ (Z : Type) [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z)
    [SFinite ν] (α : Z → ℂ) (j : Z → AdelicGLTwo₄ K), Integrable α ν → Continuous j → (∀ g, ∫ z, α z * φ (g * j z) ∂ν = 0) →
    ∀ b ∈ π.1, ∫ z, α z * B (rt (j z) φ) b ∂ν = 0
end glob
section loc
variable {k : Type} [NormedField k] {ι : Type} [Fintype ι]
def Reps (b : ι → k) : Prop := (∀ i, ‖b i‖ ≤ 1) ∧ ∀ x, ‖x‖ ≤ 1 → ∃! i, ‖x - b i‖ < 1
def Unif (ϖ : kˣ) : Prop := ‖(ϖ : k)‖ < 1 ∧ ∀ x : k, ‖x‖ < 1 → ‖x‖ ≤ ‖(ϖ : k)‖
def NFix (ρ : Rp (G2 k)) (y : ρ.Y) : Prop := ∀ x : k, ‖x‖ ≤ 1 → ρ.π (n x) y = y
def UOp (ρ : Rp (G2 k)) (ϖ : kˣ) (b : ι → k) (y : ρ.Y) : ρ.Y := ∑ i, ρ.π (n (b i) * diag ϖ 1) y
def UEig (ρ : Rp (G2 k)) (ϖ : kˣ) (b : ι → k) (a : ℂ) : Prop := ∃ y, y ≠ 0 ∧ NFix ρ y ∧ UOp ρ ϖ b y = a • y
def LocB (ρ : Rp (G2 k)) : Prop := ∀ (ι : Type) [Fintype ι] (b : ι → k) ϖ a, Reps b → Unif ϖ → UEig ρ ϖ b a →
  ‖a‖ ≤ √(Fintype.card ι)
def Uni {H : Type} [Group H] (ρ : Rp H) : Prop := ∃ B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ, (∀ g a b, B (ρ.π g a) (ρ.π g b) = B a b) ∧
  (∀ a b, B a b = conj (B b a)) ∧ ∀ a, a ≠ 0 → 0 < (B a a).re
def NoFix (ρ : Rp (G2 k)) : Prop := ∀ y, (∀ x : k, ρ.π (n x) y = y) → y = 0
def PS (χ₁ χ₂ : kˣ →* ℂˣ) : Submodule ℂ (G2 k → ℂ) := Submodule.span ℂ {f | SymplecticTransfer.FSmooth f ∧ ∀ (x : k) a d g,
  f (n x * diag a d * g) = χ₁ a * χ₂ d * (√(‖(a : k)‖ / ‖(d : k)‖) : ℝ) * f g}
end loc
def Tp2 {K : Type} [Field K] [NumberField K] (π : Cusp K (Fin 2)) : Prop := TotallyRealFunctoriality.TpA π ∧ ∀ v ρ, π.IsLoc v ρ → LocB ρ
def AllRankTwoTempered (K : Type) [Field K] [NumberField K] : Prop := ∀ π : Cusp K (Fin 2), π.Unitary → Tp2 π
def IsoA : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ e : G K ≃ₜ* AdelicGLTwo₄ K, IsE e
def IsoB : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : G K ≃ₜ* AdelicGLTwo₄ K), IsE e →
  (∀ γ, e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ) ∧ (∀ v k, e (jFin v k) = finitePlaceEmbeddingGL v k) ∧
  (∀ (w : RP K) h, e (jInf w.1 (ringEquivRealOfIsReal w.2) h) = jR w h) ∧
  (∀ (w : CP K) h, e (jInf w.1 (ringEquivComplexOfIsComplex w.2) h) = jC w h) ∧ ∀ z : IdeleGroup₃ K, ∃ z', e (diag z' z') = scA z
def IsoC : Prop := IsoB → ∀ (K : Type) [Field K] [NumberField K] (e : G K ≃ₜ* AdelicGLTwo₄ K) (φ : G K → ℂ), IsE e → IsCusp φ →
  IsAdelicCuspFormGLTwo fun g => φ (e.symm g)
def Spec1 : Prop := ∀ (K : Type) [Field K] [NumberField K] (φ : AdelicGLTwo₄ K → ℂ), IsAdelicCuspFormGLTwo φ →
  ∃ π μ D, InSameSquareIntegrableSpace φ π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0
def Spec2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (φ : AdelicGLTwo₄ K → ℂ) π μ D, IsAdelicCuspFormGLTwo φ → InSameSquareIntegrableSpace φ π μ D →
  ∃ B, Ses φ π B ∧ ∀ ψ ∈ π.1, B φ ψ = ipK μ D φ ψ
def UnitaryCuspLocalComponentUnitary : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)) v ρ, π.Unitary → π.IsLoc v ρ → Uni ρ
def FinV : Prop := ∀ (K : Type) [Field K] [NumberField K] (φ : AdelicGLTwo₄ K → ℂ) (π : Cusp K (Fin 2)) B (v : Pl K), Ses φ π B →
  (∃ ψ ∈ π.fin, B φ ψ ≠ 0) → IsOpen {k | rt (finitePlaceEmbeddingGL v k) φ = φ} → ∃ (ρ : Rp (GLv (Fin 2) v)) (y : ρ.Y), π.IsLoc v ρ ∧ y ≠ 0 ∧
    ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → GLv (Fin 2) v), ∑ i, c i • rt (finitePlaceEmbeddingGL v (g i)) φ = 0 → ∑ i, c i • ρ.π (g i) y = 0
def LocF : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Pl K),
  (∀ (ι : Type) [Fintype ι] (b : ι → Fv K v), Reps b → Fintype.card ι = Ideal.absNorm v.asIdeal) ∧
  (∀ ϖ : (Fv K v)ˣ, (Unif ϖ ↔ ‖(ϖ : Fv K v)‖ = (SymplecticTransfer.qv v)⁻¹) ∧ (Unif ϖ ↔ Valued.v ϖ.val = WithZero.exp (-1 : ℤ))) ∧
  (∀ x : Fv K v, (‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers K) ∧ (‖x‖ < 1 ↔ Valued.v x < 1)) ∧
  (Finite (𝓞 K ⧸ v.asIdeal) ∧ ∀ [Fintype (𝓞 K ⧸ v.asIdeal)], Reps fun b : 𝓞 K ⧸ v.asIdeal => algebraMap (𝓞 K) (Fv K v) b.out) ∧
  ∀ k : GLv (Fin 2) v, k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ↔ ∃ k' : G2 (v.adicCompletionIntegers K),
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype k' = k
def PrincipalSeriesAtkinOperator : Prop := LocF → ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (ρ : Rp (GLv (Fin 2) v)) χ₁ χ₂ (ι : Type) [Fintype ι]
  (b : ι → Fv K v) ϖ a, SymplecticTransfer.Smooth ρ.π → AutomorphicComparison.IsSubquotientRep (PS χ₁ χ₂) ρ → Reps b → Unif ϖ → UEig ρ ϖ b a →
  a = 0 ∨ a = √(Fintype.card ι) * χ₁ ϖ ∨ a = √(Fintype.card ι) * χ₂ ϖ
def SupercuspidalHeckeU : Prop := LocF → ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (ρ : Rp (GLv (Fin 2) v)) (ι : Type) [Fintype ι]
  (b : ι → Fv K v) ϖ a, SCusp ρ → Reps b → Unif ϖ → UEig ρ ϖ b a → a = 0
def Dic : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : Cusp k (Fin 2)) (v : Pl k), TensorProductLocalParameters.TpF (AutomorphicTensorProduct.cf π two_pos) v →
  SCusp (π.loc v) ∨ ∃ (χ : Fin 2 → (Fv k v)ˣ →* ℂˣ) (t : Fin 2 → ℝ), AutomorphicComparison.IsSubquotientRep (PS (χ 0) (χ 1)) (π.loc v) ∧
    ∀ i, (t i = 0 ∨ t i = 1 / 2 ∨ t i = -1 / 2) ∧ ∀ u, ‖(χ i u : ℂ)‖ = ‖(u : Fv k v)‖ ^ t i
def NoF : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)) v ρ, π.IsLoc v ρ → NoFix ρ
def Strict : Prop := LocF → ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (ρ : Rp (GLv (Fin 2) v)) (ι : Type) [Fintype ι]
  (b : ι → Fv K v) ϖ a, Uni ρ → NoFix ρ → Reps b → Unif ϖ → UEig ρ ϖ b a → ‖a‖ < Fintype.card ι
def HeckeTFromHeckeU : Prop := LocF → ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (ρ : Rp (GLv (Fin 2) v)) (ι : Type) [Fintype ι]
  (b : ι → Fv K v) ϖ (a : ℂ) y, ρ.Good → NoFix ρ → LocB ρ → Reps b → Unif ϖ → y ≠ 0 → (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ρ.π k y = y) →
  UOp ρ ϖ b y + ρ.π (diag 1 ϖ) y = a • y → ‖a‖ ≤ 2 * √(Fintype.card ι)
def AsmT : Prop := LocF → PrincipalSeriesAtkinOperator → SupercuspidalHeckeU → Dic → NoF → Strict → UnitaryCuspLocalComponentUnitary → TotallyRealFunctoriality.SmallExponentRigidity → SupercuspidalCorrespondenceExists → C3two →
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → AllRankTwoTempered k
def Trans : Prop := (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → AllRankTwoTempered k) →
  ∀ (K : Type) [Field K] [NumberField K], IsTotallyReal K ∨ IsCMField K → AllRankTwoTempered K
def RamA (K : Type) [Field K] [NumberField K] : Prop := ∀ (φ : AdelicGLTwo₄ K → ℂ) (v : Pl K) (ι : Type) [Fintype ι] (b : ι → Fv K v) ϖ (a : ℂ),
  IsAdelicCuspFormGLTwo φ → Reps b → Unif ϖ →
  ((∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g) →
    (∀ g, ∑ i, φ (g * finitePlaceEmbeddingGL v (n (b i) * diag ϖ 1)) + φ (g * finitePlaceEmbeddingGL v (diag 1 ϖ)) = a * φ g) → ‖a‖ ≤ 2 * √(Fintype.card ι)) ∧
  (IsOpen {k | ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g} → (∀ x : Fv K v, ‖x‖ ≤ 1 → ∀ g, φ (g * finitePlaceEmbeddingGL v (n x)) = φ g) →
    (∀ g, ∑ i, φ (g * finitePlaceEmbeddingGL v (n (b i) * diag ϖ 1)) = a * φ g) → ‖a‖ ≤ √(Fintype.card ι))
def AsmF : Prop := Spec1 → Spec2 → FinV → LocF → NoF → HeckeTFromHeckeU → ∀ (K : Type) [Field K] [NumberField K], AllRankTwoTempered K → RamA K
def EndF : Prop := IsoA → IsoB → IsoC → LocF → ∀ (K : Type) [Field K] [NumberField K], RamA K → Ramanujan K ∧ RamanujanAll K
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
section
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]
abbrev LR (X : M2 𝕜) (f : G2 𝕜 → ℂ) : G2 𝕜 → ℂ := lieDerivativeAlong (MonoidHom.id _) X f
def LL (X : M2 𝕜) (f : G2 𝕜 → ℂ) (g : G2 𝕜) : ℂ := deriv (fun t : ℝ => f (matrixExpGL X t * g)) 0
def Sm2 (f : G2 𝕜 → ℂ) : Prop := ∃ F : (Fin 2 → Fin 2 → 𝕜) → ℂ,
  ContDiffOn ℝ 2 F {x | (Matrix.of x).det ≠ 0} ∧ ∀ g, f g = F g.val
def AdInv (c : ι → ℂ) (X Y : ι → M2 𝕜) : Prop := ∀ (β : M2 𝕜 →ₗ[ℝ] M2 𝕜 →ₗ[ℝ] ℂ) (g : G2 𝕜),
  ∑ i, c i * β (g.val * X i * g⁻¹.val) (g.val * Y i * g⁻¹.val) = ∑ i, c i * β (X i) (Y i)
def DD {H : Type} [Group H] (j : G2 𝕜 →* H) (c : ι → ℂ) (X Y : ι → M2 𝕜) (φ : H → ℂ) (g : H) : ℂ :=
  ∑ i, c i * lie j (X i) (lie j (Y i) φ) g
def ContDiffTwoAlong {H : Type} [Group H] (j : G2 𝕜 →* H) (φ : H → ℂ) : Prop := ∀ g, Sm2 fun h => φ (g * j h)
end
def lieAnti {H : Type} [Group H] (j : G2 ℂ →* H) (X : M2 ℂ) (φ : H → ℂ) (g : H) : ℂ := (lie j X φ g + I * lie j (I • X) φ g) / 2
def Calc : Prop := ∀ (𝕜 : Type) [RCLike 𝕜],
  (∀ (α : G2 𝕜 → ℂ) X, SmoothG α → SmoothG (LR X α) ∧ SmoothG (LL X α) ∧ Continuous α ∧ ∀ g,
    HasDerivAt (fun t : ℝ => α (matrixExpGL X t * g)) (LL X α g) 0 ∧ HasDerivAt (fun t : ℝ => α (g * matrixExpGL X t)) (LR X α g) 0) ∧
  (∀ (u : G2 𝕜 → ℂ) X Y, Sm2 u → Continuous u ∧ Continuous (LR Y u) ∧ Continuous (LR X (LR Y u)) ∧ ∀ g,
    HasDerivAt (fun t : ℝ => u (g * matrixExpGL Y t)) (LR Y u g) 0 ∧ HasDerivAt (fun t : ℝ => LR Y u (g * matrixExpGL X t)) (LR X (LR Y u) g) 0) ∧
  ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (X Y : ι → M2 𝕜) (α : G2 𝕜 → ℂ), AdInv c X Y → SmoothG α → ∀ g,
    ∑ i, c i * LR (Y i) (LR (X i) α) g = ∑ i, c i * LL (X i) (LL (Y i) α) g
def Weak : Prop := Calc → ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (c : ι → ℂ) (X Y : ι → M2 𝕜) (lam : ℂ)
  (U : Set (G2 𝕜 → ℂ)) (V : Type) (d : M2 𝕜 → V → V) (C : V → G2 𝕜 → ℂ) (f : V), AdInv c X Y →
  (∀ u ∈ U, Sm2 u ∧ ∀ g, ∑ i, c i * LR (X i) (LR (Y i) u) g = lam * u g) → (∀ f, Continuous (C f)) →
  (∀ f Z h, HasDerivAt (fun t : ℝ => C f (matrixExpGL Z (-t) * h)) (C (d Z f) h) 0) →
  (∀ [MeasurableSpace (G2 𝕜)] [BorelSpace (G2 𝕜)] (ν : Measure (G2 𝕜)) [ν.IsHaarMeasure] (α : G2 𝕜 → ℂ), Continuous α →
    HasCompactSupport α → (∀ u ∈ U, ∫ h, α h * u h ∂ν = 0) → ∫ h, α h * C f h ∂ν = 0) →
  ∑ i, c i * C (d (Y i) (d (X i) f)) 1 = lam * C f 1
def Pass : Prop := Weak → Calc → ∀ (K : Type) [Field K] [NumberField K] (φ : AdelicGLTwo₄ K → ℂ) (π : Cusp K (Fin 2)) B (𝕜 : Type) [RCLike 𝕜]
  (j : G2 𝕜 →* AdelicGLTwo₄ K) P T (ι : Type) [Fintype ι] (c : ι → ℂ) (X Y : ι → M2 𝕜) (lam : ℂ), Ses φ π B → Continuous j → IsGK P →
  IsGKModuleMap j P π.1 T → AdInv c X Y → ContDiffTwoAlong j φ → (∀ g, DD j c X Y φ g = lam * φ g) → ∀ f ∈ P,
    B φ (T (∑ i, conj (c i) • LR (Y i) (LR (X i) f))) = lam * B φ (T f)
def RealCasimirInvariantTensor : Prop := ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (X Y : ι → M2 ℝ), AdInv c X Y ∧
  (∀ (H : Type) [Group H] (j : G2 ℝ →* H) φ, casimir (lie j) φ = DD j c X Y φ) ∧
  ∀ f : G2 ℝ → ℂ, ∑ i, conj (c i) • LR (Y i) (LR (X i) f) = casimir LR f
def ComplexCasimirInvariantTensor : Prop := Calc → ∃ (ι : Type) (_ : Fintype ι) (c c' : ι → ℂ) (X Y : ι → M2 ℂ), AdInv c X Y ∧ AdInv c' X Y ∧
  (∀ (H : Type) [Group H] (j : G2 ℂ →* H) φ, ContDiffTwoAlong j φ →
    casimir (lieHol j) φ = DD j c X Y φ ∧ casimir (lieAnti j) φ = DD j c' X Y φ) ∧
  ∀ f : G2 ℂ → ℂ, SmoothG f → ∑ i, conj (c i) • LR (Y i) (LR (X i) f) = casimir (lieAnti (.id _)) f ∧
    ∑ i, conj (c' i) • LR (Y i) (LR (X i) f) = casimir (lieHol (.id _)) f
def StdR : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)) (ℓ : (AdelicGLTwo₄ K → ℂ) →ₗ⋆[ℂ] ℂ) (w : RP K),
  (∃ ψ ∈ π.fin, ℓ ψ ≠ 0) → ∃ (β : SymplecticTransfer.Blocks 2) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (T : _),
    (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧ HasRealParameter (jR w) π.1 (Finset.univ.val.map a) ∧ IsGK (realStandardModule β a ε) ∧
    IsGKModuleMap (jR w) (realStandardModule β a ε) π.1 T ∧ ∃ f ∈ realStandardModule β a ε, ℓ (T f) ≠ 0
abbrev stdC (a : Fin 2 → ℤ × ℂ) : Submodule ℂ (G2 ℂ → ℂ) := Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)
def StdC : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)) (ℓ : (AdelicGLTwo₄ K → ℂ) →ₗ⋆[ℂ] ℂ) (w : CP K),
  (∃ ψ ∈ π.fin, ℓ ψ ≠ 0) → ∃ (a : Fin 2 → ℤ × ℂ) (T : _), HasComplexParameter (jC w) π.1 (Finset.univ.val.map a) ∧ IsGK (stdC a) ∧
    IsGKModuleMap (jC w) (stdC a) π.1 T ∧ ∃ f ∈ stdC a, ℓ (T f) ≠ 0
def AlgR : Prop := ∀ (β : SymplecticTransfer.Blocks 2) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ), (∀ i, Fintype.card (β.B i) = (a i).1.dim) →
  (∀ i, (a i).2 = 0) → ∃ μ : ℝ, (∀ f ∈ realStandardModule β a ε, casimir LR f = (μ : ℂ) • f) ∧ ∀ (ℓ : (G2 ℝ → ℂ) →ₗ[ℂ] ℂ) (m : ℤ),
    (∃ f ∈ realStandardModule β a ε, ℓ f ≠ 0) → (∀ f ∈ realStandardModule β a ε, ∀ θ : ℝ, ℓ (rt (matrixExpGL !![0, 1; -1, 0] θ) f) = exp (m * θ * I) * ℓ f) →
    1 / 4 ≤ μ ∨ ∃ k : ℤ, 2 ≤ k ∧ k ≤ |m| ∧ Even (m - k) ∧ μ = k / 2 * (1 - k / 2)
def AlgC : Prop := Calc → ∀ (a : Fin 2 → ℤ × ℂ), ∀ f ∈ stdC a,
  casimir (lieHol (.id _)) f = (1 / 4 - (((a 0).2 - (a 1).2 + ((a 0).1 - (a 1).1 : ℤ) / 2) / 2) ^ 2 : ℂ) • f ∧
  casimir (lieAnti (.id _)) f = (1 / 4 - (((a 0).2 - (a 1).2 - ((a 0).1 - (a 1).1 : ℤ) / 2) / 2) ^ 2 : ℂ) • f
def AlgK : Prop := ∀ (a : Fin 2 → ℤ × ℂ), (∀ f ∈ stdC a, rt (-1 : G2 ℂ) f = ((-1 : ℂ) ^ ((a 0).1 - (a 1).1)) • f) ∧
  ∀ ℓ : (G2 ℂ → ℂ) →ₗ[ℂ] ℂ, (∃ f ∈ stdC a, ℓ f ≠ 0) →
    (∀ κ : G2 ℂ, κ.val ∈ specialUnitaryGroup (Fin 2) ℂ → ∀ f ∈ stdC a, ℓ (rt κ f) = ℓ f) → (a 0).1 = (a 1).1
def SelbergRealAdelic (K : Type) [Field K] [NumberField K] : Prop := ∀ (φ : AdelicGLTwo₄ K → ℂ) (w : RP K) (m : ℤ) (lam : ℂ), IsAdelicCuspFormGLTwo φ → ContDiffTwoAlong (jR w) φ →
  (∀ (θ : ℝ) g, φ (g * jR w (ex !![0, 1; -1, 0] θ)) = exp (m * θ * I) * φ g) → (∀ g, casimir (lie (jR w)) φ g = lam * φ g) →
  (∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x) ∨ ∃ k : ℤ, 2 ≤ k ∧ k ≤ |m| ∧ Even (m - k) ∧ lam = k / 2 * (1 - k / 2)
def SelbergComplexAdelic (K : Type) [Field K] [NumberField K] : Prop := ∀ (φ : AdelicGLTwo₄ K → ℂ) (w : CP K), IsAdelicCuspFormGLTwo φ → ContDiffTwoAlong (jC w) φ →
  ∃ (k : ℤ) (t : ℝ), (∀ g, φ (g * jC w (-1 : G2 ℂ)) = (-1) ^ k * φ g) ∧
    ((∀ κ : G2 ℂ, κ.val ∈ specialUnitaryGroup (Fin 2) ℂ → ∀ g, φ (g * jC w κ) = φ g) → k = 0) ∧
    ∀ p q lam : ℂ, (∀ g, p * casimir (lieHol (jC w)) φ g + q * casimir (lieAnti (jC w)) φ g = lam * φ g) →
      lam = p * (1 / 4 - ((k / 2 + t * I) / 2) ^ 2) + q * (1 / 4 - ((-k / 2 + t * I) / 2) ^ 2)
def AsmR : Prop := Spec1 → Spec2 → Calc → Weak → Pass → RealCasimirInvariantTensor → StdR → AlgR →
  ∀ (K : Type) [Field K] [NumberField K], AllRankTwoTempered K → SelbergRealAdelic K
def AsmC : Prop := Spec1 → Spec2 → Calc → Weak → Pass → ComplexCasimirInvariantTensor → StdC → AlgC → AlgK →
  ∀ (K : Type) [Field K] [NumberField K], AllRankTwoTempered K → SelbergComplexAdelic K
def SelbergOfAdelicSelberg : Prop := IsoA → IsoB → IsoC → ∀ (K : Type) [Field K] [NumberField K],
  (SelbergRealAdelic K → SelbergReal K) ∧ (SelbergComplexAdelic K → SelbergComplex K)
end GT
end
end
section
open Matrix Complex
open scoped ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT.ComplexLieAlgebraAction
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicRepresentationsGL.Loc
variable {f : G2 ℂ → ℂ} {F : (Fin 2 → Fin 2 → ℂ) → ℂ}
abbrev E2 := Fin 2 → Fin 2 → ℂ
def Lm (A : M2 ℂ) : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
  { toFun := fun x a b => ∑ c, A a c * x c b
    map_add' := fun x y => by ext a b; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun r x => by ext a b; simp [mul_left_comm] }
theorem Lm_ap (A : M2 ℂ) (x : E2) (a b) : Lm A x a b = ∑ c, A a c * x c b := rfl
theorem Lm_comm (X Y : M2 ℂ) (x : E2) : Lm (Y * X - X * Y) x = Lm Y (Lm X x) - Lm X (Lm Y x) := by
  ext a b
  simp only [Lm_ap, Pi.sub_apply, Matrix.sub_apply, mul_apply, Fin.sum_univ_two]
  ring
theorem ent_left (g : G2 ℂ) (X : M2 ℂ) : HasDerivAt (fun t => ent (matrixExpGL X t * g)) (Lm X (ent g)) 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  simp only [ent, Units.val_mul, mul_apply, Lm_ap]
  exact HasDerivAt.fun_sum fun c _ => by simpa [expG_zero] using (exp_deriv X 0 a c).mul_const (g.val c b)
theorem at_ (h : ContDiffOn ℝ ∞ F (InvertibleMatrixSet ℂ (Fin 2))) (g : G2 ℂ) : ContDiffAt ℝ ∞ F (ent g) :=
  h.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem g))
theorem leftLieDeriv_eq_fderiv (h : ContDiffOn ℝ ∞ F (InvertibleMatrixSet ℂ (Fin 2))) (e : ∀ g, f g = F (ent g)) (X : M2 ℂ) (g : G2 ℂ) :
    LL X f g = fderiv ℝ F (ent g) (Lm X (ent g)) := by
  have : HasDerivAt (fun t : ℝ => f (matrixExpGL X t * g)) (fderiv ℝ F (ent g) (Lm X (ent g))) 0 := by
    simp only [e]
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (((at_ h g).differentiableAt (by simp)).hasFDerivAt)
      (ent_left g X) (by simp [expG_zero])
  exact this.deriv
theorem contDiffOn_fderiv_leftMul (h : ContDiffOn ℝ ∞ F (InvertibleMatrixSet ℂ (Fin 2))) (X : M2 ℂ) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x (Lm X x)) (InvertibleMatrixSet ℂ (Fin 2)) :=
  (h.fderiv_of_isOpen isOpen_invertibleMatrixSet (m := ∞) (by simp)).clm_apply (Lm X).contDiff.contDiffOn
theorem fd2 (h : ContDiffOn ℝ ∞ F (InvertibleMatrixSet ℂ (Fin 2))) (L : E2 →L[ℝ] E2) (g : G2 ℂ) (v) :
    fderiv ℝ (fun x => fderiv ℝ F x (L x)) (ent g) v =
      fderiv ℝ (fderiv ℝ F) (ent g) v (L (ent g)) + fderiv ℝ F (ent g) (L v) := by
  rw [fderiv_clm_apply (((at_ h g).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp))
    L.differentiableAt, L.fderiv]
  simp [add_comm]
theorem ll2 (h : ContDiffOn ℝ ∞ F (InvertibleMatrixSet ℂ (Fin 2))) (e : ∀ g, f g = F (ent g)) (X Y : M2 ℂ) (g : G2 ℂ) :
    LL X (LL Y f) g = fderiv ℝ (fderiv ℝ F) (ent g) (Lm X (ent g)) (Lm Y (ent g)) +
      fderiv ℝ F (ent g) (Lm Y (Lm X (ent g))) := by
  rw [leftLieDeriv_eq_fderiv (contDiffOn_fderiv_leftMul h Y) (fun g => leftLieDeriv_eq_fderiv h e Y g) X g, fd2 h]
theorem leftDeriv_commutator (hf : SmoothG f) (X Y : M2 ℂ) (g : G2 ℂ) :
    LL X (LL Y f) g = LL Y (LL X f) g + LL (Y * X - X * Y) f g := by
  obtain ⟨F, h, e⟩ := hf
  have e : ∀ g, f g = F (ent g) := e
  rw [ll2 h e, ll2 h e, leftLieDeriv_eq_fderiv h e (Y * X - X * Y), Lm_comm, map_sub,
    ((at_ h g).isSymmSndFDerivAt (by simp; skip)).eq (Lm X (ent g)) (Lm Y (ent g))]
  ring
end GT.ComplexLieAlgebraAction
end
end
section
open Matrix Complex
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace GT.ComplexLieAlgebraAction
open AutomorphicRepresentationsGL hiding IsCusp
def CartanMatrixH : M2 ℂ := !![1, 0; 0, -1]
def RaisingMatrixE : M2 ℂ := !![0, 1; 0, 0]
def Fm : M2 ℂ := !![0, 0; 1, 0]
abbrev CasimirIndex := Fin 3 × Fin 2 × Fin 2
def SlTwoBasis : Fin 3 → M2 ℂ := ![CartanMatrixH, RaisingMatrixE, Fm]
def Qq : Fin 3 → M2 ℂ := ![CartanMatrixH, Fm, RaisingMatrixE]
def ww : Fin 3 → ℂ := ![-1 / 4, -1 / 2, -1 / 2]
def im : Fin 2 → ℂ := ![1, I]
def em (ε : ℂ) : Fin 2 → ℂ := ![1, ε]
def cc (ε : ℂ) (i : CasimirIndex) : ℂ := ww i.1 * em ε i.2.1 * em ε i.2.2 / 4
def XX (i : CasimirIndex) : M2 ℂ := im i.2.2 • Qq i.1
def CasimirSecondVector (i : CasimirIndex) : M2 ℂ := im i.2.1 • SlTwoBasis i.1
theorem bil (B : M2 ℂ →ₗ[ℂ] M2 ℂ →ₗ[ℂ] ℂ) (x y : M2 ℂ) : B x y =
    ∑ a, ∑ b, ∑ c, ∑ d, x a b * y c d * B (single a b 1) (single c d 1) := by
  have e (x : M2 ℂ) : x = ∑ a, ∑ b, x a b • single a b (1 : ℂ) := by
    simpa using matrix_eq_sum_single x
  conv_lhs => rw [e x, e y]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Fin.sum_univ_two, map_add, LinearMap.add_apply]
  ring
theorem casimir_bilinear_left_eq_right (B : M2 ℂ →ₗ[ℂ] M2 ℂ →ₗ[ℂ] ℂ) (g : M2 ℂ) :
    B (g * CartanMatrixH) (g * CartanMatrixH) / 4 + (B (g * Fm) (g * RaisingMatrixE) + B (g * RaisingMatrixE) (g * Fm)) / 2 =
    B (CartanMatrixH * g) (CartanMatrixH * g) / 4 + (B (Fm * g) (RaisingMatrixE * g) + B (RaisingMatrixE * g) (Fm * g)) / 2 := by
  simp only [bil B (_ * _)]
  simp [Fin.sum_univ_two, mul_apply, CartanMatrixH, RaisingMatrixE, Fm]
  ring
variable (β : M2 ℂ →ₗ[ℝ] M2 ℂ →ₗ[ℝ] ℂ)
def bt (U V : M2 ℂ) : ℂ := (β U V - I * β U (I • V) - I * β (I • U) V - β (I • U) (I • V)) / 4
theorem dec (z : ℂ) (U : M2 ℂ) : z • U = z.re • U + z.im • (I • U) := by
  ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, real_smul]
  conv_lhs => rw [← re_add_im z]
  ring
theorem dec' (z : ℂ) (U : M2 ℂ) : I • z • U = z.re • (I • U) + (-z.im) • U := by
  ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, real_smul]
  conv_lhs => rw [← re_add_im z]
  push_cast
  linear_combination (z.im : ℂ) * U a b * I_sq
theorem complexifiedForm_smul_left (z : ℂ) (U V : M2 ℂ) : bt β (z • U) V = z * bt β U V := by
  simp only [bt, dec' z U]
  rw [dec z U]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, real_smul]
  conv_rhs => rw [← re_add_im z]
  push_cast
  linear_combination (z.im : ℂ) * (β U (I • V) + β (I • U) V) / 4 * I_sq
theorem bt_smul_right (z : ℂ) (U V : M2 ℂ) : bt β U (z • V) = z * bt β U V := by
  simp only [bt, dec' z V]
  rw [dec z V]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, real_smul]
  conv_rhs => rw [← re_add_im z]
  push_cast
  linear_combination (z.im : ℂ) * (β U (I • V) + β (I • U) V) / 4 * I_sq
def bC : M2 ℂ →ₗ[ℂ] M2 ℂ →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (bt β)
  (fun a b c => by simp only [bt, smul_add, map_add, LinearMap.add_apply]; ring)
  (fun z a b => complexifiedForm_smul_left β z a b)
  (fun a b c => by simp only [bt, smul_add, map_add, LinearMap.add_apply]; ring)
  (fun z a b => bt_smul_right β z a b)
theorem bC_apply_eq_bt (U V : M2 ℂ) : bC β U V = bt β U V := rfl
def TT (ε : ℂ) (φ : M2 ℂ → M2 ℂ → ℂ) (U V : M2 ℂ) : ℂ :=
  (φ U V + ε * φ U (I • V) + ε * φ (I • U) V + ε ^ 2 * φ (I • U) (I • V)) / 4
theorem sum_cc (ε : ℂ) (φ : M2 ℂ → M2 ℂ → ℂ) : ∑ i, cc ε i * φ (XX i) (CasimirSecondVector i) =
    -(TT ε φ CartanMatrixH CartanMatrixH / 4 + (TT ε φ Fm RaisingMatrixE + TT ε φ RaisingMatrixE Fm) / 2) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, cc, XX, CasimirSecondVector, SlTwoBasis, Qq, ww, im, em, TT]
  ring
theorem adInv : AdInv (cc (-I)) XX CasimirSecondVector := fun β g => by
  have k := casimir_bilinear_left_eq_right ((bC β).compl₁₂ (LinearMap.mulRight ℂ g⁻¹.val) (LinearMap.mulRight ℂ g⁻¹.val)) g.val
  have gi : g.val * g⁻¹.val = 1 := by simp
  simp only [LinearMap.compl₁₂_apply, LinearMap.mulRight_apply, bC_apply_eq_bt, Matrix.mul_assoc, gi, Matrix.mul_one] at k
  have e1 : ∀ U V, TT (-I) (fun U V => β (g.val * (U * g⁻¹.val)) (g.val * (V * g⁻¹.val))) U V =
      bt β (g.val * (U * g⁻¹.val)) (g.val * (V * g⁻¹.val)) := fun U V => by
    simp only [TT, bt, Matrix.smul_mul, Matrix.mul_smul, neg_sq, I_sq]
    ring
  have e2 : ∀ U V, TT (-I) (fun U V => β U V) U V = bt β U V := fun U V => by
    simp only [TT, bt, neg_sq, I_sq]
    ring
  simp only [Matrix.mul_assoc]
  rw [sum_cc (-I) fun U V => β (g.val * (U * g⁻¹.val)) (g.val * (V * g⁻¹.val)), sum_cc (-I) fun U V => β U V]
  simp only [e1, e2]
  rw [k]
theorem adInv_conj {ι : Type} [Fintype ι] {c : ι → ℂ} {X Y : ι → M2 ℂ} (h : AdInv c X Y) :
    AdInv (fun i => conj (c i)) X Y := fun β g => by
  have := congrArg conj (h (β.compr₂ (conjAe.toLinearMap)) g)
  simpa using this
theorem cc_conj (i : CasimirIndex) : conj (cc (-I) i) = cc I i := by
  obtain ⟨p, s, t⟩ := i
  fin_cases p <;> fin_cases s <;> fin_cases t <;> simp [cc, ww, em, map_ofNat]
theorem adInv' : AdInv (cc I) XX CasimirSecondVector := by
  have := adInv_conj adInv
  simpa only [cc_conj] using this
end GT.ComplexLieAlgebraAction
end
end
section
open Matrix Complex
open scoped ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace GT.ComplexLieAlgebraAction
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.C
variable {f : G2 ℂ → ℂ} {l m : ℂ}
def dd (ε : ℂ) (D : M2 ℂ → (G2 ℂ → ℂ) → G2 ℂ → ℂ) (X : M2 ℂ) (u : G2 ℂ → ℂ) (g : G2 ℂ) : ℂ :=
  (D X u g + ε * D (I • X) u g) / 2
structure Lin (D : M2 ℂ → (G2 ℂ → ℂ) → G2 ℂ → ℂ) : Prop where
  sm : ∀ X u, SmoothG u → SmoothG (D X u)
  lin : ∀ X (u v : G2 ℂ → ℂ) (e : ℂ), SmoothG u → SmoothG v → ∀ g,
    D X (fun g => (u g + e * v g) / 2) g = (D X u g + e * D X v g) / 2
theorem linR (hC : Calc) : Lin (LR (𝕜 := ℂ)) :=
  ⟨fun X u h => ((hC ℂ).1 u X h).1, fun X u v e hu hv g =>
    (((((hC ℂ).1 u X hu).2.2.2 g).2.fun_add ((((hC ℂ).1 v X hv).2.2.2 g).2.const_mul e)).div_const 2).deriv⟩
theorem linL (hC : Calc) : Lin (LL (𝕜 := ℂ)) :=
  ⟨fun X u h => ((hC ℂ).1 u X h).2.1, fun X u v e hu hv g =>
    (((((hC ℂ).1 u X hu).2.2.2 g).1.fun_add ((((hC ℂ).1 v X hv).2.2.2 g).1.const_mul e)).div_const 2).deriv⟩
theorem leftDeriv_smul (hC : Calc) (hf : SmoothG f) (c : ℂ) (X : M2 ℂ) (g) : LL X (c • f) g = c * LL X f g :=
  ((((hC ℂ).1 f X hf).2.2.2 g).1.const_mul c).deriv
theorem dd2 {ε : ℂ} {D} (hD : Lin D) (hf : SmoothG f) (A B : M2 ℂ) (g) : dd ε D A (dd ε D B f) g =
    (D A (D B f) g + ε * D A (D (I • B) f) g + ε * D (I • A) (D B f) g + ε ^ 2 * D (I • A) (D (I • B) f) g) / 4 := by
  have k (X) : D X (dd ε D B f) g = (D X (D B f) g + ε * D X (D (I • B) f) g) / 2 :=
    hD.lin X _ _ ε (hD.sm _ _ hf) (hD.sm _ _ hf) g
  show (D A (dd ε D B f) g + ε * D (I • A) (dd ε D B f) g) / 2 = _
  rw [k, k]
  ring
theorem r2l (hC : Calc) {ε : ℂ} (hA : AdInv (cc ε) XX CasimirSecondVector) (hf : SmoothG f) (g : G2 ℂ) :
    casimir (dd ε LR) f g = -(dd ε LL CartanMatrixH (dd ε LL CartanMatrixH f) g / 4 +
      (dd ε LL Fm (dd ε LL RaisingMatrixE f) g + dd ε LL RaisingMatrixE (dd ε LL Fm f) g) / 2) := by
  have k := (hC ℂ).2.2 CasimirIndex (cc ε) XX CasimirSecondVector f hA hf g
  rw [sum_cc ε (fun X Y => LR Y (LR X f) g), sum_cc ε (fun X Y => LL X (LL Y f) g)] at k
  have tR : ∀ A B, TT ε (fun X Y => LR Y (LR X f) g) B A = dd ε LR A (dd ε LR B f) g := fun A B => by
    rw [dd2 (linR hC) hf]; simp only [TT]; ring
  have tL : ∀ A B, TT ε (fun X Y => LL X (LL Y f) g) A B = dd ε LL A (dd ε LL B f) g := fun A B => by
    rw [dd2 (linL hC) hf]; simp only [TT]
  simp only [tR, tL] at k
  have e : casimir (dd ε LR) f g = -(dd ε LR CartanMatrixH (dd ε LR CartanMatrixH f) g / 4 +
      (dd ε LR RaisingMatrixE (dd ε LR Fm f) g + dd ε LR Fm (dd ε LR RaisingMatrixE f) g) / 2) := rfl
  rw [e]
  linear_combination k
def IsPrincipalSeriesTypeVector (l m : ℂ) (f : G2 ℂ → ℂ) : Prop := SmoothG f ∧ (∀ (z : ℂ) (t : ℝ) g, f (matrixExpGL (single 0 1 z) t * g) = f g) ∧
  ∀ (z : ℂ) (t : ℝ) g, f (matrixExpGL (diagonal ![z, -z]) t * g) = Complex.exp (t * (z.re * l + z.im * m)) * f g
theorem IsPrincipalSeriesTypeVector.E (h : IsPrincipalSeriesTypeVector l m f) (z : ℂ) : LL (single 0 1 z) f = 0 := funext fun g => by
  simp only [LL, h.2.1]; simp
theorem IsPrincipalSeriesTypeVector.H (h : IsPrincipalSeriesTypeVector l m f) (z : ℂ) : LL (diagonal ![z, -z]) f = (z.re * l + z.im * m) • f := funext fun g => by
  simp only [LL, h.2.2]
  have b (c : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t * c) * f g) (c * f g) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp).mul_const (f g)
  exact (b _).deriv
theorem leftLieDeriv_zero (X : M2 ℂ) (g : G2 ℂ) : LL X (0 : G2 ℂ → ℂ) g = 0 := by simp [LL]
theorem IsPrincipalSeriesTypeVector.key (h : IsPrincipalSeriesTypeVector l m f) (z w : ℂ) (g : G2 ℂ) : LL (single 0 1 z) (LL (w • Fm) f) g =
    ((-(z * w)).re * l + (-(z * w)).im * m) * f g := by
  have b : (w • Fm) * single 0 1 z - single 0 1 z * (w • Fm) = diagonal ![-(z * w), - -(z * w)] := by
    ext i j; simp only [Matrix.sub_apply, mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Fm, mul_comm]
  rw [leftDeriv_commutator h.1, h.E, leftLieDeriv_zero, b, h.H]
  simp
theorem left_casimir_eigenvalue (hC : Calc) (h : IsPrincipalSeriesTypeVector l m f) {ε : ℂ} (hε : ε ^ 2 = -1) (g : G2 ℂ) :
    -(dd ε LL CartanMatrixH (dd ε LL CartanMatrixH f) g / 4 + (dd ε LL Fm (dd ε LL RaisingMatrixE f) g + dd ε LL RaisingMatrixE (dd ε LL Fm f) g) / 2) =
    (((l + ε * m) / 2) / 2 - ((l + ε * m) / 2) ^ 2 / 4) * f g := by
  have eE : RaisingMatrixE = single 0 1 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [RaisingMatrixE]
  have eI : I • RaisingMatrixE = single 0 1 I := by ext i j; fin_cases i <;> fin_cases j <;> simp [RaisingMatrixE]
  have eH : CartanMatrixH = diagonal ![1, -1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [CartanMatrixH]
  have eJ : I • CartanMatrixH = diagonal ![I, -I] := by ext i j; fin_cases i <;> fin_cases j <;> simp [CartanMatrixH]
  have h1 : dd ε LL CartanMatrixH f = ((l + ε * m) / 2) • f := funext fun g => by
    simp only [dd, eJ]; rw [eH, h.H, h.H]; simp; ring
  have h2 : dd ε LL RaisingMatrixE f = 0 := funext fun g => by
    simp only [dd, eI]; rw [eE, h.E, h.E]; simp
  have h3 : dd ε LL CartanMatrixH (((l + ε * m) / 2) • f) g = ((l + ε * m) / 2) ^ 2 * f g := by
    simp only [dd, leftDeriv_smul hC h.1]
    have := congrFun h1 g
    simp only [dd, Pi.smul_apply, smul_eq_mul] at this
    linear_combination ((l + ε * m) / 2) * this
  have h4 : dd ε LL Fm 0 g = 0 := by simp [dd, leftLieDeriv_zero]
  have k1 := h.key 1 1 g
  have k2 := h.key 1 I g
  have k3 := h.key I 1 g
  have k4 := h.key I I g
  simp only [one_smul, ← eE, ← eI] at k1 k2 k3 k4
  have h5 : dd ε LL RaisingMatrixE (dd ε LL Fm f) g = -((l + ε * m) / 2) * f g := by
    rw [dd2 (linL hC) h.1, k1, k2, k3, k4, hε]
    simp
    ring
  rw [h1, h2, h3, h4, h5]
  ring
end GT.ComplexLieAlgebraAction
end
end
section
open Matrix Complex
open scoped ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace GT.ComplexLieAlgebraAction
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.C
variable {f : G2 ℂ → ℂ}
theorem pw (x : ℝ) (u : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ u = Complex.exp (x * u) := by
  simp [Complex.cpow_def_of_ne_zero, ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos x).le]
theorem chC_exp (k : ℤ) (u w : ℂ) : chC k u (Complex.exp w) = Complex.exp (k * (w.im * I) + w.re * (2 * u)) := by
  have e : Complex.exp w / ((Real.exp w.re : ℝ) : ℂ) = Complex.exp (w.im * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_sub]
    congr 1
    linear_combination -(re_add_im w)
  rw [chC, Complex.norm_exp, e, pw, ← Complex.exp_int_mul, Complex.exp_add]
theorem Lf_of_mem_prin_chC (a : Fin 2 → ℤ × ℂ) (h : f ∈ principalSeriesKFinite fun i => chC (a i).1 (a i).2) :
    IsPrincipalSeriesTypeVector (2 * ((a 0).2 - (a 1).2 + 1)) (I * ((a 0).1 - (a 1).1 : ℤ)) f := by
  refine ⟨h.1, fun z t g => ?_, fun z t g => ?_⟩
  · rw [h.2.2 _ g (fun i j hij => by
      have : i = 1 ∧ j = 0 := by have : j < i := hij; omega
      obtain ⟨rfl, rfl⟩ := this
      simp [exp_n (show (0 : Fin 2) ≠ 1 by simp)])]
    simp [exp_n (show (0 : Fin 2) ≠ 1 by simp), Fin.prod_univ_two, chC]
  · rw [h.2.2 _ g (fun i j hij => by
      have : i = 1 ∧ j = 0 := by have : j < i := hij; omega
      obtain ⟨rfl, rfl⟩ := this
      simp [expG_diagonal_val])]
    have n (w : ℂ) (c : ℂ) : ((‖Complex.exp w‖ : ℝ) : ℂ) ^ c = Complex.exp (w.re * c) := by
      rw [Complex.norm_exp, pw]
    simp only [expG_diagonal_val, ← Complex.exp_eq_exp_ℂ, Fin.prod_univ_two, diagonal_apply_eq, chC_exp, n, ← Complex.exp_add]
    congr 2
    simp [rhoB]
    ring
theorem Lf_of_mem_stdC (a : Fin 2 → ℤ × ℂ) (h : f ∈ stdC a) :
    IsPrincipalSeriesTypeVector (2 * ((a 0).2 - (a 1).2 + 1)) (I * ((a 0).1 - (a 1).1 : ℤ)) f := by
  induction h using Submodule.span_induction with
  | mem x h => exact Lf_of_mem_prin_chC a h
  | zero => exact ⟨smoothG_const 0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    exact ⟨smoothG_add₂ hx.1 hy.1, fun z t g => by simp [hx.2.1, hy.2.1],
      fun z t g => by simp only [Pi.add_apply, hx.2.2, hy.2.2, mul_add]⟩
  | smul c x _ hx =>
    exact ⟨smoothG_smul c hx.1, fun z t g => by simp [hx.2.1],
      fun z t g => by simp only [Pi.smul_apply, hx.2.2, smul_eq_mul]; ring⟩
theorem hol_eq : lieHol (.id (G2 ℂ)) = dd (-I) LR := by
  funext X φ g
  show (LR X φ g - I * LR (I • X) φ g) / 2 = _
  simp only [dd]; ring
theorem anti_eq : lieAnti (.id (G2 ℂ)) = dd I LR := rfl
end GT.ComplexLieAlgebraAction
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open ComplexLieAlgebraAction
theorem algC : AlgC := fun hC a f hf => by
  have h := Lf_of_mem_stdC a hf
  refine ⟨funext fun g => ?_, funext fun g => ?_⟩
  · rw [hol_eq, r2l hC adInv h.1, left_casimir_eigenvalue hC h (by simp)]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    have e : -I * (I * (((a 0).1 : ℂ) - (a 1).1)) = ((a 0).1 : ℂ) - (a 1).1 := by
      linear_combination (-(((a 0).1 : ℂ) - (a 1).1)) * I_sq
    push_cast
    rw [e]
    ring
  · rw [anti_eq, r2l hC adInv' h.1, left_casimir_eigenvalue hC h (by simp)]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    have e : I * (I * (((a 0).1 : ℂ) - (a 1).1)) = -(((a 0).1 : ℂ) - (a 1).1) := by
      linear_combination (((a 0).1 : ℂ) - (a 1).1) * I_sq
    push_cast
    rw [e]
    ring
end GT
end
end
section
open MeasureTheory
noncomputable section
namespace GT.RealLieAlgebraWeight
theorem ev_top {X : Type} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] (φ : Module.Dual ℂ W) :
    φ ∈ Submodule.span ℂ (Set.range fun x : X => ((LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ) ∘ₗ W.subtype)) := by
  set D := Submodule.span ℂ (Set.range fun x : X => ((LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ) ∘ₗ W.subtype))
  have h : D.dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun w hw => by
    refine Subtype.ext (funext fun x => ?_)
    exact (Submodule.mem_dualCoannihilator _).1 hw _ (Submodule.subset_span ⟨x, rfl⟩)
  have e := Subspace.dualCoannihilator_dualAnnihilator_eq (W := D)
  rw [h] at e
  rw [← e]
  simp
theorem avg {X Z : Type} [MeasurableSpace Z] (μ : Measure Z) (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W]
    (u : Z → X → ℂ) (hu : ∀ z, u z ∈ W) (hi : ∀ x, Integrable (fun z => u z x) μ) :
    ∃ w ∈ W, (∀ x, w x = ∫ z, u z x ∂μ) ∧ ∀ ℓ : (X → ℂ) →ₗ[ℂ] ℂ, ℓ w = ∫ z, ℓ (u z) ∂μ := by
  have g : ∀ φ : Module.Dual ℂ W, Integrable (fun z => φ ⟨u z, hu z⟩) μ := fun φ => by
    induction ev_top W φ using Submodule.span_induction with
    | mem _ h => obtain ⟨x, rfl⟩ := h; exact hi x
    | zero => simp
    | add a b _ _ x y => exact x.add y
    | smul c a _ x => exact x.const_mul c
  let I : Module.Dual ℂ (Module.Dual ℂ W) :=
    { toFun := fun φ => ∫ z, φ ⟨u z, hu z⟩ ∂μ
      map_add' := fun a b => integral_add (g a) (g b)
      map_smul' := fun c a => integral_const_mul c _ }
  let w := (Module.evalEquiv ℂ W).symm I
  have e (φ : Module.Dual ℂ W) : φ w = ∫ z, φ ⟨u z, hu z⟩ ∂μ := by
    have := (Module.evalEquiv ℂ W).apply_symm_apply I
    exact (congrArg (· φ) this)
  exact ⟨w, w.2, fun x => e ((LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ) ∘ₗ W.subtype), fun ℓ => e (ℓ ∘ₗ W.subtype)⟩
end GT.RealLieAlgebraWeight
end
end
section
open MeasureTheory Matrix Complex
noncomputable section
namespace GT.RealLieAlgebraWeight
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open SymplecticTransfer (rt)
theorem inv_mem_specialUnitaryGroup {κ : G2 ℂ} (h : κ.val ∈ specialUnitaryGroup (Fin 2) ℂ) :
    (κ⁻¹).val ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff] at h ⊢
  have h1 : κ.val * star κ.val = 1 := mem_unitaryGroup_iff.1 h.1
  have e : (κ⁻¹).val = star κ.val := by
    calc (κ⁻¹).val = (κ⁻¹).val * (κ.val * star κ.val) := by rw [h1, mul_one]
      _ = star κ.val := by rw [← mul_assoc, ← Units.val_mul]; simp
  rw [e]
  exact ⟨mem_unitaryGroup_iff.2 (by rw [star_star]; exact mem_unitaryGroup_iff'.1 h.1), by rw [star_eq_conjTranspose, det_conjTranspose, h.2, star_one]⟩
def SU : Subgroup (G2 ℂ) where
  carrier := {κ | κ.val ∈ specialUnitaryGroup (Fin 2) ℂ}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul]; exact mul_mem ha hb
  one_mem' := by simp only [Set.mem_ofPred_eq, Units.val_one]; exact one_mem _
  inv_mem' := inv_mem_specialUnitaryGroup
theorem mem_specialUnitarySubgroup_iff {κ : G2 ℂ} : κ ∈ SU ↔ κ.val ∈ specialUnitaryGroup (Fin 2) ℂ := Iff.rfl
theorem SU_subset_KU : (SU : Set (G2 ℂ)) ⊆ UnitaryMaximalCompact ℂ (Fin 2) := fun κ h =>
  Subgroup.subset_closure (mem_unitaryGroup_iff'.1 ((mem_specialUnitaryGroup_iff.1 h).1))
theorem isClosed_SU : IsClosed (SU : Set (G2 ℂ)) := by
  have : (SU : Set (G2 ℂ)) = {κ | κ.val * κ.valᴴ = 1} ∩ {κ | κ.val.det = 1} := by
    ext κ
    exact mem_specialUnitaryGroup_iff.trans (and_congr_left fun _ => mem_unitaryGroup_iff)
  rw [this]
  have c : Continuous fun κ : G2 ℂ => κ.val := Units.continuous_val
  have c2 : Continuous fun κ : G2 ℂ => κ.val * κ.valᴴ := c.matrix_mul c.matrix_conjTranspose
  exact (isClosed_eq c2 continuous_const).inter
    (isClosed_eq c.matrix_det continuous_const)
theorem isCompact_SU₂ : IsCompact (SU : Set (G2 ℂ)) := Loc.isCompact_unitaryMaximalCompact.of_isClosed_subset isClosed_SU SU_subset_KU
theorem iwasawa_SU_blockTriangular (g : G2 ℂ) : ∃ κ ∈ SU, (g * κ).val.BlockTriangular id := by
  obtain ⟨k, hk, hb⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_exists_unitary_mul_upperTriangular g
  have hu : k.val ∈ unitaryGroup (Fin 2) ℂ := mem_unitaryGroup_iff.2 hk
  set d := k.val.det with hd
  have dd : d * star d = 1 := by
    have := congrArg det hk
    rwa [det_mul, det_conjTranspose, det_one] at this
  have dd' : star d * d = 1 := by rw [mul_comm]; exact dd
  let D : G2 ℂ := diag ⟨star d, d, dd', dd⟩ 1
  have Dv : D.val = !![star d, 0; 0, 1] := rfl
  have Du : D.val ∈ unitaryGroup (Fin 2) ℂ := mem_unitaryGroup_iff.2 (by
    rw [Dv]; ext i j; fin_cases i <;> fin_cases j <;> simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]; exact dd')
  refine ⟨k * D, mem_specialUnitarySubgroup_iff.2 (mem_specialUnitaryGroup_iff.2 ⟨mul_mem hu Du, ?_⟩), ?_⟩
  · rw [Units.val_mul, det_mul, Dv, ← hd]; simp [det_fin_two]; exact dd
  · rw [← mul_assoc, Units.val_mul]
    exact BlockTriangular.mul hb (fun i j h => by
      rw [Dv]; fin_cases i <;> fin_cases j <;> simp_all)
variable (a : Fin 2 → ℤ × ℂ)
theorem eqv {f : G2 ℂ → ℂ} (h : f ∈ principalSeriesKFinite fun i => chC (a i).1 (a i).2) (b g : G2 ℂ) (hb : b.val.BlockTriangular id)
    (h0 : ‖b.val 0 0‖ = 1) (h1 : ‖b.val 1 1‖ = 1) :
    f (b * g) = (b.val 0 0) ^ (a 0).1 * (b.val 1 1) ^ (a 1).1 * f g := by
  rw [h.2.2 b g hb]
  simp [Fin.prod_univ_two, h0, h1, chC]
theorem mem_principalSeries_of_mem_standard {f : G2 ℂ → ℂ} (h : f ∈ stdC a) : f ∈ principalSeriesKFinite fun i => chC (a i).1 (a i).2 := by
  have h' : f ∈ Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2) := h
  rw [span_principalSeriesKFinite] at h'
  exact h'
theorem sign (f) (hf : f ∈ stdC a) : rt (-1 : G2 ℂ) f = ((-1 : ℂ) ^ ((a 0).1 - (a 1).1)) • f := by
  ext g
  have v : (-1 : G2 ℂ).val = -1 := rfl
  have := eqv a (mem_principalSeries_of_mem_standard a hf) (-1) g (fun i j h => by
    rw [v]; fin_cases i <;> fin_cases j <;> simp_all) (by simp [v]) (by simp [v])
  have e : (-1 : G2 ℂ) * g = g * -1 := by simp
  simp only [rt, Pi.smul_apply, smul_eq_mul]
  have a0 : (-1 : G2 ℂ).val 0 0 = -1 := by simp [v]
  have a1 : (-1 : G2 ℂ).val 1 1 = -1 := by simp [v]
  rw [← e, this, zpow_sub₀ (by norm_num), a0, a1]
  congr 1
  rcases Int.even_or_odd (a 1).1 with h | h <;> simp [h.neg_one_zpow, div_neg]
def tor (z : ℂˣ) : G2 ℂ := diag z z⁻¹
theorem tor_mem {z : ℂˣ} (h : ‖(z : ℂ)‖ = 1) : tor z ∈ SU := by
  have zz : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj]; simp [h]
  have zz' : star (z : ℂ) * (z : ℂ) = 1 := by rw [mul_comm]; exact zz
  have zi : ((z⁻¹ : ℂˣ) : ℂ) = star (z : ℂ) := by
    rw [Units.val_inv_eq_inv_val]; exact inv_eq_of_mul_eq_one_right zz
  have v : (tor z).val = !![(z : ℂ), 0; 0, star (z : ℂ)] := by rw [← zi]; rfl
  rw [mem_specialUnitarySubgroup_iff, mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, v]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;> first | exact zz | exact zz'
  · simp [det_fin_two]; exact zz
theorem weights_eq_of_su2_invariant_functional (ℓ : (G2 ℂ → ℂ) →ₗ[ℂ] ℂ) (f) (hf : f ∈ stdC a) (h0 : ℓ f ≠ 0)
    (hi : ∀ κ : G2 ℂ, κ.val ∈ specialUnitaryGroup (Fin 2) ℂ → ℓ (rt κ f) = ℓ f) : (a 0).1 = (a 1).1 := by
  have hp := mem_principalSeries_of_mem_standard a hf
  have ct : Continuous f := Loc.smoothG_continuous_comp hp.1 (γ := id) fun a b => by fun_prop
  have : CompactSpace SU := isCompact_iff_compactSpace.1 isCompact_SU₂
  let _ : MeasurableSpace SU := borel _
  have : BorelSpace SU := ⟨rfl⟩
  let ν : Measure SU := Measure.haar
  have fd : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (UnitaryMaximalCompact ℂ (Fin 2) : Set (G2 ℂ)))) := hp.2.1
  have cv : Continuous fun κ : SU => κ.1 := continuous_subtype_val
  obtain ⟨w, -, wp, wl⟩ := avg ν _ (fun κ : SU => rt κ.1 f) (fun κ => rightTranslate_mem_span_translates f (SU_subset_KU κ.2)) fun x =>
    Continuous.integrable_of_hasCompactSupport (ct.comp (continuous_const.mul cv)) (HasCompactSupport.of_compactSpace _)
  have hr (x) (κ : SU) : w (x * κ.1) = w x := by
    rw [wp, wp]
    simp only [rt, mul_assoc]
    exact integral_mul_left_eq_self (μ := ν) (fun z : SU => f (x * z.1)) κ
  have hl (b g : G2 ℂ) (hb : b.val.BlockTriangular id) (h0 : ‖b.val 0 0‖ = 1) (h1 : ‖b.val 1 1‖ = 1) :
      w (b * g) = (b.val 0 0) ^ (a 0).1 * (b.val 1 1) ^ (a 1).1 * w g := by
    rw [wp, wp, ← integral_const_mul]
    simp only [rt, mul_assoc, eqv a hp b _ hb h0 h1]
  have hlb (b g : G2 ℂ) (hb : b.val.BlockTriangular id) : ∃ c : ℂ, w (b * g) = c * w g := by
    refine ⟨∏ i, chC (a i).1 (a i).2 (b.val i i) * (‖b.val i i‖ : ℂ) ^ ((Module.finrank ℝ ℂ : ℂ) * rhoB 2 i), ?_⟩
    rw [wp, wp, ← integral_const_mul]
    simp only [rt, mul_assoc, hp.2.2 b _ hb]
  have lw : ℓ w ≠ 0 := by
    rw [wl]
    simp only [fun κ : SU => hi κ.1 (mem_specialUnitarySubgroup_iff.1 κ.2), integral_const]
    refine smul_ne_zero ?_ h0
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨(isOpen_univ.measure_pos ν Set.univ_nonempty).ne', measure_ne_top _ _⟩
  have w1 : w 1 ≠ 0 := fun z => lw (by
    have : w = 0 := funext fun g => by
      obtain ⟨κ, hκ, hb⟩ := iwasawa_SU_blockTriangular g
      obtain ⟨c, e⟩ := hlb (g * κ) 1 hb
      rw [mul_one, hr g ⟨κ, hκ⟩, z, mul_zero] at e
      exact e
    rw [this, map_zero])
  by_contra ne
  have d0 : (((a 0).1 - (a 1).1 : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.2 ne
  set d : ℤ := (a 0).1 - (a 1).1 with hd
  let z : ℂˣ := Units.mk0 (exp (Real.pi * I / d)) (exp_ne_zero _)
  have zn : ‖(z : ℂ)‖ = 1 := by
    have : (Real.pi * I / d : ℂ) = ((Real.pi / d : ℝ) : ℂ) * I := by push_cast; ring
    simp only [z, Units.val_mk0, this, norm_exp_ofReal_mul_I]
  have v : (tor z).val = !![(z : ℂ), 0; 0, ((z⁻¹ : ℂˣ) : ℂ)] := rfl
  have t0 : (tor z).val 0 0 = z := by simp [v]
  have t1 : (tor z).val 1 1 = (z : ℂ)⁻¹ := by simp [v]
  have e := hl (tor z) 1 (fun i j h => by rw [v]; fin_cases i <;> fin_cases j <;> simp_all)
    (by rw [t0]; exact zn) (by rw [t1, norm_inv, zn, inv_one])
  rw [mul_one, show w (tor z) = w 1 from by simpa using hr 1 ⟨_, tor_mem zn⟩, t0, t1] at e
  have e' : (z : ℂ) ^ (a 0).1 * ((z : ℂ)⁻¹) ^ (a 1).1 = 1 := by
    exact (mul_right_cancel₀ w1 (by rw [one_mul]; exact e)).symm
  have e2 : (z : ℂ) ^ d = 1 := by
    rw [hd, zpow_sub₀ z.ne_zero, div_eq_mul_inv, ← _root_.inv_zpow]; exact e'
  rw [show (z : ℂ) = exp (Real.pi * I / d) from rfl, ← exp_int_mul, mul_div_cancel₀ _ d0, exp_pi_mul_I] at e2
  norm_num at e2
end GT.RealLieAlgebraWeight
end
end
section
open MeasureTheory Matrix Complex
noncomputable section
namespace GT.RealLieAlgebraWeight
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.CM (CasimirGL2 LieDerivativeGL HalfCartanMatrixElement UpperNilpotentMatrix LowerNilpotentMatrix RotationGeneratorMatrix rot smoothG_LD continuous_of_smoothG₃ lieDerivativeGL_smul₂ LD_smul_left exp_W exp_cont expG_add std_le isLieKModule_realStandardModule cas_eq_smul_of_mem_prin isRot exists_mul_cos_add_mul_sin_eq_zero rightTranslate_mem_span_image)
open SymplecticTransfer (rt)
variable {f : G2 ℝ → ℂ}
theorem casimir_LR_eq_neg_Cas (h : SmoothG f) : casimir LR f = -CasimirGL2 f := by
  have H : (!![1, 0; 0, -1] : M2 ℝ) = (2 : ℝ) • HalfCartanMatrixElement := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement]
  have e1 : LieDerivativeGL ((2 : ℝ) • HalfCartanMatrixElement) f = (2 : ℂ) • LieDerivativeGL HalfCartanMatrixElement f := by rw [LD_smul_left h]; norm_num
  have e2 : LieDerivativeGL ((2 : ℝ) • HalfCartanMatrixElement) (LieDerivativeGL ((2 : ℝ) • HalfCartanMatrixElement) f) = (4 : ℂ) • LieDerivativeGL HalfCartanMatrixElement (LieDerivativeGL HalfCartanMatrixElement f) := by
    rw [e1, lieDerivativeGL_smul₂ (smoothG_LD h HalfCartanMatrixElement), LD_smul_left (smoothG_LD h HalfCartanMatrixElement), smul_smul]; norm_num
  ext g
  show -(LieDerivativeGL !![1, 0; 0, -1] (LieDerivativeGL !![1, 0; 0, -1] f) g / 4 + (LieDerivativeGL UpperNilpotentMatrix (LieDerivativeGL LowerNilpotentMatrix f) g + LieDerivativeGL LowerNilpotentMatrix (LieDerivativeGL UpperNilpotentMatrix f) g) / 2) =
    -(LieDerivativeGL HalfCartanMatrixElement (LieDerivativeGL HalfCartanMatrixElement f) g + (1 / 2 : ℂ) * (LieDerivativeGL UpperNilpotentMatrix (LieDerivativeGL LowerNilpotentMatrix f) g + LieDerivativeGL LowerNilpotentMatrix (LieDerivativeGL UpperNilpotentMatrix f) g))
  rw [H, e2]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
theorem casimir_eq_smul_of_mem_prin {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} (h : f ∈ principalSeriesKFinite fun a => chR (e a) (u a)) :
    casimir LR f = (1 / 4 - ((u 0 - u 1) / 2) ^ 2 : ℂ) • f := by
  rw [casimir_LR_eq_neg_Cas h.1, cas_eq_smul_of_mem_prin h, ← neg_smul, neg_sub]
theorem rot_mem (θ : ℝ) : rot θ ∈ UnitaryMaximalCompact ℝ (Fin 2) := Subgroup.subset_closure (by
  show (rot θ).valᴴ * (rot θ).val = 1
  rw [exp_W]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.sin_sq_add_cos_sq θ])
theorem rot_per (θ : ℝ) : rot (θ + 2 * Real.pi) = rot θ := Units.ext (by
  rw [exp_W, exp_W, Real.cos_add_two_pi, Real.sin_add_two_pi])
variable {β : SymplecticTransfer.Blocks 2} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε : Fin β.r → ℕ} {c : ℕ+ × ℝ} {x : ℝ}
theorem standard_characters_of_discreteBlock (h1 : β.blk 0 = β.blk 1) (h2 : a (β.blk 0) = (.inr c, x)) : realInducingCharacter β a ε = fun i =>
    chR (![(c.1 : ℕ) + 1 + ε (β.blk 0), ε (β.blk 0)] i)
      (![x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2] i) := by
  have h2' : a (β.blk 1) = (.inr c, x) := h1 ▸ h2
  funext i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have : ∃ b : Fin 2, 0 < b ∧ β.blk b = β.blk 0 := ⟨1, by simp, h1.symm⟩
    simp only [realInducingCharacter, h2, if_pos this]; rfl
  · have : ¬ ∃ b : Fin 2, 1 < b ∧ β.blk b = β.blk 1 := by
      rintro ⟨b, hb, -⟩; omega
    simp only [realInducingCharacter, h2', if_neg this]; rw [h1]; rfl
theorem vanish (h1 : β.blk 0 = β.blk 1) (h2 : a (β.blk 0) = (.inr c, x)) {m : ℤ} (hm : |m| ≤ (c.1 : ℕ))
    (hf : f ∈ realStandardModule β a ε) : ∫ θ in (0 : ℝ)..2 * Real.pi, f (rot θ) * exp (-(m * θ * I)) = 0 := by
  have ci {f} (h : f ∈ realStandardModule β a ε) :
      IntervalIntegrable (fun θ : ℝ => f (rot θ) * exp (-(m * θ * I))) volume 0 (2 * Real.pi) :=
    (((continuous_of_smoothG₃ (std_le _ _ _ h).1).comp (exp_cont RotationGeneratorMatrix)).mul (by fun_prop)).intervalIntegrable _ _
  induction hf using Submodule.span_induction with
  | mem f h => simpa using h.2 0 1 c x (by simp) h1 h2 rot isRot m 1 hm
  | zero => simp
  | add a b a' b' x y =>
    simp only [Pi.add_apply, add_mul]
    rw [intervalIntegral.integral_add (ci a') (ci b'), x, y, add_zero]
  | smul c a a' x =>
    have e : (fun θ : ℝ => (c • a) (rot θ) * exp (-(m * θ * I))) = fun θ : ℝ => c * (a (rot θ) * exp (-(m * θ * I))) :=
      funext fun θ => by simp [mul_assoc]
    rw [e, intervalIntegral.integral_const_mul, x, mul_zero]
theorem wt (h1 : β.blk 0 = β.blk 1) (h2 : a (β.blk 0) = (.inr c, x)) (ℓ : (G2 ℝ → ℂ) →ₗ[ℂ] ℂ) (m : ℤ)
    (hf : f ∈ realStandardModule β a ε) (h0 : ℓ f ≠ 0) (hi : ∀ θ : ℝ, ℓ (rt (rot θ) f) = exp (m * θ * I) * ℓ f) :
    ((c.1 : ℕ) : ℤ) < |m| ∧ Even (m - (((c.1 : ℕ) : ℤ) + 1)) := by
  have hp := std_le β a ε hf
  have hp' : f ∈ principalSeriesKFinite (realInducingCharacter β a ε) := hp
  have ct := continuous_of_smoothG₃ hp'.1
  have cr := exp_cont RotationGeneratorMatrix
  have fd : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (UnitaryMaximalCompact ℝ (Fin 2) : Set (G2 ℝ)))) := hp'.2.1
  obtain ⟨w, -, wp, wl⟩ := avg (volume.restrict (Set.Ioc 0 (2 * Real.pi))) _
    (fun θ : ℝ => exp (-(m * θ * I)) • rt (rot θ) f)
    (fun θ => Submodule.smul_mem _ _ (rightTranslate_mem_span_image f (rot_mem θ))) fun x => by
      have : Continuous fun θ : ℝ => exp (-(m * θ * I)) * f (x * rot θ) :=
        Continuous.mul (by fun_prop) (ct.comp (continuous_const.mul cr))
      exact this.integrableOn_Ioc
  have wp' (y) : w y = ∫ θ in (0 : ℝ)..2 * Real.pi, f (y * rot θ) * exp (-(m * θ * I)) := by
    rw [wp, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_congr_ae (.of_forall fun θ => mul_comm _ _)
  have lw : ℓ w ≠ 0 := by
    rw [wl]
    have e (θ : ℝ) : ℓ (exp (-(m * θ * I)) • rt (rot θ) f) = ℓ f := by
      rw [map_smul, hi, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]; simp
    simp only [e, integral_const]
    refine smul_ne_zero ?_ h0
    simp [measureReal_def, ENNReal.toReal_ofReal Real.pi_pos.le, Real.pi_ne_zero]
  have hr (y) (φ : ℝ) : w (y * rot φ) = exp (m * φ * I) * w y := by
    let G : ℝ → ℂ := fun θ => f (y * rot θ) * exp (-(m * θ * I))
    have per : Function.Periodic G (2 * Real.pi) := fun θ => by
      simp only [G, rot_per]
      congr 1
      have : -((m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) = -(m * θ * I) + ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have e (θ : ℝ) : f (y * rot φ * rot θ) * exp (-(m * θ * I)) = exp (m * φ * I) * G (θ + φ) := by
      simp only [G]
      rw [mul_assoc y, ← expG_add, add_comm φ θ, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [wp', wp' y]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right (fun θ => G θ) φ]
    congr 1
    have := per.intervalIntegral_add_eq φ 0
    rw [zero_add] at *
    rw [add_comm (2 * Real.pi) φ]
    exact this
  have hl (b g : G2 ℝ) (hb : b.val.BlockTriangular id) : w (b * g) =
      (∏ i, realInducingCharacter β a ε i (b.val i i) * (‖b.val i i‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB 2 i)) * w g := by
    rw [wp', wp', ← intervalIntegral.integral_const_mul]
    simp only [mul_assoc b, hp'.2.2 b _ hb, mul_assoc]
  have w1 : w 1 ≠ 0 := fun z => lw (by
    have : w = 0 := funext fun g => by
      obtain ⟨t, ht⟩ := exists_mul_cos_add_mul_sin_eq_zero (g.val 1 0) (-g.val 1 1)
      have b : (g * rot t).val.BlockTriangular id := fun i j => by
        rw [Units.val_mul, exp_W]
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
        linarith
      have e := hl (g * rot t) 1 b
      rw [mul_one, hr, z, mul_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (exp_ne_zero _)
    rw [this, map_zero])
  constructor
  · by_contra hm
    refine w1 ?_
    rw [wp']
    simpa using vanish h1 h2 (not_lt.1 hm) hf
  · have v : (rot Real.pi).val = !![-1, 0; 0, -1] := by rw [exp_W]; simp
    have b : (rot Real.pi).val.BlockTriangular id := fun i j h => by
      rw [v]; fin_cases i <;> fin_cases j <;> simp_all
    have e := hl (rot Real.pi) 1 b
    have e' := hr 1 Real.pi
    rw [one_mul] at e'
    rw [mul_one, e'] at e
    have e := mul_right_cancel₀ w1 e
    have t0 : (rot Real.pi).val 0 0 = -1 := by simp [v]
    have t1 : (rot Real.pi).val 1 1 = -1 := by simp [v]
    rw [standard_characters_of_discreteBlock h1 h2, Fin.prod_univ_two, t0, t1, mul_assoc (m : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I] at e
    have s1 (k : ℕ) (u : ℂ) : chR k u (-1) = (-1) ^ k := by simp [chR]
    simp only [s1, norm_neg, norm_one, ofReal_one, one_cpow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at e
    set n : ℤ := ((c.1 : ℕ) : ℤ) + 1 + 2 * ε (β.blk 0) with hn
    have e2 : (-1 : ℂ) ^ m = (-1 : ℂ) ^ n := by
      have : n = (((c.1 : ℕ) + 1 + ε (β.blk 0) + ε (β.blk 0) : ℕ) : ℤ) := by rw [hn]; push_cast; ring
      rw [e, this, zpow_natCast]; ring
    have e3 : Even (m - n) := by
      by_contra o
      have := (Int.not_even_iff_odd.1 o).neg_one_zpow (α := ℂ)
      rw [zpow_sub₀ (by norm_num), e2, div_self (zpow_ne_zero _ (by norm_num))] at this
      norm_num at this
    have : m - (((c.1 : ℕ) : ℤ) + 1) = (m - n) + 2 * ε (β.blk 0) := by rw [hn]; ring
    rw [this]
    exact e3.add (even_two_mul _)
theorem algR' : AlgR := fun β a ε hc h0 => by
  by_cases e : β.blk 0 = β.blk 1
  · have : Fintype.card (β.B (β.blk 0)) = 2 := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem (by simp [Fin.forall_fin_two, e])]; simp
    rw [hc] at this
    rcases ha : a (β.blk 0) with ⟨c | c, y⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
    · have y0 : y = 0 := by simpa [ha] using h0 (β.blk 0)
      subst y0
      have pos := c.1.pos
      refine ⟨1 / 4 - (((c.1 : ℕ) : ℝ) / 2) ^ 2, fun f hf => ?_, fun ℓ m ⟨f, hf, hℓ⟩ hi =>
        Or.inr ⟨((c.1 : ℕ) : ℤ) + 1, by omega, ?_, ?_, ?_⟩⟩
      · have le := std_le β a ε hf
        rw [standard_characters_of_discreteBlock e ha] at le
        rw [casimir_eq_smul_of_mem_prin le]
        congr 1
        simp
      · exact Int.add_one_le_iff.2 (wt e ha ℓ m hf hℓ (hi f hf)).1
      · exact (wt e ha ℓ m hf hℓ (hi f hf)).2
      · push_cast; ring
  have inj : Function.Injective β.blk := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [e, Ne.symm e]
  have : ∀ i, ∃ c, a (β.blk i) = (.inl c, 0) := fun i => by
    have : Fintype.card (β.B (β.blk i)) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun j => Subtype.ext (inj j.2)⟩
    rw [hc] at this
    have y0 := h0 (β.blk i)
    rcases ha : a (β.blk i) with ⟨c | c, y⟩
    · rw [ha] at y0; exact ⟨c, by rw [show y = 0 from y0]⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
  choose c hy using this
  have ch : realInducingCharacter β a ε = fun i => chR (c i).1.toNat ((c i).2 * I) := funext fun i => by
    simp only [realInducingCharacter, hy]; simp
  refine ⟨1 / 4 + (((c 0).2 - (c 1).2) / 2) ^ 2, fun f hf => ?_, fun _ _ _ _ => Or.inl ?_⟩
  · have le := std_le β a ε hf
    rw [ch] at le
    rw [casimir_eq_smul_of_mem_prin le]
    congr 1
    push_cast
    ring_nf
    simp
    ring
  · nlinarith [sq_nonneg (((c 0).2 - (c 1).2) / 2)]
end GT.RealLieAlgebraWeight
end
end
section
noncomputable section
namespace GT
theorem algR : AlgR := RealLieAlgebraWeight.algR'
theorem algK : AlgK := fun a => ⟨RealLieAlgebraWeight.sign a, fun ℓ ⟨f, hf, h0⟩ hi => RealLieAlgebraWeight.weights_eq_of_su2_invariant_functional a ℓ f hf h0 fun κ hκ => hi κ hκ f hf⟩
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace Asf
section
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {φ : AdelicGLTwo₄ K → ℂ} {ρ : Rp (GLv (Fin 2) v)} {y : ρ.Y}
def Rel (φ : AdelicGLTwo₄ K → ℂ) (ρ : Rp (GLv (Fin 2) v)) (y : ρ.Y) : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → GLv (Fin 2) v),
    ∑ i, c i • rt (finitePlaceEmbeddingGL v (g i)) φ = 0 → ∑ i, c i • ρ.π (g i) y = 0
theorem fix (h : Rel φ ρ y) {k : GLv (Fin 2) v} (hk : ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g) : ρ.π k y = y := by
  have hk' : rt (finitePlaceEmbeddingGL v k) φ = φ := funext hk
  have := h Bool (fun b => if b then 1 else -1) (fun b => if b then k else 1) (by simp [hk'])
  simpa [Fintype.sum_bool, add_neg_eq_zero] using this
theorem eig (h : Rel φ ρ y) {κ : Type} [Fintype κ] (g : κ → GLv (Fin 2) v) (a : ℂ)
    (hg : ∀ x, ∑ i, φ (x * finitePlaceEmbeddingGL v (g i)) = a * φ x) : ∑ i, ρ.π (g i) y = a • y := by
  have := h (Option κ) (fun o => o.elim (-a) fun _ => 1) (fun o => o.elim 1 g) (by
    funext x
    simp [Fintype.sum_option, rt, hg x, Finset.sum_apply])
  simp only [Fintype.sum_option, Option.elim, map_one, Module.End.one_apply, one_smul, neg_smul] at this
  exact (neg_add_eq_zero.1 this).symm
theorem setup (h1 : Spec1) (h2 : Spec2) (h3 : FinV) (ht : AllRankTwoTempered K) (hφ : IsAdelicCuspFormGLTwo φ)
    (ho : IsOpen {k | rt (finitePlaceEmbeddingGL v k) φ = φ}) :
    ∃ (ρ : Rp (GLv (Fin 2) v)) (y : ρ.Y) (π : Cusp K (Fin 2)), π.IsLoc v ρ ∧ LocB ρ ∧ y ≠ 0 ∧ Rel φ ρ y := by
  obtain ⟨π, μ, D, hP, ψ, hψ, h0⟩ := h1 K φ hφ
  obtain ⟨B, hS, hB⟩ := h2 K φ π μ D hφ hP
  obtain ⟨s, hs, hc, -⟩ := hP.2.2.2
  obtain ⟨ρ, y, hl, hy, hr⟩ := h3 K φ π B v hS ⟨ψ, hψ, by rwa [hB ψ hψ.1]⟩ ho
  exact ⟨ρ, y, π, hl, (ht π ⟨s, hs, hc⟩).2 v ρ hl, hy, hr⟩
theorem stabOpen (h : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g) : IsOpen {k | rt (finitePlaceEmbeddingGL v k) φ = φ} := by
  let S : Subgroup (GLv (Fin 2) v) :=
    { carrier := {k | rt (finitePlaceEmbeddingGL v k) φ = φ}
      one_mem' := by funext g; simp [rt]
      mul_mem' := fun {a b} ha hb => by
        funext g
        have h1 := congrFun ha g
        have h2 := congrFun hb (g * finitePlaceEmbeddingGL v a)
        simp only [rt] at h1 h2 ⊢
        rw [map_mul, ← mul_assoc, h2, h1]
      inv_mem' := fun {a} ha => by
        funext g
        have h1 := congrFun ha (g * finitePlaceEmbeddingGL v a⁻¹)
        simp only [rt, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at h1 ⊢
        exact h1.symm }
  exact Subgroup.isOpen_mono (H₁ := SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (H₂ := S) (fun k hk => funext (h k hk)) SymplecticTransfer.integralGLSubgroup_open
end
end Asf
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
theorem asmF : AsmF := by
  intro h1 h2 h3 hL hN hT K _ _ ht φ v ι _ b ϖ a hφ hb hϖ
  refine ⟨fun hk he => ?_, fun ho hx he => ?_⟩
  · obtain ⟨ρ, y, π, hl, hB, hy, hr⟩ := Asf.setup h1 h2 h3 ht hφ (Asf.stabOpen hk)
    refine hT hL K v ρ ι b ϖ a y hl.1 (hN K π v ρ hl) hB hb hϖ hy (fun k hk' => Asf.fix hr (hk k hk')) ?_
    have := Asf.eig hr (κ := Option ι) (fun o => o.elim (diag 1 ϖ) fun i => n (b i) * diag ϖ 1) a
      (fun x => by simpa [Fintype.sum_option, add_comm] using he x)
    simpa [Fintype.sum_option, add_comm, UOp] using this
  · have ho' : IsOpen {k | rt (finitePlaceEmbeddingGL v k) φ = φ} := by
      have : {k | rt (finitePlaceEmbeddingGL v k) φ = φ} = {k | ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g} := Set.ext fun k => funext_iff
      rwa [this]
    obtain ⟨ρ, y, π, hl, hB, hy, hr⟩ := Asf.setup h1 h2 h3 ht hφ ho'
    exact hB ι b ϖ a hb hϖ ⟨y, hy, fun x hx' => Asf.fix hr (hx x hx'), Asf.eig hr _ a he⟩
theorem endF : EndF := by
  intro hA hB hC hL K _ _ hR
  obtain ⟨e, he⟩ := hA K
  obtain ⟨-, hj, -⟩ := hB K e he
  have key : ∀ (φ : G K → ℂ) v k g, φ (e.symm (g * finitePlaceEmbeddingGL v k)) = φ (e.symm g * jFin v k) := by
    intro φ v k g
    rw [map_mul, ← hj v k, e.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · intro φ v ϖ a hφ hv hk hT
    obtain ⟨hc, hu, -, ⟨hf, hr⟩, hK⟩ := hL K v
    let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    have hr' := hr
    have hcb := hC hB K e φ he hφ
    have hu' := (hu ϖ).2.2 hv
    have h := (hR _ v _ _ ϖ a hcb hr' hu').1 ?_ ?_
    · rwa [hc _ _ hr'] at h
    · intro k hk' g
      obtain ⟨k', rfl⟩ := (hK k).1 hk'
      simp only [key]
      exact hk k' _
    · intro g
      have h := hT (e.symm g)
      simp only [heckeT, heckeU, finsum_eq_sum_of_fintype] at h
      simp only [key]
      exact h
  · intro φ v ϖ a hφ hv ho hn hU
    obtain ⟨hc, hu, hx, ⟨hf, hr⟩, -⟩ := hL K v
    let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    have hr' := hr
    have hcb := hC hB K e φ he hφ
    have hu' := (hu ϖ).2.2 hv
    have hs : {k | ∀ g, φ (e.symm (g * finitePlaceEmbeddingGL v k)) = φ (e.symm g)} = {k | ∀ g, φ (g * jFin v k) = φ g} := by
      ext k
      simp only [Set.mem_ofPred_eq, key]
      exact ⟨fun h g => by simpa using h (e g), fun h g => h _⟩
    have h := (hR _ v _ _ ϖ a hcb hr' hu').2 (by simpa only [hs] using ho) ?_ ?_
    · rwa [hc _ _ hr'] at h
    · intro x hx' g
      simp only [key]
      exact hn ⟨x, ((hx x).1).1 hx'⟩ _
    · intro g
      have h := hU (e.symm g)
      simp only [heckeU, finsum_eq_sum_of_fintype] at h
      simp only [key]
      exact h
end GT
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
namespace RealPlaceSelbergFunctional
variable {K : Type} [Field K] [NumberField K]
def pb (e : G K ≃ₜ* AdelicGLTwo₄ K) (φ : G K → ℂ) (g : AdelicGLTwo₄ K) : ℂ := φ (e.symm g)
section
variable {𝕜 : Type} [RCLike 𝕜] {e : G K ≃ₜ* AdelicGLTwo₄ K} {j : G2 𝕜 →* G K} {j' : G2 𝕜 →* AdelicGLTwo₄ K}
theorem pullback_mul_embedding (hj : ∀ h, e (j h) = j' h) (φ : G K → ℂ) (g : AdelicGLTwo₄ K) (h : G2 𝕜) :
    pb e φ (g * j' h) = φ (e.symm g * j h) := by
  simp [pb, ← hj]
theorem lie_pullback (hj : ∀ h, e (j h) = j' h) (X : M2 𝕜) (φ : G K → ℂ) : lie j' X (pb e φ) = pb e (lie j X φ) := by
  funext g
  simp only [lie, pullback_mul_embedding hj]
  rfl
theorem contDiffTwoAlong_pullback (hj : ∀ h, e (j h) = j' h) {φ : G K → ℂ} (h : SmoothAt j φ) : ContDiffTwoAlong j' (pb e φ) := fun g => by
  obtain ⟨F, hF, hg⟩ := h (e.symm g)
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  exact ⟨F, hF.of_le h2, fun x => (pullback_mul_embedding hj φ g x).trans (hg x)⟩
theorem casimir_pullback {d : M2 𝕜 → (G K → ℂ) → G K → ℂ} {d' : M2 𝕜 → (AdelicGLTwo₄ K → ℂ) → AdelicGLTwo₄ K → ℂ}
    (h : ∀ X ψ, d' X (pb e ψ) = pb e (d X ψ)) (φ : G K → ℂ) (g : AdelicGLTwo₄ K) :
    casimir d' (pb e φ) g = casimir d φ (e.symm g) := by
  simp only [casimir, h]
  rfl
end
theorem lieHol_pullback {e : G K ≃ₜ* AdelicGLTwo₄ K} {j : G2 ℂ →* G K} {j' : G2 ℂ →* AdelicGLTwo₄ K} (hj : ∀ h, e (j h) = j' h) (X : M2 ℂ)
    (φ : G K → ℂ) : lieHol j' X (pb e φ) = pb e (lieHol j X φ) := by
  funext g
  simp only [lieHol, lie_pullback hj]
  rfl
end RealPlaceSelbergFunctional
open RealPlaceSelbergFunctional in
theorem endI : SelbergOfAdelicSelberg := by
  intro hA hB hC K _ _
  obtain ⟨e, he⟩ := hA K
  obtain ⟨-, -, hR, hX, -⟩ := hB K e he
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · intro φ w hw m lam j hφ hsm hwt hl
    have hj : ∀ h, e (j h) = jR ⟨w, hw⟩ h := hR ⟨w, hw⟩
    refine hs (pb e φ) ⟨w, hw⟩ m lam (hC hB K e φ he hφ) (contDiffTwoAlong_pullback hj hsm) (fun θ g => ?_) (fun g => ?_)
    · rw [pullback_mul_embedding hj, hwt]; rfl
    · rw [casimir_pullback (lie_pullback hj), hl]; rfl
  · intro φ w hw lam j hφ hsm hl
    have hj : ∀ h, e (j h) = jC ⟨w, hw⟩ h := hX ⟨w, hw⟩
    obtain ⟨k, t, h1, h2, h3⟩ := hs (pb e φ) ⟨w, hw⟩ (hC hB K e φ he hφ) (contDiffTwoAlong_pullback hj hsm)
    refine ⟨k, t, ?_, fun g => ?_, fun hk => h2 fun κ hκ g => ?_⟩
    · have := h3 1 0 lam (fun g => by rw [casimir_pullback (lieHol_pullback hj), one_mul, zero_mul, add_zero, hl]; rfl)
      simpa using this
    · have := h1 (e g)
      rwa [pullback_mul_embedding hj, pb, e.symm_apply_apply] at this
    · rw [pullback_mul_embedding hj]; exact hk κ hκ _
end GT
end
end
section
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.MatrixGroupCalculus
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜]
abbrev MM (𝕜 : Type) := Fin 2 → Fin 2 → 𝕜
def mv : M2 𝕜 →ₗ[ℝ] MM 𝕜 where
  toFun m a b := m a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def lr (A B : M2 𝕜) : MM 𝕜 →L[ℝ] MM 𝕜 := LinearMap.toContinuousLinearMap
  (mv ∘ₗ (LinearMap.mulLeftRight ℝ (A, B)) ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap)
theorem lr_ap (A B x : M2 𝕜) : lr A B (mv x) = mv (A * x * B) := rfl
theorem curve (g g' : G2 𝕜) (X : M2 𝕜) :
    HasDerivAt (fun t => mv (g * matrixExpGL X t * g').val) (mv (g.val * X * g'.val)) 0 := by
  have h : HasDerivAt (fun t => mv (matrixExpGL X t).val) (mv X) 0 :=
    hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
      have := exp_deriv X 0 a b
      rw [expG_zero, Units.val_one, Matrix.one_mul] at this
      exact this
  exact (lr g.val g'.val).hasFDerivAt.comp_hasDerivAt 0 h
def Rep (n : WithTop ℕ∞) (f : G2 𝕜 → ℂ) (F : MM 𝕜 → ℂ) : Prop :=
  ContDiffOn ℝ n F (InvertibleMatrixSet 𝕜 (Fin 2)) ∧ ∀ g, f g = F (mv g.val)
variable {n m : WithTop ℕ∞} {f : G2 𝕜 → ℂ} {F : MM 𝕜 → ℂ}
theorem Rep.at (h : Rep n f F) (g : G2 𝕜) : ContDiffAt ℝ n F (mv g.val) :=
  h.1.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem g))
theorem Rep.cont (h : Rep n f F) : Continuous f := by
  rw [funext h.2]
  exact h.1.continuousOn.comp_continuous (f := fun g : G2 𝕜 => mv g.val)
    (continuous_pi fun a => continuous_pi fun b => Units.continuous_val.matrix_elem a b) ent_mem
theorem Rep.der (h : Rep n f F) (hn : n ≠ 0) (g g' : G2 𝕜) (X : M2 𝕜) :
    HasDerivAt (fun t => f (g * matrixExpGL X t * g'))
      (fderiv ℝ F (mv (g * g').val) (mv (g.val * X * g'.val))) 0 := by
  simp only [h.2]
  exact HasFDerivAt.comp_hasDerivAt_of_eq 0 ((h.at (g * g')).differentiableAt hn).hasFDerivAt
    (curve g g' X) (by rw [expG_zero, mul_one])
theorem Rep.hasDerivAt_rightLieDeriv (h : Rep n f F) (hn : n ≠ 0) (X : M2 𝕜) (g : G2 𝕜) :
    HasDerivAt (fun t => f (g * matrixExpGL X t)) (LR X f g) 0 := by
  have := h.der hn g 1 X
  simp only [mul_one] at this
  exact this.differentiableAt.hasDerivAt
theorem Rep.dL (h : Rep n f F) (hn : n ≠ 0) (X : M2 𝕜) (g : G2 𝕜) :
    HasDerivAt (fun t => f (matrixExpGL X t * g)) (LL X f g) 0 := by
  have := h.der hn 1 g X
  simp only [one_mul] at this
  exact this.differentiableAt.hasDerivAt
theorem Rep.eR (h : Rep n f F) (hn : n ≠ 0) (X : M2 𝕜) (g : G2 𝕜) :
    LR X f g = fderiv ℝ F (mv g.val) (mv (g.val * X)) := by
  have := (h.der hn g 1 X).deriv
  simp only [mul_one, Units.val_one] at this
  exact this
theorem Rep.eL (h : Rep n f F) (hn : n ≠ 0) (X : M2 𝕜) (g : G2 𝕜) :
    LL X f g = fderiv ℝ F (mv g.val) (mv (X * g.val)) := by
  have := (h.der hn 1 g X).deriv
  simp only [one_mul, Units.val_one] at this
  exact this
theorem Rep.R (h : Rep n f F) (hm : m + 1 ≤ n) (hn : n ≠ 0) (X : M2 𝕜) :
    Rep m (LR X f) fun x => fderiv ℝ F x (lr 1 X x) :=
  ⟨(h.1.fderiv_of_isOpen isOpen_invertibleMatrixSet hm).clm_apply (lr 1 X).contDiff.contDiffOn, fun g => by
    simp only [h.eR hn, lr_ap, Matrix.one_mul]⟩
theorem Rep.L (h : Rep n f F) (hm : m + 1 ≤ n) (hn : n ≠ 0) (X : M2 𝕜) :
    Rep m (LL X f) fun x => fderiv ℝ F x (lr X 1 x) :=
  ⟨(h.1.fderiv_of_isOpen isOpen_invertibleMatrixSet hm).clm_apply (lr X 1).contDiff.contDiffOn, fun g => by
    simp only [h.eL hn, lr_ap, Matrix.mul_one]⟩
theorem fd2 (h : Rep ∞ f F) (L : MM 𝕜 →L[ℝ] MM 𝕜) (g : G2 𝕜) (v) :
    fderiv ℝ (fun x => fderiv ℝ F x (L x)) (mv g.val) v =
      fderiv ℝ (fderiv ℝ F) (mv g.val) v (L (mv g.val)) + fderiv ℝ F (mv g.val) (L v) := by
  rw [fderiv_clm_apply (((h.at g).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp))
    L.differentiableAt, L.fderiv]
  simp [add_comm]
theorem Rep.RR (h : Rep ∞ f F) (X Y : M2 𝕜) (g : G2 𝕜) :
    LR Y (LR X f) g = fderiv ℝ (fderiv ℝ F) (mv g.val) (mv (g.val * Y)) (mv (g.val * X)) +
      fderiv ℝ F (mv g.val) (mv (g.val * Y * X)) := by
  rw [(h.R (m := ∞) (by simp) (by simp) X).eR (by simp), fd2 h]
  simp only [lr_ap, Matrix.one_mul]
theorem Rep.LL (h : Rep ∞ f F) (X Y : M2 𝕜) (g : G2 𝕜) :
    GT.LL X (GT.LL Y f) g = fderiv ℝ (fderiv ℝ F) (mv g.val) (mv (X * g.val)) (mv (Y * g.val)) +
      fderiv ℝ F (mv g.val) (mv (Y * X * g.val)) := by
  rw [(h.L (m := ∞) (by simp) (by simp) Y).eL (by simp), fd2 h]
  simp only [lr_ap, Matrix.mul_one, Matrix.mul_assoc]
theorem Rep.symm (h : Rep ∞ f F) (g : G2 𝕜) (v w) :
    fderiv ℝ (fderiv ℝ F) (mv g.val) v w = fderiv ℝ (fderiv ℝ F) (mv g.val) w v :=
  ((h.at g).isSymmSndFDerivAt (by simp; skip)).eq v w
def secondLeftDerivForm (F : MM 𝕜 → ℂ) (g : G2 𝕜) : M2 𝕜 →ₗ[ℝ] M2 𝕜 →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ
  (fun A B => fderiv ℝ (fderiv ℝ F) (mv g.val) (mv (A * g.val)) (mv (B * g.val)) +
    fderiv ℝ F (mv g.val) (mv (B * A * g.val)))
  (fun A A' B => by simp only [add_mul, mul_add, map_add, _root_.add_apply]; abel)
  (fun c A B => by
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, _root_.smul_apply, smul_add])
  (fun A B B' => by simp only [add_mul, map_add]; abel)
  (fun c A B => by
    simp only [smul_mul_assoc, map_smul, smul_add])
theorem ad {ι : Type} [Fintype ι] {c : ι → ℂ} {X Y : ι → M2 𝕜} (hc : AdInv c X Y) (h : Rep ∞ f F) (g : G2 𝕜) :
    ∑ i, c i * LR (Y i) (LR (X i) f) g = ∑ i, c i * GT.LL (X i) (GT.LL (Y i) f) g := by
  have k (A : M2 𝕜) : g.val * A * g⁻¹.val * g.val = g.val * A := by
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have a (i) : LR (Y i) (LR (X i) f) g = secondLeftDerivForm F g (g.val * X i * g⁻¹.val) (g.val * Y i * g⁻¹.val) := by
    simp only [secondLeftDerivForm, LinearMap.mk₂_apply, h.RR]
    rw [k, k, Matrix.mul_assoc (_ * _ * _) (_ * _ * _) g.val, k, ← Matrix.mul_assoc, k, h.symm]
  have b (i) : GT.LL (X i) (GT.LL (Y i) f) g = secondLeftDerivForm F g (X i) (Y i) := by
    simp only [secondLeftDerivForm, LinearMap.mk₂_apply, h.LL]
  simp only [a, b]
  exact hc _ g
end GT.MatrixGroupCalculus
end
end
section
open Matrix Complex
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
namespace CasimirInvariantTensor

abbrev e {K : Type} [CommRing K] (i j : Fin 2) : M2 K := Matrix.single i j 1

theorem tensor_inv {K A : Type} [CommRing K] [AddCommGroup A] [Module K A]
    (β : M2 K →ₗ[K] M2 K →ₗ[K] A) (g h : M2 K) (gh : g * h = 1) :
    ∑ i, ∑ j, β (g * e i j * h) (g * e j i * h) = ∑ i, ∑ j, β (e i j) (e j i) := by
  have key : ∀ i j, g * e i j * h = ∑ k, ∑ l, (g k i * h j l) • (e k l : M2 K) := by
    intro i j
    ext a b
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.single_apply]
  have h00 := congrFun (congrFun gh 0) 0
  have h01 := congrFun (congrFun gh 0) 1
  have h10 := congrFun (congrFun gh 1) 0
  have h11 := congrFun (congrFun gh 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
  simp at h00 h01 h10 h11
  simp only [key, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, Fin.sum_univ_two]
  match_scalars <;> grind

abbrev mH (K : Type) [CommRing K] : M2 K := !![1, 0; 0, -1]
abbrev mE (K : Type) [CommRing K] : M2 K := !![0, 1; 0, 0]
abbrev mF (K : Type) [CommRing K] : M2 K := !![0, 0; 1, 0]

theorem casimir_tensor_invariant {K : Type} [CommRing K] [Module K ℂ]
    (β : M2 K →ₗ[K] M2 K →ₗ[K] ℂ) (g h : M2 K) (gh : g * h = 1) :
    β (g * mH K * h) (g * mH K * h) + 2 * β (g * mE K * h) (g * mF K * h) + 2 * β (g * mF K * h) (g * mE K * h) =
      β (mH K) (mH K) + 2 * β (mE K) (mF K) + 2 * β (mF K) (mE K) := by
  have hH : mH K = e 0 0 - e 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h1 : (1 : M2 K) = e 0 0 + e 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hE : mE K = e 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hF : mF K = e 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hg : g * e 0 0 * h + g * e 1 1 * h = 1 := by
    rw [← add_mul, ← mul_add, ← h1, mul_one, gh]
  have t := tensor_inv β g h gh
  simp only [Fin.sum_univ_two] at t
  have u := congrArg (fun x => β x x) hg
  have v := congrArg (fun x => β x x) h1
  simp only [map_add, LinearMap.add_apply] at u v
  simp only [hH, hE, hF, mul_sub, sub_mul, map_sub, LinearMap.sub_apply]
  linear_combination 2 * t - u - v

def c3 : Fin 3 → ℂ := ![-1 / 4, -1 / 2, -1 / 2]
def X3 (K : Type) [CommRing K] : Fin 3 → M2 K := ![mH K, mE K, mF K]
def Y3 (K : Type) [CommRing K] : Fin 3 → M2 K := ![mH K, mF K, mE K]

theorem sum3 (f : Fin 3 → ℂ) : ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f
theorem conj_c3 (k : Fin 3) : conj (c3 k) = c3 k := by
  fin_cases k <;> simp [c3, map_ofNat]

theorem adInvR : AdInv c3 (X3 ℝ) (Y3 ℝ) := by
  intro β g
  have := casimir_tensor_invariant β g.val g⁻¹.val (by simp)
  simp only [sum3]
  simp only [c3, X3, Y3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-1 / 4) * this

theorem realCasimir_invariantTensor_aux : RealCasimirInvariantTensor := by
  refine ⟨Fin 3, inferInstance, c3, X3 ℝ, Y3 ℝ, adInvR, ?_, ?_⟩
  · intro H _ j φ
    funext g
    simp only [DD, sum3, casimir]
    simp only [c3, X3, Y3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro f
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum3, casimir, conj_c3]
    simp only [c3, X3, Y3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

end CasimirInvariantTensor
end GT
end
end
section
open Matrix Complex
open scoped ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
namespace CasimirInvariantTensor

theorem smul_dec (z : ℂ) (x : M2 ℂ) : z • x = z.re • x + z.im • (I • x) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem smul_dec' (z : ℂ) (x : M2 ℂ) : I • z • x = z.re • (I • x) - z.im • x := by
  rw [smul_comm I z x, smul_dec z (I • x), smul_smul I I, I_mul_I]
  simp [sub_eq_add_neg]

def complexBilinearPart (β : M2 ℂ →ₗ[ℝ] M2 ℂ →ₗ[ℝ] ℂ) : M2 ℂ →ₗ[ℂ] M2 ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => (β x y - I * β (I • x) y - I * β x (I • y) - β (I • x) (I • y)) / 4)
    (fun x x' y => by simp only [smul_add, map_add, LinearMap.add_apply]; ring)
    (fun z x y => by
      have hz := Complex.re_add_im z
      rw [smul_dec' z x, smul_dec z x]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Complex.real_smul, smul_eq_mul]
      linear_combination ((β x y - I * β (I • x) y - I * β x (I • y) - β (I • x) (I • y)) / 4) * hz +
        (z.im * (β (I • x) y + β x (I • y)) / 4) * Complex.I_sq)
    (fun x y y' => by simp only [smul_add, map_add]; ring)
    (fun z x y => by
      have hz := Complex.re_add_im z
      rw [smul_dec' z y, smul_dec z y]
      simp only [map_add, map_sub, map_smul, Complex.real_smul, smul_eq_mul]
      linear_combination ((β x y - I * β (I • x) y - I * β x (I • y) - β (I • x) (I • y)) / 4) * hz +
        (z.im * (β (I • x) y + β x (I • y)) / 4) * Complex.I_sq)

theorem complexBilinearPart_apply (β : M2 ℂ →ₗ[ℝ] M2 ℂ →ₗ[ℝ] ℂ) (x y : M2 ℂ) :
    complexBilinearPart β x y = (β x y - I * β (I • x) y - I * β x (I • y) - β (I • x) (I • y)) / 4 := rfl

def sc : Bool → ℂ
  | false => 1
  | true => I
def vH : Bool → Bool → ℂ
  | false, false => 1 / 4
  | true, true => -1 / 4
  | _, _ => -I / 4
def vA : Bool → Bool → ℂ
  | false, false => 1 / 4
  | true, true => -1 / 4
  | _, _ => I / 4
abbrev J := Fin 3 × Bool × Bool
def cC (p : J) : ℂ := c3 p.1 * vH p.2.1 p.2.2
def cA (p : J) : ℂ := c3 p.1 * vA p.2.1 p.2.2
def ComplexCasimirLeftVector (p : J) : M2 ℂ := sc p.2.1 • X3 ℂ p.1
def ComplexCasimirRightVector (p : J) : M2 ℂ := sc p.2.2 • Y3 ℂ p.1

theorem sum_eq_sum_bool_pairs (f : J → ℂ) : ∑ p, f p = ∑ k, (f (k, false, false) + f (k, false, true) + f (k, true, false) + f (k, true, true)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

theorem conj_cC (p : J) : conj (cC p) = cA p := by
  obtain ⟨k, a, b⟩ := p
  cases a <;> cases b <;> simp [cC, cA, vH, vA, conj_c3, map_ofNat]

theorem conj_cA_eq_cC (p : J) : conj (cA p) = cC p := by
  rw [← conj_cC, Complex.conj_conj]

theorem adInvC : AdInv cC ComplexCasimirLeftVector ComplexCasimirRightVector := by
  intro β g
  have t := casimir_tensor_invariant (complexBilinearPart β) g.val g⁻¹.val (by simp)
  simp only [complexBilinearPart_apply] at t
  simp only [sum_eq_sum_bool_pairs, sum3, cC, ComplexCasimirLeftVector, ComplexCasimirRightVector, sc, vH, one_smul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [c3, X3, Y3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-1 / 4) * t

theorem adInv_conj {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {c : ι → ℂ} {X Y : ι → M2 𝕜} (h : AdInv c X Y) :
    AdInv (fun i => conj (c i)) X Y := by
  intro β g
  have := congrArg conj (h (β.compr₂ Complex.conjAe.toLinearMap) g)
  simpa [map_sum] using this

theorem adInvA : AdInv cA ComplexCasimirLeftVector ComplexCasimirRightVector := by
  have := adInv_conj adInvC
  simpa only [conj_cC] using this

end CasimirInvariantTensor
end GT
end
end
section
open Matrix Complex
open scoped ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
namespace CasimirInvariantTensor
section
variable {H : Type} [Group H] (j : G2 ℂ →* H) (φ : H → ℂ)

theorem lie_deriv (hc : Calc) (hs : ContDiffTwoAlong j φ) (X Y : M2 ℂ) (g : H) :
    HasDerivAt (fun t : ℝ => lie j Y φ (g * j (ex X t))) (lie j X (lie j Y φ) g) 0 := by
  have h := (((hc ℂ).2.1 (fun h => φ (g * j h)) X Y (hs g)).2.2.2 1).2
  have e : (fun t : ℝ => LR Y (fun h => φ (g * j h)) (1 * matrixExpGL X t)) = fun t => lie j Y φ (g * j (ex X t)) := by
    funext t
    simp only [lieDerivativeAlong, lie, one_mul, map_mul, MonoidHom.id_apply, mul_assoc]
    rfl
  rw [e] at h
  exact h.differentiableAt.hasDerivAt

def lieComplexCombination (s : ℂ) (X : M2 ℂ) (φ : H → ℂ) (g : H) : ℂ := (lie j X φ g + s * lie j (I • X) φ g) / 2

theorem lie_comb (u v : H → ℂ) (X : M2 ℂ) (g : H) (a : ℂ)
    (hu : HasDerivAt (fun t : ℝ => u (g * j (ex X t))) (lie j X u g) 0)
    (hv : HasDerivAt (fun t : ℝ => v (g * j (ex X t))) (lie j X v g) 0) :
    lie j X (fun h => (u h + a * v h) / 2) g = (lie j X u g + a * lie j X v g) / 2 :=
  ((hu.add (hv.const_mul a)).div_const 2).deriv

theorem lieComplexCombination_comp_apply (hc : Calc) (hs : ContDiffTwoAlong j φ) (s : ℂ) (h2 : s * s = -1) (X Y : M2 ℂ) (g : H) :
    lieComplexCombination j s X (lieComplexCombination j s Y φ) g = (lie j X (lie j Y φ) g + s * lie j X (lie j (I • Y) φ) g +
      s * lie j (I • X) (lie j Y φ) g - lie j (I • X) (lie j (I • Y) φ) g) / 4 := by
  have e : lieComplexCombination j s Y φ = fun h => (lie j Y φ h + s * lie j (I • Y) φ h) / 2 := rfl
  rw [e, lieComplexCombination, lie_comb j _ _ X g s (lie_deriv j φ hc hs X Y g) (lie_deriv j φ hc hs X _ g),
    lie_comb j _ _ (I • X) g s (lie_deriv j φ hc hs _ Y g) (lie_deriv j φ hc hs _ _ g)]
  linear_combination (lie j (I • X) (lie j (I • Y) φ) g / 4) * h2

theorem lieHol_eq : lieHol j = lieComplexCombination j (-I) := by
  funext X ψ g
  simp only [lieHol, lieComplexCombination]
  ring

theorem lieAnti_eq : lieAnti j = lieComplexCombination j I := rfl

theorem casimir_lieHol_eq_DD (hc : Calc) (hs : ContDiffTwoAlong j φ) : casimir (lieHol j) φ = DD j cC ComplexCasimirLeftVector ComplexCasimirRightVector φ := by
  funext g
  have h2 : -I * -I = -1 := by simp
  rw [lieHol_eq]
  simp only [casimir, DD, lieComplexCombination_comp_apply j φ hc hs _ h2, sum_eq_sum_bool_pairs, sum3, cC, ComplexCasimirLeftVector, ComplexCasimirRightVector, sc, vH, one_smul]
  simp only [c3, X3, Y3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem casimir_lieAnti_eq_DD (hc : Calc) (hs : ContDiffTwoAlong j φ) : casimir (lieAnti j) φ = DD j cA ComplexCasimirLeftVector ComplexCasimirRightVector φ := by
  funext g
  have h2 : I * I = -1 := by simp
  rw [lieAnti_eq]
  simp only [casimir, DD, lieComplexCombination_comp_apply j φ hc hs _ h2, sum_eq_sum_bool_pairs, sum3, cA, ComplexCasimirLeftVector, ComplexCasimirRightVector, sc, vA, one_smul]
  simp only [c3, X3, Y3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
end

theorem contDiffTwoAlong_id_of_smoothG {f : G2 ℂ → ℂ} (hf : SmoothG f) : ContDiffTwoAlong (MonoidHom.id _) f := by
  intro g
  obtain ⟨F, hF, e⟩ := hf
  refine ⟨fun x => F (fun a b => (g.val * Matrix.of x) a b), ?_, fun h => ?_⟩
  · have hl : ContDiff ℝ 2 (fun (x : Fin 2 → Fin 2 → ℂ) (a b : Fin 2) => (g.val * Matrix.of x) a b) := by
      refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply]
      fun_prop
    refine ContDiffOn.comp (t := {x | (Matrix.of x).det ≠ 0}) (hF.of_le ENat.LEInfty.out) hl.contDiffOn ?_
    intro x hx
    change (g.val * Matrix.of x).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (Matrix.isUnits_det_units g).ne_zero hx
  · change f (g * h) = _
    rw [e]
    rfl

theorem swap_sum (v : Bool → Bool → ℂ) (hv : v false true = v true false) (f : G2 ℂ → ℂ) (g : G2 ℂ) :
    ∑ p : J, c3 p.1 * v p.2.1 p.2.2 * LR (ComplexCasimirRightVector p) (LR (ComplexCasimirLeftVector p) f) g =
      ∑ p : J, c3 p.1 * v p.2.1 p.2.2 * lie (MonoidHom.id _) (ComplexCasimirLeftVector p) (lie (MonoidHom.id _) (ComplexCasimirRightVector p) f) g := by
  have hL : ∀ (X : M2 ℂ) (u : G2 ℂ → ℂ), LR X u = lie (MonoidHom.id _) X u := fun _ _ => rfl
  simp only [hL, sum_eq_sum_bool_pairs, sum3, ComplexCasimirLeftVector, ComplexCasimirRightVector, sc, one_smul, hv]
  simp only [c3, X3, Y3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem complexCasimir_invariantTensor_aux : ComplexCasimirInvariantTensor := by
  intro hc
  refine ⟨J, inferInstance, cC, cA, ComplexCasimirLeftVector, ComplexCasimirRightVector, adInvC, adInvA,
    fun H _ j φ hs => ⟨casimir_lieHol_eq_DD j φ hc hs, casimir_lieAnti_eq_DD j φ hc hs⟩, fun f hf => ⟨?_, ?_⟩⟩
  · rw [casimir_lieAnti_eq_DD _ f hc (contDiffTwoAlong_id_of_smoothG hf)]
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, conj_cC, DD]
    exact swap_sum vA rfl f g
  · rw [casimir_lieHol_eq_DD _ f hc (contDiffTwoAlong_id_of_smoothG hf)]
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, conj_cA_eq_cC, DD]
    exact swap_sum vH rfl f g

end CasimirInvariantTensor

theorem realCasimir_invariantTensor : RealCasimirInvariantTensor := CasimirInvariantTensor.realCasimir_invariantTensor_aux
theorem complexCasimir_invariantTensor : ComplexCasimirInvariantTensor := CasimirInvariantTensor.complexCasimir_invariantTensor_aux

end GT
end
end
section
open Matrix
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace PrincipalSeriesHeckeU
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp)
variable {k : Type} [NormedField k] {ι : Type} [Fintype ι]

theorem n_add (x y : k) : n x * n y = n (x + y) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem n_zero : n (0 : k) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n]

theorem d_n (ϖ : kˣ) (x : k) : diag ϖ 1 * n x = n (ϖ * x) * diag ϖ 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n, diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem n_e (ϖ : kˣ) (x : k) : n x * (diag ϖ 1)⁻¹ = (diag ϖ 1)⁻¹ * n (ϖ * x) := by
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, d_n, mul_assoc, mul_inv_cancel, mul_one]

theorem n_epow (ϖ : kˣ) (N : ℕ) (x : k) :
    n x * ((diag ϖ 1)⁻¹) ^ N = ((diag ϖ 1)⁻¹) ^ N * n ((ϖ : k) ^ N * x) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', ← mul_assoc, n_e, mul_assoc, ih, mul_assoc, ← mul_assoc ((ϖ : k) ^ N), ← pow_succ]

def IsUltrametricField (k : Type) [NormedField k] : Prop := ∀ x y : k, ‖x + y‖ ≤ max ‖x‖ ‖y‖

theorem pp {H : Type} [Group H] (ρ : Rp H) (g h : H) (y : ρ.Y) : ρ.π g (ρ.π h y) = ρ.π (g * h) y := by
  rw [map_mul]; rfl

def AtkinOperator (ρ : Rp (G2 k)) (ϖ : kˣ) (b : ι → k) : Module.End ℂ ρ.Y := ∑ i, ρ.π (n (b i) * diag ϖ 1)

theorem atkinOperator_apply (ρ : Rp (G2 k)) (ϖ : kˣ) (b : ι → k) (y : ρ.Y) :
    AtkinOperator ρ ϖ b y = ∑ i, ρ.π (n (b i) * diag ϖ 1) y := by
  simp [AtkinOperator, LinearMap.sum_apply]

theorem UOp_eq_Ul (ρ : Rp (G2 k)) (ϖ : kˣ) (b : ι → k) (y : ρ.Y) : UOp ρ ϖ b y = AtkinOperator ρ ϖ b y :=
  (atkinOperator_apply ρ ϖ b y).symm

variable {ρ : Rp (G2 k)} {ϖ : kˣ} {b : ι → k}

theorem atkinOperator_unipotent (ρ : Rp (G2 k)) (ϖ : kˣ) (b : ι → k) (x : k) (y : ρ.Y) :
    AtkinOperator ρ ϖ b (ρ.π (n x) y) = ρ.π (n (ϖ * x)) (AtkinOperator ρ ϖ b y) := by
  simp only [atkinOperator_apply, map_sum, pp]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [mul_assoc, d_n, ← mul_assoc, ← mul_assoc, n_add, n_add, add_comm]

theorem atkinOperator_pow_unipotent (ρ : Rp (G2 k)) (ϖ : kˣ) (b : ι → k) (m : ℕ) (x : k) (y : ρ.Y) :
    (AtkinOperator ρ ϖ b ^ m) (ρ.π (n x) y) = ρ.π (n ((ϖ : k) ^ m * x)) ((AtkinOperator ρ ϖ b ^ m) y) := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, atkinOperator_unipotent, ih, Module.End.mul_apply, ← mul_assoc, ← pow_succ]

theorem norm_div_le (hϖ : Unif ϖ) {x : k} (hx : ‖x‖ < 1) : ‖x / ϖ‖ ≤ 1 := by
  have h0 : 0 < ‖(ϖ : k)‖ := norm_pos_iff.2 ϖ.ne_zero
  rw [norm_div, div_le_one h0]
  exact hϖ.2 x hx

theorem nfix_Ul_of_nfix (hu : IsUltrametricField k) (hb : Reps b) (hϖ : Unif ϖ) {y : ρ.Y} (hy : NFix ρ y) :
    NFix ρ (AtkinOperator ρ ϖ b y) := by
  intro x hx
  simp only [atkinOperator_apply, map_sum, pp]
  have hball : ∀ i, ‖x + b i‖ ≤ 1 := fun i => (hu _ _).trans (max_le hx (hb.1 i))
  choose σ hσ using fun i => (hb.2 (x + b i) (hball i)).exists
  have inj : Function.Injective σ := by
    intro i j hij
    have h1 : ‖b i - b j‖ < 1 := by
      have h2 : b i - b j = (x + b i - b (σ i)) + -(x + b j - b (σ j)) := by rw [hij]; ring
      rw [h2]
      exact (hu _ _).trans_lt (max_lt (hσ i) (by rw [norm_neg]; exact hσ j))
    exact (hb.2 (b i) (hb.1 i)).unique (by simp) h1
  refine Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 inj) _ _ fun i => ?_
  have ht := norm_div_le hϖ (hσ i)
  have h3 : n x * (n (b i) * diag ϖ 1) = n (b (σ i)) * diag ϖ 1 * n ((x + b i - b (σ i)) / ϖ) := by
    rw [mul_assoc, d_n, ← mul_assoc, ← mul_assoc, n_add, n_add]
    congr 2
    field_simp
    ring
  rw [h3, ← pp, hy _ ht]

theorem nfix_Ul_pow_of_nfix (hu : IsUltrametricField k) (hb : Reps b) (hϖ : Unif ϖ) {y : ρ.Y} (hy : NFix ρ y) (m : ℕ) :
    NFix ρ ((AtkinOperator ρ ϖ b ^ m) y) := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact nfix_Ul_of_nfix hu hb hϖ ih

theorem nfix_diag_inv_pow_of_fixed_ball (hϖ : Unif ϖ) {y : ρ.Y} {N : ℕ} (hy : ∀ t : k, ‖t‖ ≤ ‖(ϖ : k)‖ ^ N → ρ.π (n t) y = y) :
    NFix ρ (ρ.π (((diag ϖ 1)⁻¹) ^ N) y) := by
  intro x hx
  rw [pp, n_epow, ← pp, hy]
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) hx

theorem nfix_diag_inv_pow_of_nfix (hϖ : Unif ϖ) {y : ρ.Y} (hy : NFix ρ y) (N : ℕ) :
    NFix ρ (ρ.π (((diag ϖ 1)⁻¹) ^ N) y) :=
  nfix_diag_inv_pow_of_fixed_ball hϖ fun t ht => hy t (ht.trans (pow_le_one₀ (norm_nonneg _) hϖ.1.le))

theorem U_e {y : ρ.Y} (hy : NFix ρ y) (hb : Reps b) :
    AtkinOperator ρ ϖ b (ρ.π (diag ϖ 1)⁻¹ y) = (Fintype.card ι : ℂ) • y := by
  simp only [atkinOperator_apply, pp, mul_inv_cancel_right]
  rw [Finset.sum_congr rfl fun i _ => hy _ (hb.1 i)]
  simp [Nat.cast_smul_eq_nsmul]

theorem U_pow_e (hb : Reps b) (hϖ : Unif ϖ) {y : ρ.Y} (hy : NFix ρ y) (N : ℕ) :
    (AtkinOperator ρ ϖ b ^ N) (ρ.π (((diag ϖ 1)⁻¹) ^ N) y) = ((Fintype.card ι : ℂ) ^ N) • y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ (AtkinOperator ρ ϖ b), Module.End.mul_apply, pow_succ', ← pp, U_e (nfix_diag_inv_pow_of_nfix hϖ hy N) hb, map_smul, ih,
      smul_smul, pow_succ']

theorem U_pow_eig {y : ρ.Y} {a : ℂ} (hy : AtkinOperator ρ ϖ b y = a • y) (m : ℕ) : (AtkinOperator ρ ϖ b ^ m) y = (a ^ m) • y := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Module.End.mul_apply, hy, map_smul, ih, smul_smul, pow_succ']

theorem pow_small (hϖ : Unif ϖ) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ m ≥ N, ‖(ϖ : k)‖ ^ m < r :=
  Filter.eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hϖ.1).eventually
    (gt_mem_nhds hr))

theorem kill (hu : IsUltrametricField k) (hb : Reps b) (hϖ : Unif ϖ) {ε : ℝ} (hε : 0 < ε) {y : ρ.Y}
    (hy : ∀ t : k, ‖t‖ < ε → ρ.π (n t) y = y) (x : k) :
    ∃ N : ℕ, ∀ m ≥ N, (AtkinOperator ρ ϖ b ^ (2 * m)) (ρ.π (((diag ϖ 1)⁻¹) ^ m) (ρ.π (n x) y - y)) = 0 := by
  obtain ⟨N₁, h₁⟩ := pow_small hϖ hε
  obtain ⟨N₂, h₂⟩ := pow_small hϖ (show 0 < (‖x‖ + 1)⁻¹ by positivity)
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  have hz : NFix ρ (ρ.π (((diag ϖ 1)⁻¹) ^ m) y) :=
    nfix_diag_inv_pow_of_fixed_ball hϖ fun t ht => hy t (ht.trans_lt (h₁ m (le_of_max_le_left hm)))
  have hz' := nfix_Ul_pow_of_nfix hu hb hϖ hz (2 * m)
  have he : ((diag ϖ 1)⁻¹) ^ m * n x = n (((ϖ : k) ^ m)⁻¹ * x) * ((diag ϖ 1)⁻¹) ^ m := by
    rw [n_epow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ϖ.ne_zero), one_mul]
  rw [map_sub, map_sub, pp, he, ← pp, atkinOperator_pow_unipotent]
  have hx : ‖(ϖ : k) ^ (2 * m) * (((ϖ : k) ^ m)⁻¹ * x)‖ ≤ 1 := by
    have h3 : (ϖ : k) ^ (2 * m) * (((ϖ : k) ^ m)⁻¹ * x) = (ϖ : k) ^ m * x := by
      have := pow_ne_zero m ϖ.ne_zero
      rw [two_mul, pow_add]
      field_simp
    rw [h3, norm_mul, norm_pow]
    have h4 := h₂ m (le_of_max_le_right hm)
    have h5 : 0 < ‖x‖ + 1 := by positivity
    calc ‖(ϖ : k)‖ ^ m * ‖x‖ ≤ (‖x‖ + 1)⁻¹ * (‖x‖ + 1) := by
          apply mul_le_mul h4.le (by linarith) (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ h5.ne'
  rw [hz' _ hx, sub_self]

omit [Fintype ι] in
theorem nonempty_of_reps (hb : Reps b) : Nonempty ι :=
  ⟨(hb.2 0 (by simp)).exists.choose⟩

theorem supercuspidal_heckeU_eigenvalue_eq_zero (hu : IsUltrametricField k) (hb : Reps b) (hϖ : Unif ϖ)
    (hsm : ∀ ξ : ρ.Y, ∃ ε : ℝ, 0 < ε ∧ ∀ t : k, ‖t‖ < ε → ρ.π (n t) ξ = ξ)
    (hs : ∀ y : ρ.Y, y ∈ Submodule.span ℂ {s | ∃ (u : k) (y' : ρ.Y), s = ρ.π (n u) y' - y'})
    {a : ℂ} (ha : UEig ρ ϖ b a) : a = 0 := by
  obtain ⟨y, hy0, hy, hay⟩ := ha
  rw [UOp_eq_Ul] at hay
  have key : ∀ s ∈ Submodule.span ℂ {s | ∃ (u : k) (y' : ρ.Y), s = ρ.π (n u) y' - y'},
      ∃ N : ℕ, ∀ m ≥ N, (AtkinOperator ρ ϖ b ^ (2 * m)) (ρ.π (((diag ϖ 1)⁻¹) ^ m) s) = 0 := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s h =>
      obtain ⟨u, y', rfl⟩ := h
      obtain ⟨ε, hε, h⟩ := hsm y'
      exact kill hu hb hϖ hε h u
    | zero => exact ⟨0, fun m _ => by simp⟩
    | add s t _ _ h₁ h₂ =>
      obtain ⟨N₁, h₁⟩ := h₁
      obtain ⟨N₂, h₂⟩ := h₂
      refine ⟨max N₁ N₂, fun m hm => ?_⟩
      rw [map_add, map_add, h₁ m (le_of_max_le_left hm), h₂ m (le_of_max_le_right hm), add_zero]
    | smul c s _ h =>
      obtain ⟨N, h⟩ := h
      exact ⟨N, fun m hm => by rw [map_smul, map_smul, h m hm, smul_zero]⟩
  obtain ⟨N, hN⟩ := key y (hs y)
  have h0 := hN (N + 1) (by omega)
  rw [two_mul, pow_add, Module.End.mul_apply, U_pow_e hb hϖ hy, map_smul, U_pow_eig hay, smul_smul] at h0
  have hq : (Fintype.card ι : ℂ) ≠ 0 := by
    have := nonempty_of_reps hb
    exact_mod_cast Fintype.card_ne_zero
  rcases smul_eq_zero.1 h0 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero _ hq)
    · exact pow_eq_zero_iff (by omega) |>.1 h
  · exact absurd h hy0
end PrincipalSeriesHeckeU
end GT
end
end
