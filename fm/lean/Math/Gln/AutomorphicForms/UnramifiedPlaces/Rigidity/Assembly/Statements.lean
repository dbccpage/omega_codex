import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.ElementaryStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction Eq1At cv)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv wl)
open GeneralLinearForms.Arcs (Bump zInf archMatrixCharacterTwist intAt muAt FarRight FinOrder IsLocal IsStd placeNormNegPow pol)
open Grand.Jacquet (RealMat realMat)

instance adelic_rat : AdeleTopologyProperties ℚ := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact ℚ
variable {n r d : ℕ}

abbrev Fn (n : ℕ) : Type := G ℚ n → ℂ
abbrev BumpFunctionData (n : ℕ) : Type := RealMat n n ℚ → ℂ
def rm (g : G ℚ n) : RealMat n n ℚ := realMat g.val
structure Bc (f : Fn n) : Prop where
  cont : Continuous f
  bdd : ∃ C, ∀ g, ‖f g‖ ≤ C
def IsContinuousCompactSupport₆ (f : Fn n) : Prop := Continuous f ∧ HasCompactSupport f
structure Au (f : Fn n) : Prop extends Bc f where
  inv : IsInvariantRationalUnipotentFromRow n f
def Flat (f : Fn n) : Prop := ∀ x g, f (blockScalarDiagonal n (zr ℚ x) * g) = f g
structure Fa (f : Fn n) : Prop extends Au f where
  flat : Flat f
def Lvl (f : Fn n) : Prop := ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M f
def Central (η : (Ad ℚ)ˣ →* ℂ) (f : Fn n) : Prop := IsChar η ∧ ∀ z g, f (blockScalarDiagonal n z * g) = η z * f g
def determinantBand (n : ℕ) (t : ℝ) : Set (G ℚ n) := {g | -lnd g ∈ Set.Icc t (t + 1)}
def slabMeasure (n : ℕ) : Measure (G ℚ n) := (qm ℚ n n).restrict {g | lnd g ∈ Set.Icc (0 : ℝ) 1}
def ip (f f' : Fn n) : ℂ := ∫ g, f g * conj (f' g) ∂slabMeasure n
def nrm (f : Fn n) : ℝ := √(∫ g, ‖f g‖ ^ 2 ∂slabMeasure n)
def whittakerFunction (f : Fn n) : Fn n := co (1 : ℚ) 0 f
def sm (β : BumpFunctionData n) (f : Fn n) : Fn n := zInf β ((1 - n) / 2) f
def Narrow (ε : ℝ) (β : BumpFunctionData n) : Prop := Bump β ∧ ∀ x ∈ tsupport β, ‖x - rm (1 : G ℚ n)‖ ≤ ε
def mass {X : Type} (μ : X →₀ ℂ) : ℝ := μ.sum fun _ c => ‖c‖
def cyc {R : Type} [CommRing R] (r : ℕ) : GL (Fin (r + 1)) R := wl (r + 1) * up r.le_succ (wl r)
def Cont (F Λ : ℂ → ℂ) : Prop := DifferentiableOn ℂ Λ {s | 1 < s.re} ∧ FarRight fun s => Λ s = F s

section
variable {v : Pl ℚ}
def Step (κ : AdicGeneralLinear v n → ℂ) : Prop := IsLocallyConstant κ ∧ HasCompactSupport κ
def ordDet (x : AdicGeneralLinear v n) : ℤ := Arcs.ordAt x.val.det
def IsIntegralAt₂ (x : AdicGeneralLinear v n) : Prop := ∀ i j, ‖x.val i j‖ ≤ 1
def absPow₂ (s : ℂ) (x : AdicGeneralLinear v n) : ℂ := (‖x.val.det‖ : ℂ) ^ s
def vol (U : Set (AdicGeneralLinear v n)) : ℝ := (muAt n v).real U
def actUp (μ : AdicGeneralLinear v r →₀ ℂ) (W : AdicGeneralLinear v (r + 1) → ℂ) : AdicGeneralLinear v (r + 1) → ℂ := act (μ.mapDomain (up r.le_succ)) W
variable (v)
def princ (n m : ℕ) : Set (AdicGeneralLinear v n) := {x | x ∈ KO v n ∧ ∀ i j, ‖(x.val - 1) i j‖ * q v ^ m ≤ 1}
def lastRowCongruence (n m : ℕ) : Set (AdicGeneralLinear v n) := {x | x ∈ KO v n ∧ ∀ i j : Fin n, i.val + 1 = n → ‖(x.val - 1) i j‖ * q v ^ m ≤ 1}
def lastColumnCongruence (n m : ℕ) : Set (AdicGeneralLinear v n) := {x | x ∈ KO v n ∧ ∀ i j : Fin n, j.val + 1 = n → ‖(x.val - 1) i j‖ * q v ^ m ≤ 1}
def IsFixedByLocalSet (U : Set (AdicGeneralLinear v n)) (f : Fn n) : Prop := ∀ x ∈ U, ∀ g, f (g * finitePlaceEmbedding v x) = f g
def Sph (f : Fn n) : Prop := IsFixedByLocalSet v (KO v n) f
def IsSphericalForBlock (f : Fn (r + 1)) : Prop := ∀ x ∈ KO v r, ∀ g, f (g * finitePlaceEmbedding v (up r.le_succ x)) = f g
def convolutionAt (κ : AdicGeneralLinear v n → ℂ) (f : Fn n) : Fn n := fun g => intAt fun x : AdicGeneralLinear v n => κ x * f (g * finitePlaceEmbedding v x)
def actAt (μ : AdicGeneralLinear v n →₀ ℂ) (f : Fn n) : Fn n := act (μ.mapDomain (finitePlaceEmbedding v)) f
def blockAction (μ : AdicGeneralLinear v r →₀ ℂ) (f : Fn (r + 1)) : Fn (r + 1) := actAt v (μ.mapDomain (up r.le_succ)) f
def loc (f : Fn n) (g : G ℚ n) (x : AdicGeneralLinear v n) : ℂ := whittakerFunction f (g * finitePlaceEmbedding v x)
def IsSph (a : Multiset ℂ) (W : AdicGeneralLinear v (r + 1) → ℂ) : Prop := IsLocalWhittakerFunction v W ∧ Fix v (.id _) (KO v (r + 1)) W ∧ ∀ g, Eq1At v (.id _) a W g
end
def SphOff (S : Finset (Pl ℚ)) (f : Fn n) : Prop := ∀ v ∉ S, Sph v f
def Level (S : Finset (Pl ℚ)) (m₀ : ℕ) (w : Pl ℚ) (m : ℕ) (f : Fn n) : Prop :=
  (∀ v ∈ S, IsFixedByLocalSet v (princ v n m₀) f) ∧ IsFixedByLocalSet w (princ w n m) f ∧ SphOff (insert w S) f

structure St_local : Prop where
  un : ∀ S : Set (Pl ℚ), IsUnramifiedCharacterOff (1 : ℚ) S
  dual : ∀ (v : Pl ℚ) (y : v.adicCompletion ℚ), (∀ x, ‖x‖ ≤ 1 → psi (RankinSelbergDefinitions.ev v (y * x)) = 1) ↔ ‖y‖ ≤ 1
  self : ∀ v : Pl ℚ, RamanujanBound.Change.SelfDual (RamanujanBound.Change.localAdditiveCharacter₂ 1 v)
  grp : ∀ v n m, ∀ U ∈ [princ v n m, lastRowCongruence v n m, lastColumnCongruence v n m], IsCompact U ∧ IsOpen U ∧ (∃ K : Subgroup (AdicGeneralLinear v n), ↑K = U) ∧ 1 ≤ vol U * q v ^ (n * n * m)
  row : ∀ v n m, 1 ≤ vol (lastRowCongruence v n m) * q v ^ (n * m)
  nhds : ∀ (v : Pl ℚ) n, ∀ U ∈ 𝓝 (1 : AdicGeneralLinear v n), ∃ m, princ v n m ⊆ U
  lvl : ∀ n (f : Fn n), Continuous f → (Lvl f ↔ ∃ S m, SphOff S f ∧ ∀ v ∈ S, IsFixedByLocalSet v (princ v n m) f)
  step : ∀ (v : Pl ℚ) n (κ : AdicGeneralLinear v n → ℂ), Step κ → (∃ m, ∀ f, IsFixedByLocalSet v (princ v n m) (convolutionAt v κ f)) ∧
    ∀ m, ∃ μ : AdicGeneralLinear v n →₀ ℂ, (∀ x ∈ μ.support, κ x ≠ 0) ∧ ∀ W : AdicGeneralLinear v n → ℂ, Fix v (.id _) (princ v n m) W → ∀ g, (intAt fun x : AdicGeneralLinear v n => κ x * W (g * x)) = act μ W g
  wh : ∀ (v : Pl ℚ) (r : ℕ) (f : Fn (r + 1)) (g : G ℚ (r + 1)), Au f → gv v g = 1 → IsLocalWhittakerFunction v (loc v f g) ∧ ∀ a, Sat v f a → IsSph v a (loc v f g)

def IsOp (Ω : Set (G ℚ n)) (L : ℝ) (T : Fn n → Fn n) : Prop := ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (κ : X → ℂ) (j : X → G ℚ n),
  SFinite ν ∧ Integrable κ ν ∧ Measurable j ∧ (∀ x, κ x ≠ 0 → j x ∈ Ω) ∧ ∫ x, ‖κ x‖ ∂ν ≤ L ∧ T = cv ν κ j
structure OperatorProperties (Ω : Set (G ℚ n)) (L : ℝ) (T : Fn n → Fn n) : Prop where
  keep : ∀ f, (Bc f → Bc (T f)) ∧ (Au f → Au (T f)) ∧ (Fa f → Fa (T f)) ∧ (Bc f → IsCuspidalFunction₂ f → IsCuspidalFunction₂ (T f))
  lin : ∀ (c : ℂ) f f', Bc f → Bc f' → T (c • f + f') = c • T f + T f'
  sum : ∀ (ι : Type) (s : Finset ι) (c : ι → ℂ) (f : ι → Fn n), (∀ i ∈ s, Bc (f i)) → T (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • T (f i)
  le : ∀ f g (A : ℝ), 0 ≤ A → (∀ x ∈ Ω, ‖f (g * x)‖ ≤ A) → ‖T f g‖ ≤ L * A
  nrm_le : ∀ f, Fa f → nrm (T f) ≤ L * nrm f
  whittakerFunctionComm : ∀ f, Bc f → whittakerFunction (T f) = T (whittakerFunction f)
  right : ∀ y, (∀ x ∈ Ω, Commute x y) → ∀ f g, T f (g * y) = T (fun h => f (h * y)) g
  comm : ∀ Ω' L' T', IsOp Ω' L' T' → (∀ x ∈ Ω, ∀ y ∈ Ω', Commute x y) → ∀ f, Bc f → T (T' f) = T' (T f)
structure HilbertSpaceProperties (n : ℕ) : Prop where
  fin : IsFiniteMeasure (slabMeasure n)
  zero : ∀ f : Fn n, Fa f → nrm f = 0 → f = 0
  right : ∀ f : Fn n, Fa f → ∀ y, ∫ g, f (g * y) ∂slabMeasure n = ∫ g, f g ∂slabMeasure n
  integralDeterminantBandEq : ∀ f : Fn n, Fa f → ∀ t, ∫ g in determinantBand n t, f g ∂qm ℚ n n = ∫ g, f g ∂slabMeasure n
  emb : ∃ e : Fn n → Lp ℂ 2 (slabMeasure n), ∀ (c : ℂ) f f', Fa f → Fa f' → Fa (c • f + f') ∧ e (c • f + f') = c • e f + e f' ∧ ip f f' = inner ℂ (e f') (e f) ∧ nrm f = ‖e f‖
  cpt : ∀ Ω : Set (G ℚ n), IsCompact Ω → ∃ C : ℝ, ∀ f, Fa f → ∫ g in Ω, ‖f g‖ ^ 2 ∂Measure.haar ≤ C * nrm f ^ 2
  op : ∀ (Ω : Set (G ℚ n)) L T, IsOp Ω L T → OperatorProperties Ω L T
  opInf : ∀ β : BumpFunctionData n, Bump β → ∀ x : ℝ, ∃ L, ∀ (β' : BumpFunctionData n) (s : ℂ), Bump β' → (∀ y, ‖β' y‖ ≤ ‖β y‖) → |s.re| ≤ x → IsOp {g | IsTrivialOff ∅ g ∧ rm g ∈ tsupport β} L (zInf β' s)
  opAt : ∀ (v : Pl ℚ) (κ : AdicGeneralLinear v n → ℂ), Integrable κ (muAt n v) → IsOp (finitePlaceEmbedding v '' Function.support κ) (∫ x, ‖κ x‖ ∂muAt n v) (convolutionAt v κ)
  opAct : ∀ μ : G ℚ n →₀ ℂ, IsOp (μ.support : Set (G ℚ n)) (mass μ) (act μ)
  adjInf : ∀ β : BumpFunctionData n, Bump β → ∃ β' : BumpFunctionData n, Bump β' ∧ (∀ g, β' (rm g) = conj (β (rm g⁻¹))) ∧ ∀ f f', Fa f → Fa f' → ip (sm β f) f' = ip f (sm β' f')
  adjAt : ∀ (v : Pl ℚ) (κ : AdicGeneralLinear v n → ℂ) f f', Step κ → Fa f → Fa f' → ip (convolutionAt v κ f) f' = ip f (convolutionAt v (fun x => conj (κ x⁻¹)) f')
  existsApproximateIdentity : ∃ β : ℕ → BumpFunctionData n, (∀ i, Bump (β i)) ∧ (∀ ε > 0, ∀ᶠ i in atTop, Narrow ε (β i)) ∧ (∀ i, IsOp {g | IsTrivialOff ∅ g} 1 (sm (β i))) ∧
    ∀ f : Fn n, Continuous f → ∀ g, Tendsto (fun i => sm (β i) f g) atTop (𝓝 (f g))
def HilbertPeterssonConvolutionStatement : Prop := ∀ n ≥ (1 : ℕ), HilbertSpaceProperties n
def SobolevTypeConvolutionSupBound : Prop := ∀ n ≥ (1 : ℕ), ∀ (β : BumpFunctionData n) (Ω : Set (G ℚ n)) (x : ℝ), Bump β → IsCompact Ω → ∃ C : ℝ, ∀ (β' : BumpFunctionData n) (s : ℂ) T (U : ∀ v : Pl ℚ, Set (AdicGeneralLinear v n)) f,
  Bump β' → (∀ y, ‖β' y‖ ≤ ‖β y‖) → s.re = x → Fa f → SphOff T f → (∀ v ∈ T, IsOpen (U v) ∧ U v ⊆ KO v n ∧ IsFixedByLocalSet v (U v) f) →
  ∀ g ∈ Ω, ‖zInf β' s f g‖ ^ 2 * ∏ v ∈ T, vol (U v) ≤ C * nrm f ^ 2

structure Mem (a : Sys ℚ) (φ : Fn n) : Prop extends Fa φ where
  cu : IsCuspidalFunction₂ φ
  lvl : Lvl φ
  sat : ∀ᶠ v in cofinite, Sat v φ (a v)
structure Class (n : ℕ) where
  sat : Sys ℚ
  ex : ∃ φ : Fn n, φ ≠ 0 ∧ Mem sat φ
  sph : ∀ v (φ : Fn n), φ ≠ 0 → Mem sat φ → Sph v φ → Sat v φ (sat v)
  ram : ∀ v, sat v ≠ 0 → ∃ φ : Fn n, φ ≠ 0 ∧ Mem sat φ ∧ Sph v φ
namespace Class
variable (σ : Class n)
def Has (φ : Fn n) : Prop := Mem σ.sat φ
def tr (v : Pl ℚ) : ℂ := (σ.sat v).sum
def al (v : Pl ℚ) (i : Fin n) : ℂ := (σ.sat v).toList.getD i 0
def Unr (S : Finset (Pl ℚ)) : Prop := ∃ φ, φ ≠ 0 ∧ σ.Has φ ∧ SphOff S φ
def Depth (v : Pl ℚ) (m : ℕ) : Prop := ∃ φ, φ ≠ 0 ∧ σ.Has φ ∧ IsFixedByLocalSet v (princ v n m) φ
def LevelCondition (S : Finset (Pl ℚ)) (m : ℕ) : Prop := σ.Unr S ∧ ∀ v ∈ S, σ.Depth v m
end Class
structure CuspidalClassProperties (σ : Class n) : Prop where
  sub : ∃ V : Submodule ℂ (Fn n), ∀ φ, φ ∈ V ↔ σ.Has φ
  keep : ∀ φ, σ.Has φ → (∀ y, σ.Has fun g => φ (g * y)) ∧ (∀ μ, σ.Has (act μ φ)) ∧ (∀ β s, Bump β → σ.Has (zInf β s φ)) ∧ ∀ v κ, Step κ → σ.Has (convolutionAt v κ φ)
  ext : ∀ σ' : Class n, σ.sat =ᶠ[cofinite] σ'.sat → σ = σ'
  orth : ∀ (σ' : Class n) φ φ', σ ≠ σ' → σ.Has φ → σ'.Has φ' → ip φ φ' = 0
  cen : ∃ η, ∀ φ, σ.Has φ → Central η φ
  unit : ∀ v, (∀ z ∈ σ.sat v, ‖z‖ = 1) ∧ (σ.sat v ≠ 0 → (σ.sat v).card = n)
  form : ∀ φ, φ ≠ 0 → σ.Has φ → ∃ (pos : 0 < n) (h : RamanujanSelberg.IsCuspForm φ), ∀ φ' : Fn n, WhittakerRays.InCuspidalClass ⟨n, pos, φ, h⟩ φ' ↔ φ' ≠ 0 ∧ σ.Has φ'
  arcs : ∀ φ, (σ.Has φ ↔ Arcs.InClass σ.al φ) ∧ ∀ T, σ.Has φ → SphOff T φ → Grand.Cusp.IsForm T σ.al φ
def St_class : Prop := ∀ n ≥ (1 : ℕ), (∀ σ : Class n, CuspidalClassProperties σ) ∧ ∀ a (φ : Fn n), φ ≠ 0 → Mem a φ → ∃ σ : Class n, σ.Has φ ∧ σ.sat =ᶠ[cofinite] a
def St_dense : Prop := ∀ n ≥ (1 : ℕ), ∀ f : Fn n, Fa f → IsCuspidalFunction₂ f → ∀ ε > (0 : ℝ), ∃ (F : Finset (Class n)) (φ : Class n → Fn n), (∀ σ : Class n, σ.Has (φ σ)) ∧ nrm (f - ∑ σ ∈ F, φ σ) ≤ ε
def Dec (Φ : Fn n) (φ : Class n → Fn n) : Prop := (∀ σ : Class n, σ.Has (φ σ)) ∧ TendstoUniformly (fun F : Finset (Class n) => ∑ σ ∈ F, φ σ) Φ atTop
structure SpectralDecompositionProperties (Φ : Fn n) (φ : Class n → Fn n) : Prop where
  fa : Fa Φ
  innerProductComponentEq : ∀ (σ : Class n) ψ, σ.Has ψ → ip (φ σ) ψ = ip Φ ψ
  bessel : ∀ F : Finset (Class n), ∑ σ ∈ F, nrm (φ σ) ^ 2 ≤ nrm Φ ^ 2
  uniq : ∀ φ', Dec Φ φ' → φ' = φ
  fix : ∀ v U, IsFixedByLocalSet v U Φ → ∀ σ, IsFixedByLocalSet v U (φ σ)
  inf : ∀ β, Bump β → Dec (sm β Φ) fun σ => sm β (φ σ)
  fin : ∀ μ, Dec (act μ Φ) fun σ => act μ (φ σ)
def St_dec : Prop := ∀ n ≥ (1 : ℕ), ∀ (Φ : Fn n) φ, Dec Φ φ → SpectralDecompositionProperties Φ φ
def St_proj : Prop := ∀ n ≥ (1 : ℕ), ∀ (Φ : Fn n) β, Fa Φ → IsCuspidalFunction₂ Φ → Lvl Φ → Bump β → ∃ φ, Dec (sm β Φ) φ

def hor (F : Fn (r + 1)) (t : ℝ) : ℂ := ∫ h in determinantBand r t, avg (fun y : Fin r → Ad ℚ => F (RankinSelbergDefinitions.col r y * up r.le_succ h)) ∂qm ℚ r r
def eis (Ψ : (Fin n → Ad ℚ) → ℝ) (g : G ℚ n) : ℝ := Real.exp (lnd g) * ∑' ξ : NonzeroVector ℚ n, Ψ (ra ξ.1 ᵥ* g.val)
def MirabolicUnfolding₂ : Prop := ∀ r ≥ (1 : ℕ), (∀ᵐ x ∂muP ℚ (Fin (r + 1)), ∃ g : G ℚ (r + 1), lastRow₄ g = x) ∧ ∃ κ > (0 : ℝ), ∀ (F : Fn (r + 1)) t, Au F →
  ∃ m : (Fin (r + 1) → Ad ℚ) → ℂ, Measurable m ∧ (∀ y : G ℚ (r + 1), m (lastRow₄ y) = hor (fun g => F (g * y)) (t + lnd y)) ∧
    ∀ Ψ : (Fin (r + 1) → Ad ℚ) → ℝ, Continuous Ψ → HasCompactSupport Ψ → 0 ≤ Ψ →
      ∫ g in determinantBand (r + 1) t, F g * eis Ψ g ∂qm ℚ (r + 1) (r + 1) = κ * ∫ x, Ψ x * m x ∂muP ℚ (Fin (r + 1))
def rowBump (M : (Ad ℚ)ˣ) (b : (Fin n → EE ℚ) → ℝ) (x : Fin n → Ad ℚ) : ℝ :=
  if ∀ i v, ‖pv v (x i - lastRow₄ (1 : G ℚ n) i)‖ ≤ ‖pv v M.val‖ then b fun i => pinf (x i - lastRow₄ (1 : G ℚ n) i) else 0
def St_poisson : Prop := ∀ n ≥ (2 : ℕ), ∃ C : ℕ, 0 < C ∧ ∀ M : (Ad ℚ)ˣ, IsModulus₂ Set.univ M → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∃ b : (Fin n → EE ℚ) → ℝ, 0 ≤ b ∧ (∀ x, b x ≠ 0 → ‖x‖ ≤ ε) ∧
  Continuous (rowBump M b) ∧ HasCompactSupport (rowBump M b) ∧ ∫ x, rowBump M b x ∂muP ℚ (Fin n) = 1 ∧ ∀ t ≥ (0 : ℝ), IntegrableOn (eis (rowBump M b)) (determinantBand n t) (qm ℚ n n) ∧
    ∫ g in determinantBand n t, |eis (rowBump M b) g - 1| ∂qm ℚ n n ≤ C * (Real.exp (-ln M) / ε) ^ C * Real.exp (-t / C)
structure Tame (S : Finset (Pl ℚ)) (D : ℝ) (f : Fn n) : Prop where
  lvl : ∃ M, IsModulus₂ (S : Set (Pl ℚ)) M ∧ Lev Set.univ M f ∧ Real.exp (-ln M) ≤ D
  le : ∀ g, ‖f g‖ ≤ D
  lip : ∀ g (x : GL (Fin n) (EE ℚ)), ‖f (g * jE x) - f g‖ ≤ D * ‖x.val - 1‖
def St_horo : Prop := ∀ r ≥ (1 : ℕ), ∀ S, ∃ κ > (0 : ℝ), ∃ C : ℕ, 0 < C ∧ ∀ (F : Fn (r + 1)) η D, Fa F → Central η F → Tame S D F → ∀ t ≥ (0 : ℝ),
  ‖hor F t - κ * ∫ g, F g ∂slabMeasure (r + 1)‖ ≤ C * D ^ C * Real.exp (-t / C)
def whittakerPair (φ φ' : Fn (r + 1)) (h : G ℚ r) : ℂ := whittakerFunction φ (up r.le_succ h) * conj (whittakerFunction φ' (up r.le_succ h))
def ParsevalFormula : Prop := ∀ r ≥ (1 : ℕ), ∀ (φ φ' : Fn (r + 1)) t, Au φ → IsCuspidalFunction₂ φ → Au φ' → IsCuspidalFunction₂ φ' →
  IntegrableOn (whittakerPair φ φ') (determinantBand r t) (qm ℚ r 0) ∧ hor (fun g => φ g * conj (φ' g)) t = ∫ h in determinantBand r t, whittakerPair φ φ' h ∂qm ℚ r 0
def St_apart : Prop := ∀ r ≥ (1 : ℕ), ∀ (v : Pl ℚ) η (φ φ' : Fn (r + 1)), (∀ f ∈ [φ, φ'], Fa f ∧ IsCuspidalFunction₂ f ∧ Lvl f ∧ Central η f) →
  (∀ g g' (x : AdicGeneralLinear v r), gv v g = 1 → gv v g' = 1 → loc v φ g (up r.le_succ x) * loc v φ' g' (up r.le_succ x) = 0) → ip φ φ' = 0
def Capelli (z : Class n → Fin d → ℂ) : Prop := ∀ (β : BumpFunctionData n) i, Bump β → ∃ β', Bump β' ∧ tsupport β' ⊆ tsupport β ∧ ∀ (σ : Class n) φ, σ.Has φ → sm β' φ = z σ i • sm β φ
def Weight (S : Finset (Pl ℚ)) (𝒜 : Fn r) : Prop := Continuous 𝒜 ∧ 𝒜 1 = 1 ∧ ∃ K : Set (G ℚ r), IsCompact K ∧ ∀ h, IsTrivialOff (S : Set (Pl ℚ)) h → 𝒜 h ≠ 0 → ∃ y : G ℚ r, ∃ x ∈ K, Uni y ∧ h = y * x
def Shape (S : Finset (Pl ℚ)) (𝒜 : Fn r) (φ : Fn (r + 1)) : Prop := SphOff S φ ∧ ∀ h, IsTrivialOff (S : Set (Pl ℚ)) h → whittakerFunction φ (up r.le_succ h) = 𝒜 h * whittakerFunction φ 1
def St_vec : Prop := ∀ r ≥ (1 : ℕ), ∃ (d : ℕ) (z : Class (r + 1) → Fin d → ℂ), Capelli z ∧ ∀ S, ∃ (𝒜 : Fn r) (C : ℝ), Weight S 𝒜 ∧ ∀ (σ : Class (r + 1)) (m : ℕ), σ.LevelCondition S m →
  ∃ φ D, σ.Has φ ∧ Shape S 𝒜 φ ∧ Tame S D φ ∧ 1 ≤ D * ‖whittakerFunction φ 1‖ ∧ D ≤ Real.exp (C * (1 + m + Real.log (size (z σ))))
def St_rankin : Prop := ∀ r ≥ (1 : ℕ), ∃ S₁, ∀ S ⊇ S₁, ∀ 𝒜 : Fn r, Weight S 𝒜 → ∃ C : ℝ, ∀ (σ σ' : Class (r + 1)) φ φ', σ.Has φ → σ'.Has φ' → Shape S 𝒜 φ → Shape S 𝒜 φ' →
  (∀ h, whittakerPair φ φ' h ≠ 0 → lnd h ≤ C) ∧ ∀ s ∈ Set.Ioc (1 : ℝ) 2, Integrable (fun h => whittakerPair φ φ' h * Real.exp ((s - 1) * lnd h)) (qm ℚ r 0) →
    ‖whittakerFunction φ 1‖ * ‖whittakerFunction φ' 1‖ * Real.exp (pair (fun v : Pl ℚ => q v) s σ.tr σ'.tr) ≤ C * ‖∫ h, whittakerPair φ φ' h * Real.exp ((s - 1) * lnd h) ∂qm ℚ r 0‖
def St_convex : Prop := ∀ r ≥ (1 : ℕ), ∃ (d : ℕ) (z : Class (r + 1) → Fin d → ℂ), Capelli z ∧ ∀ S, ∃ C : ℝ, ∀ (σ σ' : Class (r + 1)) (m : ℕ), σ ≠ σ' → σ.LevelCondition S m → σ'.LevelCondition S m → ∀ s ∈ Set.Ioc (1 : ℝ) 2,
  pair (fun v : Pl ℚ => q v) s σ.tr σ'.tr ≤ C * (1 + m + Real.log (size (z σ)) + Real.log (size (z σ')))

def kv (v : Pl ℚ) (c : ℕ → ℂ) : ℕ → AdicGeneralLinear v r → ℂ
  | 0, g => if g ∈ KO v r then 1 else 0
  | i + 1, g => intAt fun x : AdicGeneralLinear v r => if IsIntegralAt₂ x then c i ^ (ordDet x).toNat * kv v c i (x⁻¹ * g) else 0
structure Cut (r : ℕ) where
  B : BumpFunctionData r
  bump : Bump B
  κ : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ
  step : ∀ v, Step (κ v)
abbrev Coef : Type := ℕ → Pl ℚ → ℂ
def Circ (S : Finset (Pl ℚ)) (c : Coef) : Prop := ∀ i, ∀ v ∉ S, ‖c i v‖ = 1
def Disc (S : Finset (Pl ℚ)) (c : Coef) : Prop := ∀ i, ∀ v ∉ S, ‖c i v‖ ≤ 1
def only (w : Pl ℚ) (c : Coef) : Coef := fun i v => if v = w then c i v else 0
def listB (r : ℕ) (c : Coef) (v : Pl ℚ) : Multiset ℂ := (Multiset.range (r + 1)).map fun i => conj (c i v)
def ker (S : Finset (Pl ℚ)) (K : Cut r) (c : Coef) (h : G ℚ r) : ℂ := K.B (rm h) * ∏ᶠ v, if v ∈ S then K.κ v (gv v h) else kv v (c · v) (r + 1) (gv v h)
def zeta (S : Finset (Pl ℚ)) (K : Cut r) (c : Coef) (F : Fn r) (s : ℂ) : ℂ := ∫ h, ker S K c h * cexp (s * lnd h) * F h ∂Measure.haar
def zI (S : Finset (Pl ℚ)) (K : Cut r) (c : Coef) (Φ : Fn (r + 1)) (s : ℂ) : ℂ := zeta S K c (fun h => whittakerFunction Φ (up r.le_succ h)) (s - 1 + r / 2)
def eulerFactorCoeff (v : Pl ℚ) (c : ℕ → ℂ) (j : ℕ) (W : AdicGeneralLinear v (r + 1) → ℂ) : ℂ :=
  (q v ^ ((j : ℝ) * (1 - r / 2)) : ℝ) * intAt fun h : AdicGeneralLinear v r => if ordDet h = j then kv v c (r + 1) h * W (up r.le_succ h) else 0
structure KvApi (r : ℕ) (v : Pl ℚ) (c : ℕ → ℂ) (i : ℕ) : Prop where
  inv : ∀ x ∈ KO v r, kv v c i x = 1 ∧ ∀ g : AdicGeneralLinear v r, kv v c i (x * g) = kv v c i g ∧ kv v c i (g * x) = kv v c i g
  supp : ∀ g : AdicGeneralLinear v r, kv v c i g ≠ 0 → IsIntegralAt₂ g
  step : ∀ j : ℤ, Step fun g : AdicGeneralLinear v r => if ordDet g = j then kv v c i g else 0
  scale : ∀ (X : ℂ) (g : AdicGeneralLinear v r), kv v (fun l => X * c l) i g = X ^ (ordDet g).toNat * kv v c i g
  part : ∀ (e : ℕ) (F : AdicGeneralLinear v r → ℂ), Continuous F → (intAt fun g : AdicGeneralLinear v r => if ordDet g = e then kv v c (i + 1) g * F g else 0) =
    ∑ j ∈ Finset.range (e + 1), c i ^ j * intAt fun x : AdicGeneralLinear v r => if IsIntegralAt₂ x ∧ ordDet x = j then intAt fun g : AdicGeneralLinear v r => if ordDet g = (e - j : ℕ) then kv v c i g * F (x * g) else 0 else 0
  int : (∀ l, ‖c l‖ ≤ 1) → ∀ s : ℂ, r + 1 ≤ s.re → Integrable (fun g : AdicGeneralLinear v r => kv v c i g * absPow₂ s g) (muAt r v) ∧
    ∀ F : AdicGeneralLinear v r → ℂ, Continuous F → (∃ C, ∀ g, ‖F g‖ ≤ C) → (intAt fun g : AdicGeneralLinear v r => kv v c (i + 1) g * absPow₂ s g * F g) =
      intAt fun x : AdicGeneralLinear v r => if IsIntegralAt₂ x then c i ^ (ordDet x).toNat * absPow₂ s x * intAt fun g : AdicGeneralLinear v r => kv v c i g * absPow₂ s g * F (x * g) else 0
def GodementJacquetKernelStatement : Prop := ∀ r ≥ (1 : ℕ), ∀ v c i, KvApi r v c i
def St_ker : Prop := ∀ r ≥ (1 : ℕ), ∀ S (K : Cut r) c, Disc S c → Continuous (ker S K c) ∧ HasCompactSupport (ker S K 0) ∧ (∃ C, ∀ h, ker S K c h ≠ 0 → lnd h ≤ C) ∧
  (∀ t : ℝ, ∃ Ω, IsCompact Ω ∧ ∀ h, ker S K c h ≠ 0 → t ≤ lnd h → h ∈ Ω) ∧ ∀ s : ℂ, r + 1 ≤ s.re → Integrable (fun h => ker S K c h * cexp (s * lnd h)) Measure.haar
def St_euler : Prop := ∀ r ≥ (1 : ℕ), ∀ T c (B : BumpFunctionData r) (κ : ∀ v : Pl ℚ, AdicGeneralLinear v r → ℂ) (F : Fn r) (e : Pl ℚ → ℂ) (E s : ℂ), Disc T c → Bump B → Bc F → SphOff T F → r + 1 ≤ s.re →
  (∀ v ∈ T, Continuous (κ v) ∧ Integrable (fun x => κ v x * absPow₂ s x) (muAt r v)) →
  (∀ v ∉ T, κ v = kv v (c · v) (r + 1) ∧ ∀ g, gv v g = 1 → convolutionAt v (fun x => κ v x * absPow₂ s x) F g = e v * F g) → HasProd (fun v => if v ∈ T then 1 else e v) E →
  ∫ h, B (rm h) * (∏ᶠ v, κ v (gv v h)) * cexp (s * lnd h) * F h ∂Measure.haar = E * zInf B (s - (r - 1) / 2) (T.toList.foldr (fun v => convolutionAt v fun x => κ v x * absPow₂ s x) F) 1
def St_only : Prop := ∀ r ≥ (1 : ℕ), ∀ S (K : Cut r) (Φ : Fn (r + 1)), Au Φ → Differentiable ℂ (zI S K 0 Φ) ∧ ∀ c, Disc S c → ∀ w ∉ S, ∀ ψ : ℕ → Fn (r + 1),
  (∀ j, Au (ψ j) ∧ IsSphericalForBlock w (ψ j) ∧ ∀ g, gv w g = 1 → eulerFactorCoeff w (c · w) j (loc w Φ g) = whittakerFunction (ψ j) g) →
  ∀ s : ℂ, r + 2 ≤ s.re → HasSum (fun j => qs w s ^ j * zI S K 0 (ψ j) s) (zI S K (only w c) Φ s)

def slice (t : ℝ) (f : Fn n) : Fn n := fun g => f (blockScalarDiagonal n (zr ℚ ((t - lnd g) / n)) * g)
def Test (𝒯 : Set (Class r)) (f : Fn r) : Prop := Au f ∧ IsCuspidalFunction₂ f ∧ ∀ t, ∀ τ ∉ 𝒯, ∀ φ, τ.Has φ → ip (slice t f) φ = 0
def den (S : Finset (Pl ℚ)) (y : Fin r → Ad ℚ) : ℝ := ∏ᶠ v, if v ∈ S then 1 else max 1 ‖fun i => pv v (y i)‖
def rowOmega (S : Finset (Pl ℚ)) (y : Fin r → Ad ℚ) : ℕ := {v | v ∉ S ∧ 1 < ‖fun i => pv v (y i)‖}.ncard
def Within (S : Finset (Pl ℚ)) (R : ℝ) (y : Fin r → Ad ℚ) : Prop := ∀ i, ‖pinf (y i)‖ ≤ R ∧ ∀ v ∈ S, ‖pv v (y i)‖ ≤ R
def TamagawaIdentity : Prop := ∀ r ≥ (1 : ℕ), ∀ (v : Pl ℚ) (τ : Class r) β g (c : ℕ → ℂ) φ (s : ℂ), IsLocal v τ.al β g → (∀ i, ‖c i‖ = 1) → τ.Has φ → Sph v φ → r + 1 ≤ s.re →
  (∏ i ∈ Finset.range (r + 1), pol β (c i * placeNormNegPow v s)) • convolutionAt v (fun x => kv v c (r + 1) x * absPow₂ (s + (r - 1) / 2) x) φ = φ
def St_gauss : Prop := ∀ r ≥ (1 : ℕ), ∃ C₀ : ℝ, ∀ (v : Pl ℚ) (τ : Class r) β g (c : ℕ → ℂ) (y : Fin r → v.adicCompletion ℚ) (e : ℕ), IsLocal v τ.al β g → (∀ i, ‖c i‖ = 1) → ‖y‖ ≤ q v ^ e →
  ∃ (N : ℕ) (κ : ℕ → AdicGeneralLinear v r → ℂ), (∀ j, Step (κ j)) ∧ ∀ φ, τ.Has φ → (∀ j < N, IsFixedByLocalSet v (lastRowCongruence v r e) (convolutionAt v (κ j) φ)) ∧
    (∀ s : ℂ, r + 1 ≤ s.re → (∏ i ∈ Finset.range (r + 1), pol β (c i * placeNormNegPow v s)) •
      convolutionAt v (fun x => kv v c (r + 1) x * psi (RankinSelbergDefinitions.ev v (lastRow₄ x ⬝ᵥ y)) * absPow₂ (s + (r - 1) / 2) x) φ = ∑ j ∈ Finset.range N, placeNormNegPow v s ^ j • convolutionAt v (κ j) φ) ∧
    ∀ A : ℕ, r + 3 ≤ A → ∀ s s' : ℂ, s.re = 1 / 2 - A → s'.re = s.re →
      nrm (∑ j ∈ Finset.range N, placeNormNegPow v s ^ j • convolutionAt v (κ j) φ) ≤ C₀ * ‖g (placeNormNegPow v s')‖ ^ (r + 1) * (q v ^ e) ^ ((r + 1) * A - r / 2 : ℝ) * nrm φ
def St_low : Prop := ∀ r ≥ (1 : ℕ), ∀ (v : Pl ℚ) (m A : ℕ), r + 3 ≤ A → ∃ c > (0 : ℝ), ∀ (τ : Class r) β g (s : ℂ), IsLocal v τ.al β g → τ.Depth v m → s.re = 1 / 2 - A → c ≤ ‖g (placeNormNegPow v s)‖
def St_infty : Prop := ∀ r ≥ (1 : ℕ), ∀ B : BumpFunctionData r, Bump B → ∀ᶠ A : ℕ in atTop, ∃ (C : ℝ) (N : ℕ), ∀ (τ : Class r) (β : Sys ℚ) (g : Pl ℚ → ℂ → ℂ) L (T : Finset (Pl ℚ)) φ (ξ : Matrix (Fin r) (Fin r) (Ad ℚ)) (s s' : ℂ),
  (∀ v, IsLocal v τ.al (β v) (g v)) → IsStd β L → τ.Has φ → T.Nonempty → SphOff T φ → s.re = 1 / 2 - A → s'.re = s.re → |s'.im - s.im| ≤ 1 →
  ‖L s' * ∏ v ∈ T, g v (placeNormNegPow v s')‖ * nrm (zInf (archMatrixCharacterTwist B ξ) s φ) ^ 2 ≤ C * (1 + ‖realMat ξ‖) ^ N * nrm φ ^ 2
def St_fourier : Prop := ∀ r ≥ (1 : ℕ), ∀ (B : BumpFunctionData r) (m : ℕ), Bump B → ∃ β : BumpFunctionData r, Bump β ∧ ∀ (R x : ℝ) (N : ℕ), ∃ C : ℝ, ∀ (ξ₀ : Matrix (Fin r) (Fin r) (Ad ℚ)) (s : ℂ) (F : Fn r) g (M : ℝ),
  ‖realMat ξ₀‖ ≤ R → s.re = x → Bc F → Flat F →
  (∀ l : List (Matrix (Fin r) (Fin r) (Ad ℚ)), l.length = m + 1 → ‖l.foldr (fun ξ (f : Fn r) => zInf (archMatrixCharacterTwist β ξ) s f) F g‖ ≤ M * (l.map fun ξ => (1 + ‖realMat ξ‖) ^ N).prod) →
  ‖zInf (archMatrixCharacterTwist B ξ₀) s F g‖ ≤ C * M / (1 + ‖s‖) ^ 2
def twist (y : Fin r → Ad ℚ) (g : G ℚ r) (f : Fn r) : Fn r := fun h => psi (lastRow₄ h ⬝ᵥ y) * f (g * h)
def Continued (S : Finset (Pl ℚ)) (c : Coef) (𝒯 : Set (Class r)) : Prop := ∃ C₀ ≥ (1 : ℝ), ∀ (K : Cut r) (Ω : Set (G ℚ r)) R, IsCompact Ω → ∀ᶠ A : ℕ in atTop, ∃ C : ℝ,
  ∀ y, Within S R y → ∀ g ∈ Ω, ∀ (F : Finset (Class r)) (φ : Class r → Fn r), (∀ τ ∈ F, τ ∈ 𝒯 ∧ τ.Has (φ τ)) →
    ∃ J, FinOrder J ∧ (FarRight fun s => J s = zeta S K c (twist y g (∑ τ ∈ F, φ τ)) (s + (r - 1) / 2)) ∧
      ∀ s : ℂ, s.re = 1 / 2 - A → ‖J s‖ ≤ C * C₀ ^ rowOmega S y * den S y ^ ((r + 1) * A) * nrm (∑ τ ∈ F, φ τ) / (1 + ‖s‖) ^ 2
def DualVoronoiSummation (S : Finset (Pl ℚ)) (c : Coef) (𝒯 : Set (Class r)) : Prop := ∃ C₀ ≥ (1 : ℝ), ∀ (K : Cut r) (Ω : Set (G ℚ r)) R, IsCompact Ω → ∀ᶠ A : ℕ in atTop, ∃ C : ℝ,
  ∀ y, Within S R y → ∀ g ∈ Ω, ∀ (t : ℝ) f, Test 𝒯 f → (∀ h, ‖f h‖ ≤ 1) → (∀ h, f h ≠ 0 → |lnd h + t| ≤ 1) →
    ‖zeta S K c (twist y g f) 0‖ ≤ C * C₀ ^ rowOmega S y * den S y ^ ((r + 1) * A) * Real.exp ((r / 2 - A) * t)
def St_mellin : Prop := ∀ r ≥ (1 : ℕ), ∀ S c (𝒯 : Set (Class r)), Disc S c → Continued S c 𝒯 → DualVoronoiSummation S c 𝒯

def Arc (S : Finset (Pl ℚ)) (𝒯 : Set (Class r)) (R t L : ℝ) (Φ : Fn (r + 1)) : Prop := ∃ A : (Fin r → Ad ℚ) → Fn r, Continuous (Function.uncurry A) ∧ (∀ y, Test 𝒯 (A y)) ∧
  (∀ y h, ‖A y h‖ ≤ L) ∧ (∀ y h, A y h ≠ 0 → Within S R y ∧ t + (r + 1) * Real.log (den S y) ≤ -lnd h) ∧
  ∀ y (h : G ℚ r), Φ (RankinSelbergDefinitions.col r y * up r.le_succ h) = ∑' ξ : Fin r → ℚ, A (h.inv *ᵥ (y + ra ξ)) h
def Geometric (S : Finset (Pl ℚ)) (c : Coef) (𝒯 : Set (Class r)) : Prop := ∃ C₁ : ℕ, ∀ (K : Cut r) (R A : ℝ), ∃ C : ℝ, ∀ t ≥ (0 : ℝ), ∀ L Φ, Au Φ → Arc S 𝒯 R t L Φ →
  ∃ Λ, Cont (zI S K c Φ) Λ ∧ ∀ s : ℂ, s.re ∈ Set.Ioc (1 : ℝ) 2 → ‖Λ s‖ ≤ C * L * (s.re - 1)⁻¹ ^ C₁ * Real.exp (-(A * t))
def St_denom : Prop := ∀ r ≥ (1 : ℕ), ∀ S, ∀ C₀ ≥ (1 : ℝ), ∃ C₁ : ℕ, ∀ R, ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2,
  IntegrableOn (fun y : Fin r → Ad ℚ => C₀ ^ rowOmega S y * den S y ^ (-((r + 1) * s))) {y | Within S R y} (muP ℚ (Fin r)) ∧
  ∫ y in {y : Fin r → Ad ℚ | Within S R y}, C₀ ^ rowOmega S y * den S y ^ (-((r + 1) * s)) ∂muP ℚ (Fin r) ≤ C * (s - 1)⁻¹ ^ C₁
def St_geometric : Prop := ∀ r ≥ (1 : ℕ), ∀ S c (𝒯 : Set (Class r)), Disc S c → DualVoronoiSummation S c 𝒯 → Geometric S c 𝒯

def theta (f : Fn n) (x g : G ℚ n) : ℂ := ∑' γ : GL (Fin n) ℚ, ∫ t : ℝ, f (x⁻¹ * rat γ * blockScalarDiagonal n (zr ℚ t) * g)
def poincareSeries₃ (f : Fn (r + 1)) : Fn (r + 1) := fun g => co (-1 : ℚ) 0 (fun x => theta f x g) (cyc r)
def PoincareSeriesProperty : Prop := ∀ r ≥ (1 : ℕ), ∃ κ > (0 : ℝ), ∀ f : Fn (r + 1), IsContinuousCompactSupport₆ f → Fa (poincareSeries₃ f) ∧ Continuous (Function.uncurry (theta f)) ∧
  (∀ Ω : Set (G ℚ (r + 1)), IsCompact Ω → ∃ L : ℝ, ∀ x ∈ Ω, ∀ g, ∑' γ : GL (Fin (r + 1)) ℚ, ∫⁻ t : ℝ, ‖f (x⁻¹ * rat γ * blockScalarDiagonal (r + 1) (zr ℚ t) * g)‖ₑ ≤ .ofReal L) ∧
  (∀ Ω L T, IsCompact Ω → IsOp Ω L T → IsContinuousCompactSupport₆ (T f) ∧ poincareSeries₃ (T f) = T (poincareSeries₃ f)) ∧
  ∀ φ, Fa φ → ip φ (poincareSeries₃ f) = κ * ∫ g, conj (f g) * whittakerFunction φ (cyc r * g) ∂Measure.haar
def Generic {v : Pl ℚ} (k : AdicGeneralLinear v r → ℂ) : Prop := Step k ∧ ∃ W m, IsLocalWhittakerFunction v W ∧ Fix v (.id _) (princ v r m) W ∧ (intAt fun x : AdicGeneralLinear v r => conj (k x) * W x⁻¹) ≠ 0
structure Probe (r : ℕ) where
  (v₀ v₁ : Pl ℚ)
  ne : v₀ ≠ v₁
  k₀ : AdicGeneralLinear v₀ r → ℂ
  k₁ : AdicGeneralLinear v₁ r → ℂ
  g₀ : Generic k₀
  g₁ : Generic k₁
def Probe.op (P : Probe r) (f : Fn r) : Fn r := convolutionAt P.v₀ P.k₀ (convolutionAt P.v₁ P.k₁ f)
def Probe.Into (P : Probe r) (𝒯 : Set (Class r)) : Prop := ∀ f, Au f → Test 𝒯 (P.op f)
def St_kirillov : Prop := ∀ r ≥ (1 : ℕ), ∀ (v : Pl ℚ) (k : AdicGeneralLinear v r → ℂ) (W : AdicGeneralLinear v (r + 1) → ℂ) m, Generic k → IsLocalWhittakerFunction v W → Fix v (.id _) (princ v (r + 1) m) W → W ≠ 0 →
  ∃ g, (intAt fun x : AdicGeneralLinear v r => conj (k x) * W (cyc r * up r.le_succ x⁻¹ * g)) ≠ 0
def Lower {v : Pl ℚ} (x : AdicGeneralLinear v (r + 1)) : Prop := ∀ i, i ≠ Fin.last r → x.val i (Fin.last r) = 0
structure Seed (S : Finset (Pl ℚ)) (P : Probe r) (f : Fn (r + 1)) : Prop where
  mem : P.v₀ ∈ S ∧ P.v₁ ∈ S
  cc : IsContinuousCompactSupport₆ f
  lvl : SphOff S f ∧ ∃ m, ∀ v ∈ S, IsFixedByLocalSet v (princ v (r + 1) m) f
  off : ∀ g, f g ≠ 0 → ∀ v ∉ S, gv v g ∈ KO v (r + 1)
  cell : ∀ g ∈ tsupport f, pinf (g.inv (Fin.last r) (Fin.last r)) ≠ 0 ∧ ∀ v ∈ S, pv v (g.inv (Fin.last r) (Fin.last r)) ≠ 0
  cusp : ∃ v ∈ S, ∃ δ ϖ, ∃ x : AdicGeneralLinear v (r + 1), HasAddCharConductorMaximalIdeal v δ ∧ Unif v ϖ ∧ Eqv v δ ϖ fun g => f (g * finitePlaceEmbedding v x)
  probe : ∃ f' : Fn (r + 1), IsContinuousCompactSupport₆ f' ∧ ∀ g (y : Fin r → Ad ℚ), Lower (gv P.v₀ g) → Lower (gv P.v₁ g) → f (g * RankinSelbergDefinitions.col r y) = P.op (fun h => f' (g * up r.le_succ h * RankinSelbergDefinitions.col r y)) 1
def Sees (S : Finset (Pl ℚ)) (f : Fn (r + 1)) (π : Class (r + 1)) : Prop := ∃ φ, π.Has φ ∧ SphOff S φ ∧ ∫ g, conj (f g) * whittakerFunction φ (cyc r * g) ∂Measure.haar ≠ 0
def St_seed : Prop := ∀ r ≥ (1 : ℕ), ∀ S (P : Probe r) (π : Class (r + 1)) φ, P.v₀ ∈ S → P.v₁ ∈ S → φ ≠ 0 → π.Has φ → SphOff S φ →
  (∃ v ∈ S, v ≠ P.v₀ ∧ v ≠ P.v₁ ∧ ∃ δ ϖ, HasAddCharConductorMaximalIdeal v δ ∧ Unif v ϖ ∧ Eqv v δ ϖ φ) → ∃ f, Seed S P f ∧ Sees S f π
def series (w : Pl ℚ) (m : ℕ) (f : Fn (r + 1)) : Fn (r + 1) := poincareSeries₃ fun g => if gv w g ∈ lastColumnCongruence w (r + 1) m then f g else 0
def St_series : Prop := ∀ r ≥ (1 : ℕ), ∀ S (P : Probe r) f, Seed S P f → ∃ (m₀ : ℕ) (L : ℝ), ∀ w ∉ S, ∀ m, Fa (series w m f) ∧ IsCuspidalFunction₂ (series w m f) ∧ Lvl (series w m f) ∧
  Level S m₀ w m (series w m f) ∧ IsFixedByLocalSet w (lastColumnCongruence w (r + 1) m) (series w m f) ∧ ∀ g, ‖series w m f g‖ ≤ L
def Shift {v : Pl ℚ} (j : ℕ) (T : AdicGeneralLinear v r →₀ ℂ) : Prop := ∀ x ∈ T.support, IsIntegralAt₂ x⁻¹ ∧ (j : ℤ) ≤ ordDet x⁻¹ ∧ ordDet x⁻¹ ≤ 2 * (j : ℤ)
def St_major : Prop := ∀ r ≥ (1 : ℕ), ∀ S (P : Probe r) 𝒯 f, P.Into 𝒯 → Seed S P f → ∃ ε > (0 : ℝ), ∀ β₀ β, Narrow ε β₀ → Narrow ε β → ∀ w ∉ S, ∀ μ : G ℚ (r + 1) →₀ ℂ,
  (∀ y ∈ μ.support, glInfiniteComponent y = 1 ∧ ∀ v ∈ insert w S, gv v y = 1) → ∃ R C : ℝ, ∀ (j : ℕ) (T : AdicGeneralLinear w r →₀ ℂ), Shift j T →
    Arc S 𝒯 R (j * Real.log (q w) - C) (C * mass T) (sm β (act μ (blockAction w T (sm β₀ (series w (2 * j) f)))))

def Normaliser (v : Pl ℚ) (a : Multiset ℂ) (ν : AdicGeneralLinear v r →₀ ℂ) : Prop := (∀ F : AdicGeneralLinear v r → ℂ, Fix v (.id _) (KO v r) F → Fix v (.id _) (KO v r) (act ν F)) ∧
  ∀ W : AdicGeneralLinear v (r + 1) → ℂ, IsSph v a W → ∀ h : AdicGeneralLinear v r, actUp ν W (cyc r * up r.le_succ h) = W 1 * Steinberg.unit v (KO v r) h
def St_unram : Prop := ∀ r ≥ (1 : ℕ), ∃ C : ℝ, ∀ (v : Pl ℚ) (a : Multiset ℂ) (c : ℕ → ℂ), a.card = r + 1 → (∀ z ∈ a, ‖z‖ = 1) → (∀ i, ‖c i‖ = 1) →
  ∃ e : ℕ → ℂ, e 0 = 1 ∧ e 1 = (∑ i ∈ Finset.range (r + 1), c i) * a.sum ∧ (∀ j, ‖e j‖ ≤ C ^ j) ∧ ∀ W : AdicGeneralLinear v (r + 1) → ℂ, IsSph v a W → ∀ j, eulerFactorCoeff v c j W = e j * W 1
def St_hecke : Prop := ∀ r ≥ (1 : ℕ), ∀ (v : Pl ℚ) (a : Multiset ℂ) (c : Coef), a.card = r + 1 → (∀ z ∈ a, ‖z‖ = 1) → (∀ i, ‖c i v‖ = 1) → listB r c v ≠ a →
  ∃ (ν : AdicGeneralLinear v r →₀ ℂ) (C : ℕ), Normaliser v a ν ∧ ∀ᶠ j : ℕ in atTop, ∃ (T : AdicGeneralLinear v r →₀ ℂ) (P : Polynomial ℂ), Shift j T ∧ mass T ≤ Real.exp (C * j) ∧
    (∀ W : AdicGeneralLinear v (r + 1) → ℂ, IsSph v a W → ∀ e, eulerFactorCoeff v (c · v) e (actUp T (actUp ν W)) = P.coeff e * W 1) ∧
    ∀ s ∈ Set.Ioc (1 : ℝ) (1 + Real.exp (-(C * j))), Real.exp (-(C * j)) ≤ ‖P.eval (qs v s)‖
structure NormalizationProperties (π : Class (r + 1)) (v : Pl ℚ) (ν : AdicGeneralLinear v r →₀ ℂ) : Prop where
  fix : ∃ m, ∀ φ, π.Has φ → Sph v φ → IsFixedByLocalSet v (lastColumnCongruence v (r + 1) m) (blockAction v ν φ)
  sph : ∀ φ, π.Has φ → ∃ μ, Sph v (actAt v μ φ) ∧ ∀ g, gv v g = 1 → whittakerFunction (actAt v μ φ) g = loc v φ g (cyc r)
  orth : ∀ φ φ₀, π.Has φ → π.Has φ₀ → IsSphericalForBlock v φ → Sph v φ₀ → (∀ g, gv v g = 1 → loc v φ g (cyc r) = 0) → ip φ (blockAction v ν φ₀) = 0
def St_normal : Prop := ∀ r ≥ (1 : ℕ), ∀ (π : Class (r + 1)) v ν, π.sat v ≠ 0 → Normaliser v (π.sat v) ν → NormalizationProperties π v ν
def St_component : Prop := ∀ r ≥ (1 : ℕ), ∀ S (P : Probe r) f π, Seed S P f → Sees S f π → ∀ w ∉ S, ∀ ν : AdicGeneralLinear w r →₀ ℂ, Normaliser w (π.sat w) ν → ∀ ε > (0 : ℝ),
  ∃ β₀ φ₀, Narrow ε β₀ ∧ φ₀ ≠ 0 ∧ π.Has φ₀ ∧ SphOff S φ₀ ∧ ∀ᶠ m in atTop, ∀ φ, Dec (sm β₀ (series w m f)) φ → φ π = (vol (lastColumnCongruence w (r + 1) m) : ℂ) • blockAction w ν φ₀
def St_nonzero : Prop := ∀ r ≥ (1 : ℕ), ∀ S (π : Class (r + 1)) φ, φ ≠ 0 → π.Has φ → SphOff S φ → ∃ K : Cut r, zI S K 0 φ 1 ≠ 0
def St_main : Prop := ∀ r ≥ (1 : ℕ), ∀ S c (P : Probe r) f π, Circ S c → Seed S P f → Sees S f π → ∀ w ∉ S, listB r c w ≠ π.sat w → ∀ ε > (0 : ℝ),
  ∃ (β₀ β : BumpFunctionData (r + 1)) (K : Cut r) (C : ℕ), Narrow ε β₀ ∧ Narrow ε β ∧ ∀ᶠ j : ℕ in atTop, ∃ T : AdicGeneralLinear w r →₀ ℂ, Shift j T ∧ mass T ≤ Real.exp (C * j) ∧
    ∀ φ, Dec (sm β₀ (series w (2 * j) f)) φ → ∃ J, Cont (zI S K (only w c) (sm β (blockAction w T (φ π)))) J ∧
      ∀ s ∈ Set.Ioc (1 : ℝ) (1 + Real.exp (-(C * j))), Real.exp (-(C * j)) ≤ ‖J s‖

def rowKer (v : Pl ℚ) (m j : ℕ) (x : AdicGeneralLinear v (r + 1)) : ℂ :=
  if IsIntegralAt₂ x ∧ ordDet x = j ∧ ∀ b, ‖(x.val - 1) (Fin.last r) b‖ * q v ^ m ≤ 1 then (q v ^ (-(j * r / 2) : ℝ) : ℝ) else 0
def St_rowNorm : Prop := ∀ r ≥ (1 : ℕ), ∀ v : Pl ℚ, ∃ C : ℝ, ∀ m ≥ (1 : ℕ), ∀ (j : ℕ) (σ : Class (r + 1)) φ, σ.Has φ → nrm (convolutionAt v (rowKer v m j) φ) ≤ Real.exp (C * m) * q v ^ (2 * j / 3 : ℝ) * nrm φ
def St_row : Prop := ∀ r ≥ (1 : ℕ), ∀ (v : Pl ℚ) (c : ℕ → ℂ), (∀ i, ‖c i‖ = 1) → ∃ C : ℝ, ∀ m ≥ (1 : ℕ), ∀ j : ℕ, ∃ μ : AdicGeneralLinear v (r + 1) →₀ ℂ, ∀ φ, Au φ → IsFixedByLocalSet v (princ v (r + 1) m) φ →
  IsFixedByLocalSet v (lastRowCongruence v (r + 1) m) (actAt v μ φ) ∧ (∀ g, gv v g = 1 → eulerFactorCoeff v c j (loc v φ g) = whittakerFunction (actAt v μ φ) g) ∧
  ∀ σ : Class (r + 1), σ.Has φ → nrm (actAt v μ φ) ≤ Real.exp (C * m) * q v ^ (3 * j / 4 : ℝ) * nrm φ
structure Factor (S : Finset (Pl ℚ)) (c : Coef) (w : Pl ℚ) (D : Class (r + 1) → ℂ → ℂ) : Prop where
  hol : ∀ σ, DifferentiableOn ℂ (D σ) {s | 1 < s.re}
  bdd : ∀ x > (1 : ℝ), ∃ L, ∀ σ (s : ℂ), x ≤ s.re → ‖D σ s‖ ≤ L
  log : ∃ C : ℝ, ∀ σ : Class (r + 1), σ.Unr (insert w S) → ∀ s ∈ Set.Ioc (1 : ℝ) 2, D σ s ≠ 0 ∧ |Real.log ‖D σ s‖ - pair (fun v : Pl ℚ => q v) s (fun v => (listB r c v).sum) σ.tr| ≤ C
  eq : FarRight fun s => ∀ (K : Cut r) (σ : Class (r + 1)) φ, σ.Has φ → SphOff (insert w S) φ → zI S K c φ s = D σ s * zI S K (only w c) φ s
def St_factor : Prop := ∀ r ≥ (1 : ℕ), ∃ S₁, ∀ S ⊇ S₁, ∀ c, Circ S c → ∀ w ∉ S, ∃ D : Class (r + 1) → ℂ → ℂ, Factor S c w D
def St_kuznetsov : Prop := ∀ r ≥ (1 : ℕ), ∀ S c, Circ S c → ∀ w ∉ S, ∀ D : Class (r + 1) → ℂ → ℂ, Factor S c w D → ∃ C₁ : ℝ, ∀ (K : Cut r) β m₀, Bump β → ∃ C : ℝ,
  ∀ m ≥ (1 : ℕ), ∀ Φ φ, Dec Φ φ → Level S m₀ w m Φ → ∃ J : Class (r + 1) → ℂ → ℂ, (∀ σ, Cont (zI S K (only w c) (sm β (φ σ))) (J σ)) ∧
    (Cont (zI S K c (sm β Φ)) fun s => ∑' σ, D σ s * J σ s) ∧ ∀ s ∈ Set.Ioc (1 : ℝ) 2, ∀ F : Finset (Class (r + 1)), ∑ σ ∈ F, ‖J σ s‖ ≤ C * Real.exp (C₁ * m) * nrm Φ
def ClassOccurs (S : Finset (Pl ℚ)) (m₀ : ℕ) (w : Pl ℚ) (m : ℕ) (σ : Class n) : Prop := σ.Unr (insert w S) ∧ (∀ v ∈ S, σ.Depth v m₀) ∧ σ.Depth w m
def St_trace : Prop := ∀ r ≥ (1 : ℕ), ∃ S₁, ∀ S ⊇ S₁, ∀ c 𝒯 (P : Probe r) f π d (z : Class (r + 1) → Fin d → ℂ), Circ S c → Geometric S c 𝒯 → P.Into 𝒯 → Seed S P f → Sees S f π → Capelli z →
  ∀ᶠ m₀ in atTop, ∀ w ∉ S, listB r c w ≠ π.sat w → ∃ C E, Terms (fun v : Pl ℚ => q v) (fun v => (listB r c v).sum) Class.tr z π (ClassOccurs S m₀ w) (insert w S) C E

def St_shift : Prop := ∀ r ≥ (1 : ℕ), ∀ S c (𝒯 : Set (Class r)) (t : ℝ), Geometric S c 𝒯 → Geometric S (fun i v => c i v * qs v (t * I)) 𝒯
def St_flat : Prop := ∀ (f : Form ℚ) (v : Pl ℚ) δ ϖ, Eigen f → 2 ≤ f.n → HasAddCharConductorMaximalIdeal v δ → Unif v ϖ → Eqv v δ ϖ f.φ → ∃ (π : Class f.n) (t : ℝ) (φ : Fn f.n), φ ≠ 0 ∧ π.Has φ ∧ Eqv v δ ϖ φ ∧
  ∀ᶠ u in cofinite, Sat u f.φ ((π.sat u).map (· * qs u (t * I)))

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
