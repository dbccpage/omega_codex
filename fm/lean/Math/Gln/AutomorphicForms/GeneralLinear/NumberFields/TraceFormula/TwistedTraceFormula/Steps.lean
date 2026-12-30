import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.AbstractSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open GeneralLinearForms.GodementJacquet (ip)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)

def IsSimpleSupercuspidalVector {k : Type} [Field k] [NumberField k] {m : ℕ} (u : Pl k) (α : Pl k → Fin m → ℂ) (φ : G k m → ℂ) : Prop :=
  Arcs.InClass α φ ∧ φ ≠ 0 ∧ (∀ z g, φ (blockScalarDiagonal m z * g) = φ g) ∧ ∃ δ ϖ : (u.adicCompletion k)ˣ, HasAddCharConductorMaximalIdeal u δ ∧ Unif u ϖ ∧ Eqv u δ ϖ φ
def IsSteinbergVectorAt {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k) (φ : G k m → ℂ) : Prop := Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) φ ∧ ∀ i, eP v (finitePlaceEmbedding v) i φ = 0
def St_all : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] [IsCyclic Gal(K/k)], ∀ m ≥ 2,
  ∀ (u : Pl k) (u' : Pl K) (α : Pl k → Fin m → ℂ) φ, u'.under (𝓞 k) = u → IsSimpleSupercuspidalVector u α φ → Splits K u → Eta K u → ∃ α' φ', IsSimpleSupercuspidalVector u' α' φ' ∧
    ∀ (w : Pl K) v, w.under (𝓞 k) = v → Splits K v → α' w = α v ∧ (v ≠ u → (∀ a, HasSatake v φ a → HasSatake w φ' a) ∧ (IsSteinbergVectorAt v φ → IsSteinbergVectorAt w φ'))

abbrev mp {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S) : GL (Fin m) R →* GL (Fin m) S := GeneralLinearGroup.map f
def ind {X : Type} (S : Set X) : X → ℂ := S.indicator 1

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def IsContDiffCompactSupport (N : WithTop ℕ∞) (f : GL (Fin m) (EE k) → ℂ) : Prop := HasCompactSupport f ∧ ∃ F : Matrix (Fin m) (Fin m) (EE k) → ℂ, ContDiff ℝ N F ∧ ∀ g, f g = F g.val
structure Fn (c : G k m → ℂ) : Prop where
  inf : ∀ y g, glInfiniteComponent y = 1 → c (jE g * y) = c y
  lev : ∃ M, IsModulus₂ Set.univ M ∧ ∀ κ, Near Set.univ 0 M κ → ∀ y, c (κ * y) = c y ∧ c (y * κ) = c y
  cpt : ∃ L, IsCompact L ∧ ∀ y, glInfiniteComponent y = 1 → c y ≠ 0 → y ∈ L
structure Chr (W : Subgroup (G k m)) (c : G k m → ℂ) : Prop where
  fn : Fn c
  mem : ∀ y, c y ≠ 0 → y ∈ W
  mul : ∀ κ ∈ W, ‖c κ‖ = 1 ∧ ∀ y, c (κ * y) = c κ * c y ∧ c (y * κ) = c κ * c y
def tf (f : GL (Fin m) (EE k) → ℂ) (c : G k m → ℂ) (y : G k m) : ℂ := f (glInfiniteComponent y) * c y
def av (h : G k m → ℂ) (y : G k m) : ℂ := ∫ t in Set.Icc (0 : ℝ) 1, h (y * realScalarOfLogDet k m t)
def K0 (F : G k m → ℂ) (x x' : G k m) : ℂ := ∑' γ : GL (Fin m) k, ∫ t : ℝ, F (x⁻¹ * rat γ * x' * realScalarOfLogDet k m t)
def IsBoundedInvariantOfLevel (w : G k m → ℂ) : Prop := Continuous w ∧ (∃ C, ∀ g, ‖w g‖ ≤ C) ∧ IsInvariantRationalUnipotentFromRow m w ∧ IsPositiveScalarInvariant w ∧ ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M w
end

section
variable (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k]
def St_finite : Prop := ∀ m > 0, ∀ Ω : Set (G k m), IsCompact Ω → ∃ C : ℕ, ∀ x,
  {γ : GL (Fin m) k | Irreducible γ.val.charpoly ∧ ∃ t, x⁻¹ * rat γ * x * realScalarOfLogDet k m t ∈ Ω}.encard ≤ C
def DixmierMalliavinFactorisation : Prop := ∀ (m : ℕ) [MeasurableSpace (GL (Fin m) (EE k))] [BorelSpace (GL (Fin m) (EE k))] (ν : Measure (GL (Fin m) (EE k))), ν.IsHaarMeasure →
  ∃ L, IsCompact L ∧ ∀ (N : ℕ) F, IsContDiffCompactSupport ∞ F → ∃ (n : ℕ) (h l : Fin n → GL (Fin m) (EE k) → ℂ), (∀ i, IsContDiffCompactSupport N (h i) ∧ Function.support (h i) ⊆ L ∧ IsContDiffCompactSupport ∞ (l i)) ∧
    ∀ t, F t = ∑ i, ∫ g, h i g * conj (l i (g * t)) ∂ν
def St_bump : Prop := ∀ (m : ℕ) [MeasurableSpace (GL (Fin m) (EE k))] [BorelSpace (GL (Fin m) (EE k))] (ν : Measure (GL (Fin m) (EE k))), ν.IsHaarMeasure →
  ∀ 𝒪 ∈ 𝓝 1, ∀ ψ : GL (Fin m) (EE k) → ℂ, Continuous ψ → ψ 1 ≠ 0 → ∃ β F, IsContDiffCompactSupport ∞ β ∧ IsContDiffCompactSupport ∞ F ∧ tsupport F ⊆ 𝒪 ∧ ∫ g, β g * ψ g ∂ν ≠ 0 ∧
    ∀ t, F t = ∫ g, β g * conj (β (g * t)) ∂ν
structure TwistedTestFunctionProperties : Prop where
  cont : ∀ m N f (c : G k m → ℂ), IsContDiffCompactSupport N f → Fn c → Continuous (tf f c) ∧ HasCompactSupport (tf f c)
  haar : ∀ m [MeasurableSpace (GL (Fin m) (EE k))] [BorelSpace (GL (Fin m) (EE k))] W (c : G k m → ℂ), Chr W c → ∃ ν : Measure (GL (Fin m) (EE k)), ν.IsHaarMeasure ∧
    ∀ f (w : G k m → ℂ), Continuous f → Continuous w → (∀ κ ∈ W, glInfiniteComponent κ = 1 → ∀ x, w (jE x * κ) = c κ * w (jE x)) →
      ∫ y, tf f (conj c) y * w y ∂Measure.haar = ∫ x, f x * w (jE x) ∂ν
  kf : ∀ m > 0, ∀ j (n : ℕ) (h l : Fin n → G k m → ℂ) F, IsLatticeEmbedding j → (∀ i, Continuous (h i) ∧ HasCompactSupport (h i) ∧ Continuous (l i) ∧ HasCompactSupport (l i)) →
    (∀ t, F t = ∑ i, ∫ g, h i g * conj (l i (g * t)) ∂Measure.haar) → ∀ x x', ∑ i, kf j Measure.haar (av (h i)) (av (l i)) x x' = K0 F x x'
def St_side : Prop := ∀ m ≥ 2, ∀ j D u δ ϖ (c : G k m → ℂ) L, IsLatticeEmbedding j → Exact j D → mu0 k m = Measure.haar.restrict D → HasAddCharConductorMaximalIdeal u δ → Unif u ϖ → Fn c → Eqv u δ ϖ c →
  IsCompact L → ∃ N : ℕ, ∀ f, IsContDiffCompactSupport N f → Function.support f ⊆ L → Side j Measure.haar D (av (tf f (conj c)))
def St_eig : Prop := ∀ m > 0, ∀ (w : G k m → ℂ) (S : Set (Pl k)), IsBoundedInvariantOfLevel w → IsCuspidalFunction₂ w → w ≠ 0 → (∀ᶠ v in cofinite, v ∈ S → ∃ a, HasSatake v w a) →
  ∃ w' α, Arcs.InClass α w' ∧ IsBoundedInvariantOfLevel w' ∧ ip w w' ≠ 0 ∧ ∀ v ∈ S, Like (finitePlaceEmbedding v) w (finitePlaceEmbedding v) w'
def St_sign : Prop := ∀ m ≥ 2, ∀ (u : Pl k) δ ϖ J χ g α (φ : G k m → ℂ), HasAddCharConductorMaximalIdeal u δ → Unif u ϖ → SimpleSupercuspidalTypeProps u δ ϖ J χ g → Arcs.InClass α φ → φ ≠ 0 →
  (∀ z x, φ (blockScalarDiagonal m z * x) = φ x) → Eqv u δ ϖ φ → ∃ ζ ≠ (0 : ℂ), ∀ w : G k m → ℂ, Arcs.InClass α w → Eqv u δ ϖ w → ∀ x, w (x * finitePlaceEmbedding u g) = ζ * w x
def St_eis : Prop := ∀ m ≥ 2, ∀ (u : Pl k) δ ϖ J χ (g : AdicGeneralLinear u m), Unif u ϖ → SimpleSupercuspidalTypeProps u δ ϖ J χ g → ∀ x ∈ J, Irreducible (x * g).val.charpoly ∧ g⁻¹ * x * g ∈ J
end

section
variable {k : Type} [Field k] [NumberField k] (K : Type) [Field K] [NumberField K] [Algebra k K] {m : ℕ}
abbrev Ov (v : Pl k) := {w : Pl K // w.under (𝓞 k) = v}
abbrev CompletionsAbove (v : Pl k) := ∀ w : Ov K v, w.1.adicCompletion K
def Irr (γ : GL (Fin m) k) : Prop := Irreducible (γ.val.charpoly.map (algebraMap k K))
variable {K}
def ProjectionToCompletionsAbove (v : Pl k) : Ad K →+* CompletionsAbove K v := RingHom.pi fun w => pv w.1
def lv (X : Ext k K) (v : Pl k) : v.adicCompletion k →+* CompletionsAbove K v := RingHom.pi fun w => X.loc w.1 v w.2
variable (K)
def IntegersAbove (v : Pl k) : Subring (CompletionsAbove K v) := ⨅ w : Ov K v, (w.1.adicCompletionIntegers K).toSubring.comap (Pi.evalRingHom _ w)
def IntegralGLAbove (v : Pl k) (m : ℕ) : Subgroup (GL (Fin m) (CompletionsAbove K v)) := ⨅ w : Ov K v, (KO w.1 m).comap (mp (Pi.evalRingHom _ w))
variable (k) in
structure CyclicTwistData extends Ext k K where
  σ : Gal(K/k)
  s : Ad K →+* Ad K
  sE : EE K →ₐ[ℝ] EE K
  sv : ∀ v : Pl k, CompletionsAbove K v →+* CompletionsAbove K v
  so : ∀ v : Pl k, IntegersAbove K v →+* IntegersAbove K v
  θ : K
  gal : IsGalois k K
  gen : ∀ ρ, ρ ∈ Subgroup.zpowers σ
  fib : ∀ v : Pl k, Finite (Ov K v) ∧ Nonempty (Ov K v)
  cs : Continuous s ∧ ∀ v, Continuous (sv v)
  emb : IsClosedEmbedding ι ∧ ∀ v, IsClosedEmbedding (lv toExt v)
  cmp : (∀ x : K, s (algebraMap K _ x) = algebraMap K _ (σ x)) ∧ (∀ x, pinf (s x) = sE (pinf x)) ∧ (∀ v x, ProjectionToCompletionsAbove v (s x) = sv v (ProjectionToCompletionsAbove v x)) ∧ ∀ v x, (so v x).1 = sv v x.1
  pow : s ^ finrank k K = 1
  cyc : ∀ m, Cyc (σ : K →+* K) m (finrank k K) ∧ Cyc (sE : EE K →+* EE K) m (finrank k K) ∧ (∀ v, Cyc (sv v) m (finrank k K)) ∧ ∀ᶠ v in cofinite, Cyc (so v) m (finrank k K)
  fix : (∀ x, s x = x ↔ x ∈ ι.range) ∧ (∀ x, sE x = x ↔ x ∈ ιE.range) ∧ ∀ v x, sv v x = x ↔ x ∈ (lv toExt v).range
  int : ∀ v x, lv toExt v x ∈ IntegersAbove K v ↔ ‖x‖ ≤ 1
  bas : Algebra.adjoin k {θ} = ⊤ ∧ ∀ v (x : CompletionsAbove K v), ∃! c : Fin (finrank k K) → v.adicCompletion k, x = ∑ i, lv toExt v (c i) * ProjectionToCompletionsAbove v (algebraMap K _ θ) ^ i.val
  scal : ∀ t, toExt.ιu (zr k t) = zr K (finrank k K * t)
  iso' : ∀ v, Splits K v → ∀ w : Ov K v, Function.Bijective (loc w.1 v w.2) ∧ q w.1 = q v ∧
    ∀ x, ‖loc w.1 v w.2 x‖ = ‖x‖ ∧ psi (ev w.1 (loc w.1 v w.2 x)) = psi (ev v x)
  rot : ∀ v, Splits K v → ∃ π : Equiv.Perm (Ov K v), (∀ w w', ∃! a, a < finrank k K ∧ (π ^ a) w = w') ∧
    ∀ y : Ov K v → v.adicCompletion k, sv v (fun w => loc w.1 v w.2 (y w)) = fun w => loc w.1 v w.2 (y (π w))
variable {K} (X : CyclicTwistData k K)
abbrev CyclicTwistData.τ (m : ℕ) : Monoid.End (G K m) := mp X.s
abbrev CyclicTwistData.lo {v : Pl k} (w : Ov K v) : AdicGeneralLinear v m →* AdicGeneralLinear w.1 m := mp (X.loc w.1 v w.2)
abbrev CyclicTwistData.MtA {M : Type} [Zero M] [SMul ℝ≥0 M] := TestFunctionsMatchAt (M := M) (mp (m := m) X.ι) (mp X.s) (finrank k K) fun p => glInfiniteComponent (mp X.s p) = glInfiniteComponent p
abbrev CyclicTwistData.MtE := TestFunctionsMatchAt (M := ℂ) (mp (m := m) (X.ιE : EE k →+* EE K)) (mp (X.sE : EE K →+* EE K)) (finrank k K) fun p => mp (X.sE : EE K →+* EE K) p = p
abbrev CyclicTwistData.MtV (v : Pl k) (Q : Set _) (C : Set _) := TestFunctionsMatchAt (M := ℂ) (mp (m := m) (lv X.toExt v)) (mp (X.sv v)) (finrank k K) (· ∈ Q) C 1
abbrev CyclicTwistData.CellAtPlace (v : Pl k) (C : Set _) := Cell (mp (m := m) (lv X.toExt v)) C 1
def CyclicTwistData.Ell {M : Type} [Zero M] (f : G k m → M) (f' : G K m → M) : Prop := (∀ γ x, f (x⁻¹ * rat γ * x) ≠ 0 → Irr K γ) ∧
  ∀ δ g, f' (g⁻¹ * rat δ * mp X.s g) ≠ 0 → Irreducible (nrm (mp (X.σ : K →+* K)) δ (finrank k K)).val.charpoly
def CyclicTwistData.dn {v : Pl k} (w : Ov K v) (t : GL (Fin m) (CompletionsAbove K v)) : AdicGeneralLinear v m := Function.invFun (X.lo w) (mp (Pi.evalRingHom _ w) t)
def CyclicTwistData.spl {v : Pl k} (w₀ : Ov K v) (U : Subgroup (AdicGeneralLinear v m)) (f : AdicGeneralLinear v m → ℂ) (t : GL (Fin m) (CompletionsAbove K v)) : ℂ :=
  if ∀ w ≠ w₀, X.dn w t ∈ U then f (X.dn w₀ t) else 0

def AdelicHilbertNinety : Prop := ∀ m (t : G K m), nrm (mp X.s) t (finrank k K) = 1 → ∃ y, t * mp X.s y = y ∧ ∀ c, (∀ i, Commute c (nrm (mp X.s) t i)) → Commute c y
def St_hasse : Prop := ∀ m (γ : GL (Fin m) k) (p : G K m), Comp γ.val → Irr K γ → Commute p (mp X.ι (rat γ)) → nrm (mp X.s) p (finrank k K) = mp X.ι (rat γ) →
  glInfiniteComponent (mp X.s p) = glInfiniteComponent p → ∃ δ, Commute δ (mp (algebraMap k K) γ) ∧ nrm (mp (X.σ : K →+* K)) δ (finrank k K) = mp (algebraMap k K) γ
def St_good : Prop := ∀ m, ∀ᶠ v in cofinite, X.CellAtPlace (m := m) v (IntegralGLAbove K v m) ∧ ∀ γ : AdicGeneralLinear v m, Comp γ.val → X.MtV (m := m) v (IntegralGLAbove K v m) (IntegralGLAbove K v m) (ind ↑(KO v m)) (ind ↑(IntegralGLAbove K v m)) γ
def St_split : Prop := ∀ m v (w₀ : Ov K v) (U : Subgroup (AdicGeneralLinear v m)), Splits K v → IsCompact (U : Set (AdicGeneralLinear v m)) → IsOpen (U : Set (AdicGeneralLinear v m)) →
  (∀ y, (∀ w ≠ w₀, X.dn w y ∈ U) → ∃ κ ∈ U, X.dn w₀ (nrm (mp (X.sv v)) y (finrank k K)) = X.dn w₀ y * κ) ∧
  ∃ C, X.CellAtPlace v C ∧ (U = KO v m → C ⊆ IntegralGLAbove K v m ∧ (IntegralGLAbove K v m : Set _) ⊆ Set.range (mp (lv X.toExt v)) * C) ∧
    ∀ f, (∀ κ ∈ U, ∀ t, f (κ * t) = f t) → ∀ γ, X.MtV (m := m) v {p | γ ∈ KO v m → p ∈ IntegralGLAbove K v m} C f (X.spl w₀ U f) γ
def St_bad : Prop := ∀ m v, ∀ V ∈ 𝓝 (1 : AdicGeneralLinear v m), ∃ (U : Subgroup (AdicGeneralLinear v m)) (C Ω : Set _), ↑U ⊆ V ∧ IsCompact (U : Set (AdicGeneralLinear v m)) ∧ IsOpen (U : Set (AdicGeneralLinear v m)) ∧
  IsCompact Ω ∧ IsOpen Ω ∧ X.CellAtPlace v C ∧ ∀ γ, X.MtV (m := m) v .univ C (ind ↑U) (ind Ω) γ
def St_arch : Prop := ∀ m, ∃ 𝒪 ∈ 𝓝 (1 : GL (Fin m) (EE k)), ∃ C a, Cell (mp (X.ιE : EE k →+* EE K)) C a ∧
  ∀ f, IsContDiffCompactSupport ∞ f → tsupport f ⊆ 𝒪 → ∃ f', IsContDiffCompactSupport ∞ f' ∧ ∀ γ, X.MtE C a f f' γ
def St_glue : Prop := ∀ m CE a (C : ∀ v, Set (GL (Fin m) (CompletionsAbove K v))), Cell (mp (X.ιE : EE k →+* EE K)) CE a → (∀ v, X.CellAtPlace v (C v)) →
  (∀ᶠ v in cofinite, C v ⊆ IntegralGLAbove K v m ∧ (IntegralGLAbove K v m : Set _) ⊆ Set.range (mp (lv X.toExt v)) * C v) →
  Cell (mp X.ι) {g | glInfiniteComponent g ∈ CE ∧ ∀ v, mp (ProjectionToCompletionsAbove v) g ∈ C v} (a ∘ glInfiniteComponent) ∧ ∀ fE fE' (f : ∀ v, AdicGeneralLinear v m → ℂ) (f' : ∀ v, GL (Fin m) (CompletionsAbove K v) → ℂ) (γ : G k m), (∀ᶠ v in cofinite, f v = ind ↑(KO v m) ∧ f' v = ind ↑(IntegralGLAbove K v m)) →
    X.MtE CE a fE fE' (glInfiniteComponent γ) → (∀ v, X.MtV (m := m) v .univ (C v) (f v) (f' v) (gv v γ)) → (∀ᶠ v in cofinite, X.MtV (m := m) v (IntegralGLAbove K v m) (C v) (f v) (f' v) (gv v γ)) →
    X.MtA {g | glInfiniteComponent g ∈ CE ∧ ∀ v, mp (ProjectionToCompletionsAbove v) g ∈ C v} (a ∘ glInfiniteComponent) (tf fE fun g => ∏ᶠ v, f v (gv v g)) (tf fE' fun g => ∏ᶠ v, f' v (mp (ProjectionToCompletionsAbove v) g)) γ
structure St_carry : Prop where
  ty : ∀ m (u : Pl k) (w : Ov K u) δ ϖ, Splits K u → HasAddCharConductorMaximalIdeal u δ → Unif u ϖ → ∃ δ' ϖ', HasAddCharConductorMaximalIdeal w.1 δ' ∧ Unif w.1 ϖ' ∧
    ∀ a' x', InJ (m := m) w.1 δ' a' x' → ∃ a x, InJ u δ a x ∧ X.lo w x = x' ∧ chi w.1 δ' ϖ' a' x' = chi u δ ϖ a x
  like : ∀ m (v : Pl k) (w : Ov K v) (φ : G k m → ℂ) φ', Splits K v → Like (finitePlaceEmbedding v) φ ((finitePlaceEmbedding w.1).comp (X.lo w)) φ' →
    (∀ a, HasSatake v φ a → HasSatake w.1 φ' a) ∧ (IsSteinbergVectorAt v φ → IsSteinbergVectorAt w.1 φ')
structure Fd {u : Pl k} (u' : Ov K u) (J : Subgroup (AdicGeneralLinear u m)) (χ : AdicGeneralLinear u m → ℂ) (g : AdicGeneralLinear u m) (φ : G k m → ℂ) where
  H : Subgroup (G k m)
  ι' : H →* G K m
  W : Subgroup (G k m)
  W' : Subgroup (G K m)
  c : G k m → ℂ
  c' : G K m → ℂ
  F' : G K m → ℂ
  C : Set (G K m)
  chr : Chr W c ∧ Chr W' c' ∧ Fn F' ∧ ∀ κ ∈ W', ∀ t, F' (κ * t) = c' κ * F' t
  ty : ∀ x ∈ J, finitePlaceEmbedding u x ∈ W ∧ c (finitePlaceEmbedding u x) = χ x ∧ finitePlaceEmbedding u'.1 (X.lo u' x) ∈ W' ∧ c' (finitePlaceEmbedding u'.1 (X.lo u' x)) = χ x ∧ ∀ t, F' (t * finitePlaceEmbedding u'.1 (X.lo u' x)) = χ x * F' t
  fix : ∀ κ ∈ W, glInfiniteComponent κ = 1 → ∀ x, φ (x * κ) = c κ * φ x
  nor : ∀ y, c ((finitePlaceEmbedding u g)⁻¹ * y * finitePlaceEmbedding u g) = c y
  inf : ∀ y : H, glInfiniteComponent y.1 = 1 ∧ glInfiniteComponent (ι' y) = 1
  spl : JacquetLanglandsSteinberg.Splits H.subtype φ H.subtype c ∧ ∀ a < finrank k K, JacquetLanglandsSteinberg.Splits H.subtype φ (MonoidHom.comp (X.τ m ^ a) ι') c' ∧ JacquetLanglandsSteinberg.Splits H.subtype φ (MonoidHom.comp (X.τ m ^ a) ι') F'
  commuteTwists : ∀ a < finrank k K, ∀ y, Commute (finitePlaceEmbedding u'.1 (X.lo u' g)) ((X.τ m ^ a) (ι' y)) ∧ (0 < a → ∀ y', Commute (ι' y') ((X.τ m ^ a) (ι' y)))
  loc : ∀ v ≠ u, Splits K v → ∀ w : Ov K v, ∃ a < finrank k K, ∀ x, ∃ hx : finitePlaceEmbedding v x ∈ H, (X.τ m ^ a) (ι' ⟨_, hx⟩) = finitePlaceEmbedding w.1 (X.lo w x)
  ell : ∀ y : H, X.Ell (fun t => c (t * ((finitePlaceEmbedding u g)⁻¹ * y.1))) fun t => F' (t * ((finitePlaceEmbedding u'.1 (X.lo u' g))⁻¹ * ι' y))
  geo : ∀ CE a, Cell (mp (X.ιE : EE k →+* EE K)) CE a → Cell (mp X.ι) {t | glInfiniteComponent t ∈ CE ∧ t ∈ C} (a ∘ glInfiniteComponent) ∧ ∀ fE fE' (y : H) (γ : G k m), (∀ v, Comp (gv v γ).val) →
    X.MtE CE a fE fE' (glInfiniteComponent γ) → X.MtA {t | glInfiniteComponent t ∈ CE ∧ t ∈ C} (a ∘ glInfiniteComponent) (tf fE fun t => c (t * ((finitePlaceEmbedding u g)⁻¹ * y.1))) (tf fE' fun t => F' (t * ((finitePlaceEmbedding u'.1 (X.lo u' g))⁻¹ * ι' y))) γ
def St_fin : Prop := ∀ m ≥ 2, ∀ (u : Pl k) (u' : Ov K u) δ ϖ J χ g (φ : G k m → ℂ), Splits K u → Unif u ϖ → SimpleSupercuspidalTypeProps u δ ϖ J χ g → IsBoundedInvariantOfLevel φ → Eqv u δ ϖ φ → Nonempty (Fd X u' J χ g φ)
variable [AdeleTopologyProperties k] [AdeleTopologyProperties K]
def St_geo : Prop := ∀ m > 0, ∀ C a, Cell (mp X.ι) C a → ∃ c₀ : ℝ≥0, c₀ ≠ 0 ∧ ∀ (f : G k m → ℝ≥0∞) (f' : G K m → ℝ≥0∞), Measurable f → Measurable f' → X.Ell f f' →
  (∀ γ, Comp γ.val → X.MtA C a f f' (rat γ)) → ∫⁻ g, ∑' δ, f' (g⁻¹ * rat δ * mp X.s g) ∂mu0 K m = c₀ * ∫⁻ x, ∑' γ, f (x⁻¹ * rat γ * x) ∂mu0 k m
def St_trace : Prop := ∀ m > 0, ∀ C a, Cell (mp X.ι) C a → ∃ c₀ ≠ (0 : ℂ), ∀ (F : G k m → ℂ) (F' : G K m → ℂ), Continuous F → HasCompactSupport F → Continuous F' →
  (∀ t, X.Ell (fun y => F (y * realScalarOfLogDet k m t)) fun y => F' (y * realScalarOfLogDet K m t)) → (∀ γ t, Comp γ.val → X.MtA C a F F' (rat γ * realScalarOfLogDet k m t)) →
  ∫ g, K0 F' g (mp X.s g) ∂mu0 K m = c₀ * ∫ x, K0 F x x ∂mu0 k m
def St_core : Prop := ∀ m ≥ 2, ∀ (u : Pl k) (u' : Ov K u) δ ϖ J χ g (φ : G k m → ℂ) (ζ : ℂ), Splits K u → HasAddCharConductorMaximalIdeal u δ → Unif u ϖ → SimpleSupercuspidalTypeProps u δ ϖ J χ g → IsBoundedInvariantOfLevel φ → φ ≠ 0 → Eqv u δ ϖ φ → ζ ≠ 0 →
  (∀ w, IsBoundedInvariantOfLevel w → Eqv u δ ϖ w → (∀ v ≠ u, Splits K v → Like (finitePlaceEmbedding v) φ (finitePlaceEmbedding v) w) → ∀ x, w (x * finitePlaceEmbedding u g) = ζ * w x) →
  ∃ w ≠ 0, IsBoundedInvariantOfLevel w ∧ (∃ δ' ϖ', HasAddCharConductorMaximalIdeal u'.1 δ' ∧ Unif u'.1 ϖ' ∧ Eqv u'.1 δ' ϖ' w) ∧ ∀ v ≠ u, Splits K v → ∀ x : Ov K v, Like (finitePlaceEmbedding v) φ ((finitePlaceEmbedding x.1).comp (X.lo x)) w
variable (k K)
def St_ad : Prop := ∀ [IsGalois k K] [IsCyclic Gal(K/k)], Nonempty (CyclicTwistData k K)
def St_twist : Prop := ∀ m ≥ 2, ∀ (u : Pl k) δ ϖ J χ g α (φ : G k m → ℂ) (ζ : ℂ), Eta K u → HasAddCharConductorMaximalIdeal u δ → Unif u ϖ → SimpleSupercuspidalTypeProps u δ ϖ J χ g → Arcs.InClass α φ → φ ≠ 0 →
  (∀ w : G k m → ℂ, Arcs.InClass α w → Eqv u δ ϖ w → ∀ x, w (x * finitePlaceEmbedding u g) = ζ * w x) →
  ∀ w, IsBoundedInvariantOfLevel w → Eqv u δ ϖ w → (∀ᶠ v in cofinite, Splits K v → HasSatake v w (α v)) → ∀ x, w (x * finitePlaceEmbedding u g) = ζ * w x
def TwistedCentralCharacter : Prop := ∀ [IsGalois k K], ∀ m > 0, ∀ α (φ : G k m → ℂ) α' (φ' : G K m → ℂ), Arcs.InClass α φ → φ ≠ 0 → (∀ z x, φ (blockScalarDiagonal m z * x) = φ x) → Arcs.InClass α' φ' →
  (∀ w : Pl K, Splits K (w.under (𝓞 k)) → α' w = α (w.under (𝓞 k))) → ∀ z x, φ' (blockScalarDiagonal m z * x) = φ' x
end

end GeneralLinearForms.TwistedTrace
