import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section sph
variable {k : Type} [Field k] [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k)
def InIwasawaCell (g : GL (Fin N) (w.adicCompletion k)) (a : Fin N → ℤ) : Prop := ∃ b : GL (Fin N) (w.adicCompletion k),
  b.val.BlockTriangular id ∧ b⁻¹ * g ∈ RamanujanSelberg.KO w N ∧ ∀ i, Valued.v (b.val i i) = WithZero.exp (-a i)
def iwasawaExponents (g : GL (Fin N) (w.adicCompletion k)) : Fin N → ℤ := if h : ∃ a, InIwasawaCell w g a then h.choose else 0
def dl (x : ℝ) (a : Fin N → ℤ) : ℂ := ((RamanujanSelberg.q w ^ (-x * ∑ i, ((N : ℝ) - 1 - 2 * i.val) * a i) : ℝ) : ℂ)
def sphericalHeckeEigenvalue₂ (t : Fin N → ℂ) (g : GL (Fin N) (w.adicCompletion k)) : ℂ :=
  ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (g : _ ⧸ RamanujanSelberg.KO w N), dl w (1 / 2) (iwasawaExponents w h.out) * ∏ i, t i ^ iwasawaExponents w h.out i
def dpow (ϖ : (w.adicCompletion k)ˣ) (μ : Fin N → ℤ) (g : GL (Fin N) (w.adicCompletion k)) : Prop :=
  g.val = diagonal fun i => (ϖ ^ μ i).val
end sph
def DomLe {N : ℕ} (μ l : Fin N → ℤ) : Prop := Antitone μ ∧ Antitone l ∧ ∑ i, μ i = ∑ i, l i ∧
  ∀ j : ℕ, ∑ i with i.val < j, μ i ≤ ∑ i with i.val < j, l i
def weylNumeratorGL {N : ℕ} (l : Fin N → ℤ) (t : Fin N → ℂ) : ℂ := (of fun i j => t j ^ (l i + N - 1 - i.val)).det
def weylNumeratorSp {n : ℕ} (l : Fin n → ℤ) (t : Fin n → ℂ) : ℂ :=
  (of fun i j => t j ^ (l i + n - i.val) - t j ^ (-(l i + n - i.val))).det
def torusMean {n : ℕ} (F : (Fin n → ℂ) → ℂ) : ℂ :=
  ∫ θ in Set.pi Set.univ fun _ : Fin n => Set.Ioc (0 : ℝ) 1, F fun i => exp (2 * Real.pi * I * θ i)
def plA {N : ℕ} (q : ℝ) (t : Fin N → ℂ) : ℝ := ∏ i, ∏ j with i ≠ j, ‖(1 - t i / t j) / (1 - t i / t j / q)‖
def plU {n : ℕ} (q : ℝ) (x : Fin n → ℂ) : ℝ :=
  (∏ i, ∏ j with i < j, ‖(1 - x i / x j) * (1 - x i * x j) / ((1 - x i / x j / q ^ 2) * (1 - x i * x j / q ^ 2))‖ ^ 2) *
    ∏ i, ‖(1 - x i ^ 2) / ((1 - x i / q ^ 2) * (1 + x i / q))‖ ^ 2
def SatakeG : Prop := AllF fun k _ _ => ∀ (w : RamanujanSelberg.Pl k) (N : ℕ),
  (∀ (φ : RamanujanSelberg.G k N → ℂ) (t : Fin N → ℂ) g x, RamanujanSelberg.Sat w φ (Finset.univ.val.map t) → (∀ i, t i ≠ 0) →
    RamanujanSelberg.hecke w g φ x = sphericalHeckeEigenvalue₂ w t g * φ x) ∧
  ∀ ϖ (l : Fin N → ℤ), RamanujanSelberg.Unif w ϖ → Antitone l → ∃ (s : Finset (GL (Fin N) (w.adicCompletion k))) (c : _ → ℂ),
    (∀ g ∈ s, ∃ μ, DomLe μ l ∧ dpow w ϖ μ g) ∧
    ∀ t : Fin N → ℂ, (∀ i, t i ≠ 0) → weylNumeratorGL l t = (∑ g ∈ s, c g * sphericalHeckeEigenvalue₂ w t g) * weylNumeratorGL 0 t
def MacdonaldPlancherelGL : Prop := AllF fun k _ _ => ∀ (w : RamanujanSelberg.Pl k) (N : ℕ), ∃ c : ℝ, 0 < c ∧ ∀ g : GL (Fin N) (w.adicCompletion k),
  torusMean (fun t => c * plA (RamanujanSelberg.q w) t * sphericalHeckeEigenvalue₂ w t g) = if g ∈ RamanujanSelberg.KO w N then 1 else 0

section uni
variable {k : Type} [Field k] [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N : ℕ}
def IsConj : Prop := Continuous c ∧ ∀ a : k, c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)
def cpt (w : RamanujanSelberg.Pl k) : RamanujanSelberg.G k N →* GL (Fin N) (w.adicCompletion k) := GeneralLinearGroup.map
  { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
variable (N) in
def AdelicUnitarySubgroup : Subgroup (RamanujanSelberg.G k N) := Subgroup.closure {g | g.val * (g.val.map c)ᵀ = 1}
variable (N) in
def UnitaryRationalPoints₂ : Subgroup (AdelicUnitarySubgroup c N) := (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))).range.subgroupOf (AdelicUnitarySubgroup c N)
instance : MeasurableSpace (AdelicUnitarySubgroup c N) := borel _
def IsSupportedAt (T : Set (RamanujanSelberg.Pl k)) (u : RamanujanSelberg.G k N) : Prop :=
  u ∈ AdelicUnitarySubgroup c N ∧ (∀ i j, (u.val i j).1 = if i = j then 1 else 0) ∧ ∀ w ∉ T, cpt w u = 1
variable (N) in
def UnitaryAutomorphicForms : Submodule ℂ (RamanujanSelberg.G k N → ℂ) := Submodule.span ℂ {φ | (∀ g ∉ AdelicUnitarySubgroup c N, φ g = 0) ∧ ContinuousOn φ (AdelicUnitarySubgroup c N) ∧
  (∀ (γ : UnitaryRationalPoints₂ c N) g, φ (γ.1.1 * g) = φ g) ∧ ∃ U : Subgroup (AdelicUnitarySubgroup c N), IsOpen (U : Set (AdelicUnitarySubgroup c N)) ∧
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun u : U => fun g => φ (g * u.1.1)))}
def Stab (Y : Submodule ℂ (RamanujanSelberg.G k N → ℂ)) : Prop := ∀ φ ∈ Y, ∀ u ∈ AdelicUnitarySubgroup c N, (fun g => φ (g * u)) ∈ Y
def IsIrreducibleUnitaryAutomorphic (Y : Submodule ℂ (RamanujanSelberg.G k N → ℂ)) : Prop :=
  Y ≤ UnitaryAutomorphicForms c N ∧ Y ≠ ⊥ ∧ Stab c Y ∧ ∀ Y' ≤ Y, Stab c Y' → Y' = ⊥ ∨ Y' = Y
def IsSplitLocalComponent₃ (Y : Submodule ℂ (RamanujanSelberg.G k N → ℂ)) (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (lf w) N) : Prop :=
  ∃ T : σ.V →ₗ[ℂ] (RamanujanSelberg.G k N → ℂ), T ≠ 0 ∧ (∀ y, T y ∈ Y) ∧
    ∀ u, IsSupportedAt c {v | v = w ∨ UnitaryTraceFormula.IsConjugatePlace w v} u → ∀ y g, T (σ.π (cpt w u) y) g = T y (g * u)
variable (N) in
def InertHyperspecialSubgroup (w : RamanujanSelberg.Pl k) : Subgroup (RamanujanSelberg.G k N) := Subgroup.closure {u | IsSupportedAt c {w} u ∧ cpt w u ∈ RamanujanSelberg.KO w N}
def Frame (w : RamanujanSelberg.Pl k) (γ : GL (Fin N) (w.adicCompletion k)) : Prop := γ ∈ RamanujanSelberg.KO w N ∧ ∀ i j,
  (((RamanujanSelberg.finitePlaceEmbedding w γ).val * ((RamanujanSelberg.finitePlaceEmbedding w γ).val.map c)ᵀ) i j).2 w = if j = i.rev then 1 else 0
def unitarySphericalEigenvalue {n : ℕ} (w : RamanujanSelberg.Pl k) (γ : GL (Fin (2 * n + 1)) (w.adicCompletion k)) (x : Fin n → ℂ) (u : RamanujanSelberg.G k (2 * n + 1)) : ℂ :=
  ∑ᶠ h ∈ MulAction.orbit (InertHyperspecialSubgroup c (2 * n + 1) w) (u : _ ⧸ InertHyperspecialSubgroup c (2 * n + 1) w),
    dl w (1 / 4) (iwasawaExponents w (γ * cpt w h.out * γ⁻¹)) * ∏ i, x i ^ iwasawaExponents w (γ * cpt w h.out * γ⁻¹) ⟨i, by omega⟩
def baseChangeParameter {n : ℕ} (x : Fin n → ℂ) : Multiset ℂ := 1 ::ₘ (Finset.univ.val.map x + Finset.univ.val.map fun i => (x i)⁻¹)
def HasInertSatakeParameter {n : ℕ} (Y : Submodule ℂ (RamanujanSelberg.G k (2 * n + 1) → ℂ)) (w : RamanujanSelberg.Pl k) (x : Fin n → ℂ) : Prop := (∀ i, x i ≠ 0) ∧
  ∃ φ ∈ Y, φ ≠ 0 ∧ (∀ u ∈ InertHyperspecialSubgroup c _ w, ∀ g, φ (g * u) = φ g) ∧ ∀ γ, Frame c w γ → ∀ u, IsSupportedAt c {w} u → ∀ g,
    ∑ᶠ h ∈ MulAction.orbit (InertHyperspecialSubgroup c (2 * n + 1) w) (u : _ ⧸ InertHyperspecialSubgroup c (2 * n + 1) w), φ (g * h.out) = unitarySphericalEigenvalue c w γ x u * φ g
def unitaryCapelliDeterminant {H : Type} [Group H] (j : GL (Fin N) ℂ →* H) (u : ℂ) (φ : H → ℂ) (g : H) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), (σ.sign : ℤ) * (List.finRange N).foldr (fun b f x =>
    (RamanujanSelberg.lie j (single (σ b) b 1 - single b (σ b) 1) f x - I * RamanujanSelberg.lie j (single (σ b) b I + single b (σ b) I) f x) / 2 +
      if σ b = b then (u + ((N : ℂ) - 1) / 2 - b.val) * f x else 0) φ g
def HasUnitaryInfinitesimalCharacter (Y : Submodule ℂ (RamanujanSelberg.G k N → ℂ)) (τ : k →+* ℂ) (l : Multiset ℂ) : Prop := l.card = N ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : k, e (algebraMap k _ x) = τ x) →
    ∀ φ ∈ Y, ∀ u g, unitaryCapelliDeterminant (RamanujanSelberg.infinitePlaceEmbedding _ e) u φ g = (l.map (u + ·)).prod * φ g
def IsUnitaryBaseChange₂ {n : ℕ} (Y : Submodule ℂ (RamanujanSelberg.G k (2 * n + 1) → ℂ)) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (h : RamanujanSelberg.IsCuspForm φ) : Prop :=
  Polarised (⟨_, by omega, φ, h⟩ : RamanujanSelberg.Form k) ∧
  (∀ w, ¬ UnitaryTraceFormula.IsConjugatePlace w w → ∃ σ, IsSplitLocalComponent₃ c Y w σ ∧ Loc w φ σ) ∧
  (∀ w, UnitaryTraceFormula.IsConjugatePlace w w → ∃ x, HasInertSatakeParameter c Y w x ∧ ∃ ψ ∈ SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat w ψ (baseChangeParameter x)) ∧
  ∀ τ, HasUnitaryInfinitesimalCharacter Y τ (formInfinitesimalCharacter ⟨_, by omega, φ, h⟩ τ)
end uni
def AllB (P : ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k], (RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) → ℕ → Prop) : Prop :=
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (n : ℕ), ArtinGalois.FieldTowers.BaseField k → IsConj c → P k c n
def LabesseBaseChange : Prop := AllB fun k _ _ c n => ∀ Y : Submodule ℂ (RamanujanSelberg.G k (2 * n + 1) → ℂ), IsIrreducibleUnitaryAutomorphic c Y →
  (∀ w, UnitaryTraceFormula.IsConjugatePlace w w → ∃ φ ∈ Y, φ ≠ 0 ∧ ∀ u ∈ InertHyperspecialSubgroup c _ w, ∀ g, φ (g * u) = φ g) →
  (∃ w σ, ¬ UnitaryTraceFormula.IsConjugatePlace w w ∧ IsSplitLocalComponent₃ c Y w σ ∧ σ.SC) → ∃ φ h, IsUnitaryBaseChange₂ c Y φ h
def LabesseDescent : Prop := AllB fun k _ _ c n => ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (h : RamanujanSelberg.IsCuspForm φ),
  Polarised (⟨_, by omega, φ, h⟩ : RamanujanSelberg.Form k) → (∀ w, UnitaryTraceFormula.IsConjugatePlace w w → Unr w φ) → ∃! Y, IsIrreducibleUnitaryAutomorphic c Y ∧ IsUnitaryBaseChange₂ c Y φ h
def LabesseDescentSupercuspidal : Prop := AllB fun k _ _ c n => 1 ≤ n → ∀ l : (k →+* ℂ) → Multiset ℂ, ∃ m : ℕ,
  ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (h : RamanujanSelberg.IsCuspForm φ), Polarised (⟨_, by omega, φ, h⟩ : RamanujanSelberg.Form k) →
  formInfinitesimalCharacter (⟨_, by omega, φ, h⟩ : RamanujanSelberg.Form k) = l → (∀ w, UnitaryTraceFormula.IsConjugatePlace w w → Unr w φ) → (∃ w, ¬ UnitaryTraceFormula.IsConjugatePlace w w ∧ IsSupercuspidalAt w φ) →
  (∃ Y, IsIrreducibleUnitaryAutomorphic c Y ∧ IsUnitaryBaseChange₂ c Y φ h) ∧ ∀ (j : ℕ) (Y : Fin j → Submodule ℂ (RamanujanSelberg.G k (2 * n + 1) → ℂ)),
    (∀ i, IsIrreducibleUnitaryAutomorphic c (Y i) ∧ IsUnitaryBaseChange₂ c (Y i) φ h) → iSupIndep Y → j ≤ m
def SatakeMacdonaldUnitary : Prop := AllB fun k _ _ c n => ∀ w : RamanujanSelberg.Pl k, UnitaryTraceFormula.IsConjugatePlace w w → (∃ γ : GL (Fin (2 * n + 1)) _, Frame c w γ) ∧
  ∀ γ : GL (Fin (2 * n + 1)) _, Frame c w γ →
    (∃ a : ℝ, 0 < a ∧ ∀ u, IsSupportedAt c {w} u →
      torusMean (fun x : Fin n → ℂ => a * plU √(RamanujanSelberg.q w) x * unitarySphericalEigenvalue c w γ x u) = if u ∈ InertHyperspecialSubgroup c _ w then 1 else 0) ∧
    ∀ ϖ (l : Fin n → ℤ), RamanujanSelberg.Unif w ϖ → Antitone l → (∀ i, 0 ≤ l i) → ∃ (s : Finset (RamanujanSelberg.G k (2 * n + 1))) (b : _ → ℂ),
      (∀ u ∈ s, IsSupportedAt c {w} u ∧ ∃ μ, Antitone μ ∧ (∀ i, μ i.rev = -μ i) ∧ (∃ a ∈ RamanujanSelberg.KO w _, ∃ g, dpow w ϖ μ g ∧ γ * cpt w u * γ⁻¹ = g * a) ∧
        ∀ j ≤ n, ∑ i with i.val < j, μ i ≤ ∑ i with i.val < j, l i) ∧
      ∀ x : Fin n → ℂ, (∀ i, x i ≠ 0) → weylNumeratorSp l x = (∑ u ∈ s, b u * unitarySphericalEigenvalue c w γ x u) * weylNumeratorSp 0 x
def CompactUnitaryTraceFormula : Prop := (∀ (k : Type) [Field k] [NumberField k] [IsCMField k], ∃! c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k, IsConj c) ∧
  ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (N : ℕ), IsConj c →
    (∃ C : Set (AdelicUnitarySubgroup c N), IsCompact C ∧ ∀ g : AdelicUnitarySubgroup c N, ∃ γ : UnitaryRationalPoints₂ c N, γ.1 * g ∈ C) ∧
    UnitaryAutomorphicForms c N = sSup {Y | IsIrreducibleUnitaryAutomorphic c Y} ∧
    ∀ (μ : Measure (AdelicUnitarySubgroup c N)) (D : Set (AdelicUnitarySubgroup c N)) (f : AdelicUnitarySubgroup c N → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k N → ℂ)) (T : V →ₗ[ℂ] V),
      μ.IsHaarMeasure → IsFundamentalDomain (UnitaryRationalPoints₂ c N) D μ → Continuous f → HasCompactSupport f → FiniteDimensional ℂ V →
      V ≤ UnitaryAutomorphicForms c N → (∀ φ ∈ UnitaryAutomorphicForms c N, (fun g => ∫ u, f u * φ (g * u.1) ∂μ) ∈ V) →
      (∀ φ : V, (T φ).1 = fun g => ∫ u, f u * φ.1 (g * u.1) ∂μ) →
      LinearMap.trace ℂ V T = ∫ g in D, ∑' γ : UnitaryRationalPoints₂ c N, f (g⁻¹ * γ.1 * g) ∂μ
structure Count : Prop where
  satG : SatakeG
  macdonaldPlancherelGLn : MacdonaldPlancherelGL
  satakeMacdonaldOddUnitary : SatakeMacdonaldUnitary
  up : LabesseBaseChange
  down : LabesseDescentSupercuspidal
end ArtinGalois.AutomorphicAnalyticInputs
