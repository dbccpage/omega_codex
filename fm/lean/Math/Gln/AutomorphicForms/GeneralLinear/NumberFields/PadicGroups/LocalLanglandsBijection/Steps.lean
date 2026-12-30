import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InjectivityStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.UnitaryCharacters
import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {n m : ℕ} {ι : Type}

variable (L n) in
structure Space where
  W : Submodule ℂ (GLv v n → ℂ)
  pos : 0 < n
  ne : W ≠ ⊥
  whittaker : ∀ w ∈ W, Pairs.IsWhittaker L.ψ w ∧ L.Tempered w
  move : ∀ w ∈ W, ∀ ν, act ν w ∈ W
  flip : ∀ w ∈ W, star (Pairs.sharp n w) ∈ W
  centre : ∃ ω : (kv v)ˣ →* ℂ, (∀ z, ‖ω z‖ = 1) ∧ ∀ w ∈ W, Pairs.Central ω w
variable (L t n) in
structure Model extends Space L n where
  φ : CompletionLanglandsSubgroup t → ℂ
  char : Automorphic.IsChar n φ
variable (v) in
def FewRoots (d : ℕ) (β : Multiset ℂ) : Prop := β.card ≤ d ∧ ∀ z ∈ β, ∃ r < d, ‖z‖ = q v ^ (-((r : ℕ) : ℝ) / 2)
def Space.pairData (A : Space L n) (B : Space L m) : Set (Datum v n m) := rankinSelbergData A.W {w | star w ∈ B.W}
def Space.Equation (A : Space L n) (B : Space L m) (le : m ≤ n) (β : Multiset ℂ) (w : ℂ) (a : ℕ) : Prop :=
  ‖w‖ = 1 ∧ FewRoots v (n * m) β ∧ HasFactors L.μ L.ψ L.ϖ le (A.pairData B) β fun s => w * ((q v ^ a : ℝ) : ℂ) ^ (1 / 2 - s)
def Space.Regular (A : Space L n) : Prop := ∃ β w a, A.Equation A le_rfl β w a
def Coherent (S : ∀ n, Set (Model t L n)) : Prop := ∀ n m (le : m ≤ n), ∀ M ∈ S n, ∀ M' ∈ S m, ∃ β w a, Roots v (M.φ * star M'.φ) β ∧ M.toSpace.Equation M'.toSpace le β w a
def Irr.Fits (π : Irr v n) (A : Space L n) : Prop := ∃ Λ, Set.BijOn (π.coef Λ) Set.univ A.W
variable (L) in
def form (w w' : GLv v n → ℂ) : ℂ := Pairs.zeta L.μ L.ϖ n (Datum.left ⟨w, star w', fun r => if ‖r‖ ≤ 1 then 1 else 0⟩ le_rfl) 1
variable (L) in
def size (w : GLv v n → ℂ) : ℝ := (form L w w).re
def limits (U : Ultrafilter ι) (A : ι → Space L n) : Set (GLv v n → ℂ) :=
  {w | ∃ (e : Level v) (x : ι → GLv v n → ℂ), (∀ i, x i ∈ (A i).W ∧ IsCongruenceRightInvariant v e.1 (x i)) ∧ Tendsto x U (𝓝 w)}
def IsLimit (U : Ultrafilter ι) (M : ι → Model t L n) (M' : Model t L n) : Prop :=
  ↑M'.W ⊆ limits U (fun i => (M i).toSpace) ∧ Tendsto (fun i => (M i).φ) U (𝓝 M'.φ) ∧ ∀ᶠ i in U, (degreeZero t).EqOn (M i).φ M'.φ
def derived (S : ∀ n, Set (Model t L n)) (n : ℕ) : Set (Model t L n) := {M' | ∃ (ι : Type) (U : Ultrafilter ι) (M : ι → Model t L n), (∀ i, M i ∈ S n) ∧ IsLimit U M M'}
def Symmetric (S : ∀ n, Set (Model t L n)) : Prop := ∀ n, ∀ M ∈ S n,
  (∃ M' ∈ S n, M'.φ = star M.φ ∧ ↑M'.W = (fun w g => conj (w (dg (fun i => (-1) ^ i.val) * g))) '' (M.W : Set (GLv v n → ℂ))) ∧
  ∀ y : ℝ, ∃ M' ∈ S n, M'.φ = nu (y * I) * M.φ ∧ ↑M'.W = Pairs.twist (absPow (y * I)) '' (M.W : Set (GLv v n → ℂ))
variable (t L) in
def cuspModels (R : Family) (n : ℕ) : Set (Model t L n) := {M | ∃ (π : Irr v n) (γ : Sys K), π.Global γ ∧ π.Fits M.toSpace ∧ M.φ = fun g : CompletionLanglandsSubgroup t => R t γ g}
def NearlyKill (e : Level v) (S : Finset (GLv v n →₀ ℂ)) (ε : ℝ) : Prop := ∃ (U : Subgroup (GLv v n)) (c : GLv v n ⧸ U →₀ ℂ), ↑U = e.grp n ∧ (∀ κ ∈ U, ∀ x, c (κ • x) = c x) ∧
  ∑ ν ∈ S, ((ν.sum fun g a => a • c.mapDomain (g • ·)).sum fun _ z => ‖z‖ ^ 2) < ε * c.sum fun _ z => ‖z‖ ^ 2

variable (v t) in
structure St_roots : Prop where
  roots d (φ : CompletionLanglandsSubgroup t → ℂ) β : Automorphic.IsChar d φ → Roots v φ β → FewRoots v d β ∧ (β.map (sp (q v) 0 1)).sum.re ≤ d ∧ β.count 1 = ip φ 1 ∧ ∀ c,
    ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, Function.extend Subtype.val φ 0 ((τ.1, c) : LG p) ∂Measure.haar = (β.map (sp (q v) 0 c)).sum
  monodromy (φ : CompletionLanglandsSubgroup t → ℂ) β : Eff φ → Roots v (φ * star φ) β → (NoMonodromy φ ↔ ∀ z ∈ β, ‖z‖ = 1)
  clifford (φ δ : CompletionLanglandsSubgroup t → ℂ) (μ : Measure (CompletionLanglandsSubgroup t)) [μ.IsHaarMeasure] : Eff φ → Irred δ → ∫ g in degreeZero t, φ g * conj (δ g) ∂μ ≠ 0 → ∃ y : ℝ, Eff (nu (y * I) * φ - δ)
variable (t L)
structure St_uniform : Prop where
  degree n m (le : m ≤ n) (e : Level v) Φ : ∃ C : ℤ, ∀ (A : Space L n) (B : Space L m) β w a F, A.Equation B le β w a → ∀ d ∈ A.pairData B, d.Φ = Φ → IsCongruenceRightInvariant v e.1 d.W → IsCongruenceRightInvariant v e.1 d.W' →
    IsRatio L.μ L.ϖ n β (d.left le) F → F ∈ Submodule.span ℂ ((fun (j : ℤ) (s : ℂ) => qs v s ^ j) '' Set.Icc (-C) (C - a))
  bound n (e : Level v) : ∃ S : Finset (GLv v n), ∀ σ > (0 : ℝ), ∃ C : ℝ, ∀ A : Space L n, A.Regular → ∀ w ∈ A.W, IsCongruenceRightInvariant v e.1 w → size L w ≤ C * ∑ g ∈ S, ‖w g‖ ^ 2 ∧
    ∀ l, ∀ κ ∈ KO v n, ‖w (diagPow L.ϖ l * κ)‖ ≤ C * q v ^ (σ * ∑ i, |(l i : ℝ)| - twoRhoPairing l / 2) * ∑ g ∈ S, ‖w g‖
  value n (e : Level v) g : ∃ C : ℝ, ∀ A : Space L n, ∀ w ∈ A.W, IsCongruenceRightInvariant v e.1 w → ‖w g‖ ^ 2 ≤ C * size L w
structure St_form : Prop where
  zero n (A B : Space L n) β w a w' a' F : A.Equation A le_rfl β w a → B.Equation B le_rfl β w' a' → ∀ d ∈ A.pairData B, d.Φ 0 = 0 → IsRatio L.μ L.ϖ n β (d.left le_rfl) F → F 0 = 0
  inner n (A : Space L n) : ∃ b : InnerProductSpace.Core ℂ A.W, ∀ w w', b.inner w' w = form L w.1 w'.1
  invariant n (A : Space L n) y : A.Regular → ∀ w ∈ A.W, ∀ w' ∈ A.W, form L (fun g => w (g * y)) (fun g => w' (g * y)) = form L w w'
  kirillov n (A : Space L n) : A.Regular → ∀ w ∈ A.W, (∀ g, RankinSelbergDefinitions.IsUnipotentFromRow (n - 1) g → w g = 0) → w = 0
def St_regular : Prop := ∀ n (A : Space L n), A.Regular → (∃ π : Irr v n, π.Fits A) ∧ ∀ (π : Irr v n) Λ, Set.BijOn (π.coef Λ) Set.univ A.W →
  π.Tempered ∧ π.OneWhittaker L Λ ∧ ∀ b : InnerProductSpace.Core ℂ π.V, (∀ g x y, b.inner (π.ρ g x) (π.ρ g y) = b.inner x y) → ∃ r > (0 : ℝ), ∀ x, (b.inner x x).re = r * size L (π.coef Λ x)
def St_same : Prop := (∀ n m (le : m ≤ n) (A : Space L n) B β w a β' w' a', A.Equation B le β w a → A.Equation B le β' w' a' → (β, w, a) = (β', w', a')) ∧
  ∀ (S : ∀ n, Set (Model t L n)) n, Coherent S → ∀ M ∈ S n, ∀ M' ∈ S n, (M.φ = M'.φ ↔ M.W = M'.W)
def St_limitSpace : Prop := ∀ n (ι : Type) (U : Ultrafilter ι) (A : ι → Space L n), (∀ i, (A i).Regular) → (∃ w ∈ limits U A, w ≠ 0) → ∃ A' : Space L n, ↑A'.W = limits U A
def St_limitEquation : Prop := ∀ n m (le : m ≤ n) (ι : Type) (U : Ultrafilter ι) (A : ι → Space L n) (B : ι → Space L m) (β : ι → Multiset ℂ) (w : ι → ℂ) (a : ι → ℕ) (A' : Space L n) (B' : Space L m),
  (∀ i, (A i).Equation (B i) le (β i) (w i) (a i)) → ↑A'.W ⊆ limits U A → ↑B'.W ⊆ limits U B → ∃ (d : ℕ) (z : ι → Fin d → ℂ) (z' : Fin d → ℂ) (w' : ℂ) (a' : ℕ),
    A'.Equation B' le (List.ofFn z') w' a' ∧ Tendsto z U (𝓝 z') ∧ Tendsto w U (𝓝 w') ∧ ∀ᶠ i in U, a i = a' ∧ β i = List.ofFn (z i) ∧ ∀ j, ‖z i j‖ = ‖z' j‖
def St_limit : Prop := ∀ S : ∀ n, Set (Model t L n), Coherent S → S ≤ derived S ∧ Coherent (derived S) ∧ (Symmetric S → Symmetric (derived S)) ∧
  ∀ n (ι : Type) (U : Ultrafilter ι) (M : ι → Model t L n), (∀ i, M i ∈ S n) → (∃ w ∈ limits U fun i => (M i).toSpace, w ≠ 0) → ∃ M', IsLimit U M M' ∧ ↑M'.W = limits U fun i => (M i).toSpace
def St_closed : Prop := ∀ (S : ∀ n, Set (Model t L n)) n (ι : Type) (U : Ultrafilter ι) (M : ι → Model t L n) (w : ι → GLv v n → ℂ) (e : Level v) (π : Irr v n) x, Coherent S → x ≠ 0 →
  (∀ i, M i ∈ S n ∧ w i ∈ (M i).W ∧ IsCongruenceRightInvariant v e.1 (w i) ∧ size L (w i) = 1) → (∀ ν, comb π.ρ ν x = 0 → Tendsto (fun i => size L (act ν (w i))) U (𝓝 0)) → ∃ M', IsLimit U M M' ∧ π.Fits M'.toSpace

variable (R : Family)
structure Setting : Prop where
  place : PlaceOf t v
  good : GoodFieldModel.GoodField K
  recAt : GoodFieldModel.IsRecAt K R
  std : IsStandard L.μ L.ψ
structure St_rules : Prop where
  premises : Pairs.Premises K
  congr γ δ (g : CompletionLanglandsSubgroup t) : IsWeaklyAutomorphic γ → γ =ᶠ[cofinite] δ → R t δ g = R t γ g
  sum Y γ (g : CompletionLanglandsSubgroup t) : Has Y γ → R t γ g = ∑ i, R t (FunctorialLifts₂.sat (Y.f i)) g
  bar (γ : Sys K) : IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (cj γ) ∧ ∀ g : CompletionLanglandsSubgroup t, R t (cj γ) g = conj (R t γ g)
  norm (y : ℝ) : IsWeaklyAutomorphic (ch fun u : Pl K => qs u (y * I)) ∧ ∀ g : CompletionLanglandsSubgroup t, R t (ch fun u => qs u (y * I)) g = nu (y * I) g
def St_cusp : Prop := Coherent (cuspModels t L R) ∧ Symmetric (cuspModels t L R) ∧ ∀ n (π : Irr v n) γ, π.Global γ → ∃ M : Model t L n, π.Fits M.toSpace ∧ M.φ = fun g : CompletionLanglandsSubgroup t => R t γ g
variable (v) in
def St_truncate : Prop := ∀ n (π : Irr v n) (e : Level v) x S, ∀ ε > (0 : ℝ), π.Tempered → x ≠ 0 → Fixed π.ρ (e.grp n) x → (∀ ν ∈ S, comb π.ρ ν x = 0) → NearlyKill e S ε
variable (v) in
def St_poincare : Prop := ∀ n > 0, ∀ (e : Level v) (S : Finset (GLv v n)), ∃ F : G K n → ℂ, GodementJacquet.IsBoundedAutomorphicScalarFixed F ∧ RankinSelbergDefinitions.IsCuspidalFunction₂ F ∧ F 1 = 1 ∧
  ∀ h, (∀ κ ∈ e.grp n, F (h * finitePlaceEmbedding v κ) = F h) ∧ ∀ g ∈ S, g ∉ e.grp n → F h * F (h * finitePlaceEmbedding v g) = 0
def St_near : Prop := ∀ n > 0, ∀ (e : Level v) (S : Finset (GLv v n →₀ ℂ)) ε, NearlyKill e S ε → ∃ M ∈ cuspModels t L R n, ∃ w ∈ M.W, IsCongruenceRightInvariant v e.1 w ∧ size L w = 1 ∧ ∑ ν ∈ S, size L (act ν w) < ε
variable {t} in
def ByLimits (par : Map v t) : Prop := ∀ n (π : Irr v n), π.Tempered → ∃ M ∈ derived (cuspModels t L R) n, π.Fits M.toSpace ∧ par π = M.φ
def St_tempered : Prop := (∃ par : Map v t, ByLimits L R par) ∧ ∀ n m m' (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m'), τ.Tempered → τ'.Tempered →
  (∃ π : Irr v n, π.Embeds h τ τ') ∧ ∀ π : Irr v n, π.Embeds h τ τ' → π.Tempered ∧ ∃ ℓ, π.IsInduced h τ τ' ℓ

variable {t} (par : Map v t)
def St_contained : Prop := ∀ n m m' r (h : m + m' = n) (π : Irr v n) τ τ' (σ : Irr v r), π.Embeds h τ τ' → τ.Tempered → τ'.Tempered → σ.Tempered → Irred (par σ) →
  max (ip (par τ) (par σ)) (ip (par τ') (par σ)) ≤ ip (par π) (par σ)
def St_continuous : Prop := ∀ n m m' (h : m + m' = n) (π : ℝ → Irr v n) (τ : ℝ → Irr v m) (τ' : Irr v m'), (τ 0).Tempered → τ'.Tempered →
  (∀ y : ℝ, (τ 0).Twist (τ y) (absPow (y * I)) ∧ (π y).Embeds h (τ y) τ') → ContinuousAt (fun y => par (π y)) 0
def St_discrete : Prop := ∀ n (π : Irr v n), π.Discrete → Irred (par π) ∧ (π.Supercuspidal ↔ NoMonodromy (par π))
def Reached (φ : CompletionLanglandsSubgroup t → ℂ) : Prop := ∃ (n : ℕ) (π : Irr v n), π.Tempered ∧ par π = φ
def St_sum : Prop := ∀ n (π : Irr v n), π.Tempered → (∀ m m' (h : m + m' = n) τ τ', π.Embeds h τ τ' → τ.Tempered → τ'.Tempered → par π = par τ + par τ') ∧
  (Irred (par π) → π.Discrete) ∧ ∀ δ, Irred δ → Eff (par π - δ) → Reached par δ
def St_steinberg : Prop := ∀ g : CompletionLanglandsSubgroup t, g.1.1 = 1 → g ≠ 1 → ∃ φ, Reached par φ ∧ φ g ≠ φ 1
def St_onto : Prop := ∀ φ : CompletionLanglandsSubgroup t → ℂ, Eff φ → φ ≠ 0 → Reached par φ
variable (t)
def St_slopes : Prop := (∀ n (φ : CompletionLanglandsSubgroup t → ℂ), IsParameter n φ ↔ φ 1 = n ∧ Slopes φ Set.univ) ∧
  Set.InjOn (fun a : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ) => a.sum fun x θ => nu x * θ) {a | ∀ x, Eff (a x)}
variable {t} in
structure Built : Prop where
  byLimits : ByLimits L R par
  bijection : IsBijection par
  global : IsGlobal R par
  slopes n (π : Irr v n) x : (π.Pure L x ↔ Slopes (par π) {x}) ∧ (π.Above L x ↔ Slopes (par π) (Set.Ioi x))
def St_bijection : Prop := ∃ par : Map v t, Built L R par
def St_soluble : Prop := ∀ (p : Nat.Primes) (F : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] F → Group.IsSolvable Gal(F/ℚ_[p])
def St_everyField : Prop := EveryField

end GeneralLinearForms.LocalBijection
