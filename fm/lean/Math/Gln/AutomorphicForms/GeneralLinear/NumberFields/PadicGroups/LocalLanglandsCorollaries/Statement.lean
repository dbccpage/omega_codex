import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} {p : Nat.Primes} {t : K →+* PadicAlgCl p}

def dual (φ : CompletionLanglandsSubgroup t → ℂ) (g : CompletionLanglandsSubgroup t) : ℂ := φ g⁻¹
variable (v) in
def Factors (ε : Constants) (φ : CompletionLanglandsSubgroup t → ℂ) (β : Multiset ℂ) (P : ℂ → ℂ) : Prop := ∃ (θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) (b : ℝ → Multiset ℂ) (E : ℝ → ℂ → ℂ),
  (∀ x, Eff (θ x) ∧ Roots v (θ x) (b x) ∧ E x ∈ laurent v ∧ ∀ y : ℝ, E x (1 / 2 + y * I) = Deligne.factor ε t v (Function.extend Subtype.val (θ x) 0) (b x) y) ∧
  (φ = θ.sum fun x f => nu x * f) ∧ (β = θ.sum fun x _ => (b x).map (· * qs v x)) ∧ P = fun s => θ.prod fun x _ => E x (s + x)
def conductor (φ : CompletionLanglandsSubgroup t → ℂ) (β : Multiset ℂ) : ℝ := EpsilonFactors₂.artin (EpsilonFactors₂.inert t) (Function.extend Subtype.val φ 0) β
def sym (k : ℕ) (g : CompletionLanglandsSubgroup t) : ℂ := spinChar k g.1.2
def Parts (φ : CompletionLanglandsSubgroup t → ℂ) (σ : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)) : Prop := (∀ k, NoMonodromy (σ k) ∧ ∃ d, IsParameter d (σ k)) ∧ φ = σ.sum fun k f => f * sym k
def flat (σ : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)) : CompletionLanglandsSubgroup t → ℂ := σ.sum fun k f => f * ∑ j ∈ Finset.range (k + 1), nu ((k : ℂ) / 2 - j)

variable (t n) in
structure WeilDeligne where
  r : Weil t →* Matrix (Fin n) (Fin n) ℂ
  N : Matrix (Fin n) (Fin n) ℂ
  cont : Continuous r
  rel w : r w * N = (((p : ℕ) : ℂ) ^ WeilGroup.deg w.1) • (N * r w)
  semisimple (U : Submodule ℂ (Fin n → ℂ)) : (∀ w, ∀ x ∈ U, r w *ᵥ x ∈ U) → ∃ U', IsCompl U U' ∧ ∀ w, ∀ x ∈ U', r w *ᵥ x ∈ U'
def traceOn (A : Matrix (Fin n) (Fin n) ℂ) (U : Submodule ℂ (Fin n → ℂ)) : ℂ := if h : ∀ x ∈ U, toLin' A x ∈ U then LinearMap.trace ℂ U ((toLin' A).restrict h) else 0
namespace WeilDeligne
variable (D D' : WeilDeligne n t)
def Iso : Prop := ∃ A : GL (Fin n) ℂ, A.val * D.N = D'.N * A.val ∧ ∀ w, A.val * D.r w = D'.r w * A.val
def layer (k : ℕ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (toLin' D.N) ⊓ LinearMap.range (toLin' (D.N ^ k))
def weilDeligneCharacter (g : CompletionLanglandsSubgroup t) : ℂ := ∑ k ∈ Finset.range n, (traceOn (D.r (toWeil g)) (D.layer k) - traceOn (D.r (toWeil g)) (D.layer (k + 1))) * nu ((k : ℂ) / 2) g * sym k g
def core : Submodule ℂ (Fin n → ℂ) := D.layer 0 ⊓ ⨅ (w : Weil t) (_ : WeilGroup.deg w.1 = 0), LinearMap.ker (toLin' (D.r w - 1))
end WeilDeligne

variable (v t) in
structure OfParameters (ε : Constants) : Prop where
  closed n m (φ φ' : CompletionLanglandsSubgroup t → ℂ) : IsParameter n φ → IsParameter m φ' → IsParameter n (dual φ) ∧ IsParameter (n * m) (φ * φ')
  factors n (φ : CompletionLanglandsSubgroup t → ℂ) : IsParameter n φ → ∃! x : Multiset ℂ × (ℂ → ℂ), Factors v ε φ x.1 x.2
  add (φ φ' : CompletionLanglandsSubgroup t → ℂ) β β' P P' : Factors v ε φ β P → Factors v ε φ' β' P' → Factors v ε (φ + φ') (β + β') (P * P')
  shift (φ : CompletionLanglandsSubgroup t → ℂ) β P (z : ℂ) : Factors v ε φ β P → Factors v ε (nu z * φ) (β.map (· * qs v z)) fun s => P (s + z)
  exponent n (φ : CompletionLanglandsSubgroup t → ℂ) β P D : IsParameter n φ → Factors v ε φ β P → RankinSelbergDefinitions.IsDif D → IntegrableOn (EpsilonFactors₂.codim (EpsilonFactors₂.inert t) (Function.extend Subtype.val φ 0)) (Set.Ioi 1) ∧
    ∃ c : ℕ, conductor φ β = c ∧ P (1 / 2) ≠ 0 ∧ ∀ s, P s = P (1 / 2) * ((q v ^ c * ‖RankinSelbergDefinitions.pv v D.val‖ ^ n : ℝ) : ℂ) ^ (1 / 2 - s)
  parts n (φ : CompletionLanglandsSubgroup t → ℂ) : IsParameter n φ → ∃! σ, Parts φ σ
  classes n : Set.range (WeilDeligne.weilDeligneCharacter (n := n) (t := t)) = {φ | IsParameter n φ} ∧ ∀ D D' : WeilDeligne n t, D.weilDeligneCharacter = D'.weilDeligneCharacter ↔ D.Iso D'
  trace n (D : WeilDeligne n t) σ g : Parts D.weilDeligneCharacter σ → (D.r (toWeil g)).trace = flat σ g
  roots n (D : WeilDeligne n t) β P (w : Weil t) (j : ℕ) : Factors v ε (dual D.weilDeligneCharacter) β P → WeilGroup.deg w.1 = -primeDegreeK v → traceOn (D.r w ^ j) D.core = FunctorialLifts₂.ps j β
  monodromy n (D : WeilDeligne n t) β P β₀ P₀ s : Factors v ε (dual D.weilDeligneCharacter) β P → Factors v ε (dual fun g => (D.r (toWeil g)).trace) β₀ P₀ →
    β ≤ β₀ ∧ P s = P₀ s * ((β₀ - β).map fun z => -z * qs v s).prod

variable (v) in
structure Piece : Type 1 where
  n : ℕ
  τ : Irr v n
  x : ℝ
inductive Irr.LanglandsData (whole : Prop) : ∀ {n : ℕ}, Irr v n → List (Piece v) → Prop
  | one {n : ℕ} (π τ : Irr v n) (x : ℝ) : τ.Tempered → τ.Twist π (absPow x) → LanglandsData whole π [⟨n, τ, x⟩]
  | cons {n m m' : ℕ} (h : m + m' = n) (π : Irr v n) (σ : Irr v m) (π' : Irr v m') (d : Piece v) (l : List (Piece v)) : LanglandsData whole σ [d] → LanglandsData whole π' l → (∀ e ∈ l, d.x < e.x) →
      π.Embeds h σ π' → (whole → ∃ ℓ, π.IsInduced h σ π' ℓ) → LanglandsData whole π (d :: l)
inductive Irr.Segment {d : ℕ} : Irr v d → ℕ → ∀ {n : ℕ}, Irr v n → Prop
  | zero (ρ π : Irr v d) : ρ.Iso π → Segment ρ 0 π
  | succ {n m : ℕ} (h : m + d = n) (ρ ρ' : Irr v d) (k : ℕ) (τ : Irr v m) (π : Irr v n) : ρ.Twist ρ' (absPow 1) → Segment ρ' k τ → π.Embeds h τ ρ → Segment ρ (k + 1) π
inductive Irr.Support : ∀ {n : ℕ}, Irr v n → Multiset (Σ d, Irr v d) → Prop
  | cusp {n : ℕ} (ρ : Irr v n) : ρ.Supercuspidal → Support ρ {⟨n, ρ⟩}
  | step {n m m' : ℕ} (h : m + m' = n) (π : Irr v n) (τ : Irr v m) (τ' : Irr v m') S S' : π.Embeds h τ τ' → Support τ S → Support τ' S' → Support π (S + S')
variable (v m) in
def MirahoricSubgroup (l : ℕ) : Set (GLv v (m + 1)) := {κ | κ ∈ KO v (m + 1) ∧ ∀ b, ‖κ.val (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ (q v ^ l)⁻¹}
def Irr.HasLevel (π : Irr v (m + 1)) (c : ℕ) : Prop := ∀ l, Set.finrank ℂ {x | Fixed π.ρ (MirahoricSubgroup v m l) x} = if c ≤ l then (m + (l - c)).choose m else 0
def Irr.hecke (π : Irr v n) (y : GLv v n) (x : π.V) : π.V := ∑ᶠ c ∈ MulAction.orbit (KO v n) (y : GLv v n ⧸ KO v n), π.ρ c.out x
def Irr.Satake (π : Irr v n) (β : Multiset ℂ) : Prop := β.card = n ∧ ∃ x ≠ 0, Fixed π.ρ (KO v n) x ∧
  ∀ ϖ, Unif v ϖ → ∀ i ≤ n, π.hecke (blockScalarDiagonal i ϖ) x = (((√(q v) : ℝ) : ℂ) ^ (i * (n - i)) * β.esymm i) • x

section
variable (μ : Measure (kv v)) (ψ : AddChar (kv v) ℂ)
def IsZeta (β : Multiset ℂ) (Φ : Mx n (kv v) → ℂ) (c : GLv v n → ℂ) (F : ℂ → ℂ) : Prop := F ∈ laurent v ∧
  ∀ᶠ s in comap re atTop, Integrable (integrand Φ c s) (muM μ n n) ∧ F s = eulerFactorPolynomial β (qs v s) * ∫ x, integrand Φ c s x ∂muM μ n n
def fourier (Φ : Mx n (kv v) → ℂ) (y : Mx n (kv v)) : ℂ := ∫ x, Φ x * ψ (of x * of y).trace ∂muM μ n n
def Irr.Equation (π : Irr v n) (β β' : Multiset ℂ) (P : ℂ → ℂ) : Prop := ∀ Φ ∈ TsF (kv v) n, ∀ c ∈ coeffs π.ρ,
  ∃ F F', IsZeta μ β Φ c F ∧ IsZeta μ β' (fourier μ ψ Φ) (fun h => c h⁻¹) F' ∧ ∀ s, F' (1 - s) = P s * F s
def quotients (β : Multiset ℂ) (C : Set (GLv v n → ℂ)) : Submodule ℂ (ℂ → ℂ) := Submodule.span ℂ {F | ∃ Φ ∈ TsF (kv v) n, ∃ c ∈ C, IsZeta μ β Φ c F}
def Irr.StandardFactors (π : Irr v n) (β β' : Multiset ℂ) (P : ℂ → ℂ) : Prop :=
  π.Equation μ ψ β β' P ∧ quotients μ β (coeffs π.ρ) = laurent v ∧ quotients μ β' (dualCoeffs π.ρ) = laurent v
variable (ϖ : (kv v)ˣ)
def Irr.Rankin (le : m ≤ n) (π : Irr v n) (π' : Irr v m) (β : Multiset ℂ) (P : ℂ → ℂ) : Prop := ∃ e : ℂ, π'.ρ (-1) = e • 1 ∧
  Pairs.HasFactors μ ψ ϖ le (Pairs.rankinSelbergData (Pairs.whittakerModel π.ρ ψ) (Pairs.whittakerModel π'.ρ ψ⁻¹)) β fun s => e ^ (n - 1) * P s
def PairOfData (l l' : List (Piece v)) (β : Multiset ℂ) (P : ℂ → ℂ) : Prop := ∃ (b : Piece v → Piece v → Multiset ℂ) (E : Piece v → Piece v → ℂ → ℂ),
  (∀ d ∈ l, ∀ e ∈ l', (∀ le, Irr.Rankin μ ψ ϖ le d.τ e.τ (b d e) (E d e)) ∧ ∀ le, Irr.Rankin μ ψ ϖ le e.τ d.τ (b d e) (E d e)) ∧
  β = ((l ×ˢ l').map fun y => (b y.1 y.2).map (· * qs v (y.1.x + y.2.x))).sum ∧ P = fun s => ((l ×ˢ l').map fun y => E y.1 y.2 (s + (y.1.x + y.2.x))).prod
end

section
variable (a : Weil t →ₜ* (kv v)ˣ) (ε : Constants) (par : Map v t)
def GivesData : Prop := ∀ n (π : Irr v n), (∃ l, π.LanglandsData False l) ∧ ∀ whole l, π.LanglandsData whole l → par π = (l.map fun d => nu d.x * par d.τ).sum
def KeepsStandard : Prop := ∀ n (π : Irr v n) μ ψ β β' P P', IsStandard μ ψ → Factors v ε (par π) β P → Factors v ε (dual (par π)) β' P' → π.StandardFactors μ ψ β β' P
def KeepsLevels : Prop := ∀ m (π : Irr v (m + 1)) l β P (c : ℕ), π.LanglandsData True l → Factors v ε (par π) β P → conductor (par π) β = c → π.HasLevel c
def KeepsSatake : Prop := ∀ n (π : Irr v n), ((∃ x ≠ 0, Fixed π.ρ (KO v n) x) ↔ ∀ g ∈ degreeZero t, par π g = n) ∧ ((∃ x ≠ 0, Fixed π.ρ (KO v n) x) → ∃ β, π.Satake β) ∧
  Set.finrank ℂ {x | Fixed π.ρ (KO v n) x} ≤ 1 ∧ ∀ β, π.Satake β ↔ ∀ (g : CompletionLanglandsSubgroup t) (j : ℕ), WeilGroup.deg g.1.1 = primeDegreeK v * j → par π g = FunctorialLifts₂.ps j β
def KeepsSegments : Prop := ∀ n (π : Irr v n), (∀ d (ρ : Irr v d) (k : ℕ), ρ.Supercuspidal → (ρ.Segment k π ↔ par π = nu ((k : ℂ) / 2) * par ρ * sym k)) ∧
  (π.Discrete → ∃ (d : ℕ) (ρ : Irr v d) (k : ℕ), ρ.Supercuspidal ∧ ρ.Segment k π)
def KeepsSupports : Prop := ∀ n (π : Irr v n) σ, Parts (par π) σ → (∃ S, π.Support S ∧ (S.map fun ρ => par ρ.2).sum = flat σ) ∧
  (π.Discrete → ∀ S, π.Support S → (S.map fun ρ => par ρ.2).sum = flat σ)
def ChangesCharacter : Prop := ∀ (μ μ' : Measure (kv v)) ψ ψ' δ, IsStandard μ ψ → WeightedShifting.IsSelfDual μ' ψ' δ → (∃ c : (kv v)ˣ, ψ' = ψ.mulShift c.val) ∧
  ∀ g : CompletionLanglandsSubgroup t, ψ' = ψ.mulShift (a (toWeil g)).val → ∀ d (r : CompletionLanglandsSubgroup t →* Matrix (Fin d) (Fin d) ℂ) n (π : Irr v n) β P,
    (∀ β', (∀ h, (r h).trace = par π h) → π.StandardFactors μ ψ β β' P → π.StandardFactors μ' ψ' β β' fun s => (r g).det * absPow (d * (s - 1 / 2)) (a (toWeil g)) * P s) ∧
    ∀ m (le : m ≤ n) (π' : Irr v m) ϖ, Unif v ϖ → (∀ h, (r h).trace = par π h * par π' h) → π.Rankin μ ψ ϖ le π' β P →
      π.Rankin μ' ψ' ϖ le π' β fun s => (r g).det * absPow (d * (s - 1 / 2)) (a (toWeil g)) * P s
def KeepsPairs : Prop := ∀ n m (π : Irr v n) (π' : Irr v m) l l' μ ψ ϖ β P, IsStandard μ ψ → Unif v ϖ → π.LanglandsData False l → π'.LanglandsData False l' →
  Factors v ε (par π * par π') β P → PairOfData μ ψ ϖ l l' β P
def HasWeilDeligne : Prop := ∀ n > 0, (∀ π : Irr v n, ∃ D : WeilDeligne n t, par π = dual D.weilDeligneCharacter) ∧ (∀ D : WeilDeligne n t, ∃ π : Irr v n, par π = dual D.weilDeligneCharacter) ∧
  ∀ (π π' : Irr v n) (D D' : WeilDeligne n t), par π = dual D.weilDeligneCharacter → par π' = dual D'.weilDeligneCharacter → (π.Iso π' ↔ D.Iso D')
def Characterised : Prop := ∀ (par' : Map v t) μ ψ ϖ, IsStandard μ ψ → Unif v ϖ →
  (∀ n (π : Irr v n), π.Tempered → π.Supercuspidal → IsParameter n (par' π) ∧ Irred (par' π) ∧ NoMonodromy (par' π)) →
  (∀ (π : Irr v 1) g, π.Tempered → π.ρ (blockScalarDiagonal 1 (a (toWeil g))) = par' π g • 1) →
  (∀ n m (lt : m < n) (π : Irr v n) (π' : Irr v m), π.Tempered → π.Supercuspidal → π'.Tempered → π'.Supercuspidal →
    ∃ β P, Factors v ε (par' π * par' π') β P ∧ π.Rankin μ ψ ϖ lt.le π' β P) →
  ∀ n (π : Irr v n), π.Tempered → π.Supercuspidal → par' π = par π
structure Corollaries : Prop extends OfParameters v t ε where
  data : GivesData par
  standard : KeepsStandard ε par
  levels : KeepsLevels ε par
  satake : KeepsSatake par
  segments : KeepsSegments par
  supports : KeepsSupports par
  character : ChangesCharacter a par
  pairs : KeepsPairs ε par
  weilDeligne : HasWeilDeligne par
  characterised : Characterised a ε par
structure IsLocal : Prop where
  artin : IsArtinMap t v a
  constants : IsDeligneLanglands ε
  correspondence : IsCorrespondence a ε par
end

def AtGoodFields : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v a (ε : Constants) (par : Map v t),
  GoodFieldModel.GoodField K → IsLocal a ε par → Corollaries a ε par
def Transport : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (p : Nat.Primes) (t : K →+* PadicAlgCl p) (t' : K' →+* PadicAlgCl p) v v' a a' (ε : Constants)
  (par : Map v t) (par' : Map v' t') (e : kv v ≃+* kv v'), GoodFieldModel.GoodField K → IsLocal a ε par → IsLocal a' ε par' → Continuous e → (∃ h, SameCompletion (move h t) t' e) ∧
    ∀ h, SameCompletion (move h t) t' e → (∀ g : LG p, g ∈ CompletionLanglandsSubgroup t ↔ (h, 1) * g * (h, 1)⁻¹ ∈ CompletionLanglandsSubgroup t') ∧
      ∀ n (π : Irr v n) π' (g : CompletionLanglandsSubgroup t) (g' : CompletionLanglandsSubgroup t'), π.Along e π' → g'.1 = (h, 1) * g.1 * (h, 1)⁻¹ → par' π' g' = par π g
def AreComponents (Y : RealIsobaricSum K) (σ : ∀ i, Irr v (Y.f i).n) : Prop := ∀ i, ∃ j, IsComponent (Y.f i) (σ i).ρ j
def Transfers : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (p : Nat.Primes) (t : K →+* PadicAlgCl p) (t' : E →+* PadicAlgCl p) v w a a' (ε : Constants)
  (par : Map v t) (par' : Map w t'), GoodFieldModel.GoodField K → GoodFieldModel.GoodField E → t'.comp (algebraMap K E) = t → IsLocal a ε par → IsLocal a' ε par' → CompletionLanglandsSubgroup t' ≤ CompletionLanglandsSubgroup t ∧
    (∀ n (π : Irr v n) γ, π.Global γ → (∃ Y σ, Has Y (res E γ) ∧ AreComponents (v := w) Y σ) ∧ ∀ Y σ, Has Y (res E γ) → AreComponents Y σ →
      ∀ (g : CompletionLanglandsSubgroup t) (g' : CompletionLanglandsSubgroup t'), g.1 = g'.1 → ∑ i, par' (σ i) g' = par π g) ∧
    ((∀ w' : Pl E, w'.under (𝓞 K) = v → w' = w) → ∀ n (π : Irr w n) δ, π.Global δ → (∃ Y σ, Has Y (WhittakerExponentBound.ind E δ : Sys K) ∧ AreComponents (v := v) Y σ) ∧
      ∀ Y σ, Has Y (WhittakerExponentBound.ind E δ : Sys K) → AreComponents Y σ → ∑ i, par (σ i) = Automorphic.ind (H := (CompletionLanglandsSubgroup t').subgroupOf (CompletionLanglandsSubgroup t)) fun g => par' π ⟨g.1.1, g.2⟩) ∧
    ∀ (ι : kv v →+* PadicAlgCl p) (ι' : kv w →+* PadicAlgCl p) (u : Weil t) (u' : Weil t'), Continuous ι → Continuous ι' → ι.comp (algebraMap K (kv v)) = t → ι'.comp (algebraMap E (kv w)) = t' →
      u.1 = u'.1 → ι (a u).val = ∏ᶠ c : Weil t ⧸ (Weil t').subgroupOf (Weil t), c.out.1 • ι' (a' u').val
def EveryExtension : Prop := ∀ (p : Nat.Primes) (F F' : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] F' → F ≤ F' →
  ∃ (K E : Type) (_ : Field K) (_ : NumberField K) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (v : Pl K) (w : Pl E) (ι : kv v →+* PadicAlgCl p) (ι' : kv w →+* PadicAlgCl p),
    Topology.IsEmbedding ι ∧ Set.range ι = F ∧ Topology.IsEmbedding ι' ∧ Set.range ι' = F' ∧ GoodFieldModel.GoodField K ∧ GoodFieldModel.GoodField E ∧ (∀ w' : Pl E, w'.under (𝓞 K) = v ↔ w' = w) ∧
    (ι'.comp (algebraMap E (kv w))).comp (algebraMap K E) = ι.comp (algebraMap K (kv v)) ∧ ∃ a a', ∃ (ε : Constants) (par : Map v (ι.comp (algebraMap K (kv v)))) (par' : Map w (ι'.comp (algebraMap E (kv w)))),
      IsLocal a ε par ∧ IsLocal a' ε par'
def LocalLanglandsCorollaries : Prop := EveryExtension ∧ AtGoodFields ∧ Transport ∧ Transfers

end GeneralLinearForms.LocalBijection
