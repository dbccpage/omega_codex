import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.EveryPadicField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}
variable (L R a ε par) in
structure Ctx : Prop where
  set : Setting t L R
  laws : Deligne.Laws R
  built : Built L R par
  loc : IsLocal a ε par
theorem Ctx.of [Footing] (good : GoodFieldModel.GoodField K) (std : IsStandard L.μ L.ψ) (laws : Deligne.Laws R) (h : IsLocal a ε par) : Ctx L R a ε par := by
  obtain ⟨A, hA⟩ := laws.2
  have H : Setting t L R := ⟨h.artin.1, good, ((hA K).1 good).1.parameters.1, std⟩
  obtain ⟨par₀, B⟩ := s_bijection H
  have C : IsCorrespondence a ε par₀ := ⟨B.bijection, (s_twists H B h.artin).1, (s_twists H B h.artin).2, s_duals H B, s_epsilon H B h.constants⟩
  have e : @par = @par₀ := funext fun n => funext fun π => s_unique K p t v ε par₀ par good h.artin.1 B.bijection h.correspondence.toIsBijection
    (fun σ => funext fun x => smul_left_injective ℂ one_ne_zero ((CorrespondenceTransport.rank_one h.correspondence σ x).symm.trans (CorrespondenceTransport.rank_one C σ x))) (fun n => ⟨C.factors _ _, h.correspondence.factors _ _⟩) n π
  exact ⟨H, laws, e ▸ B, h⟩
theorem Ctx.change [Footing] (H : Ctx L R a ε par) {μ ψ} {ϖ : (kv v)ˣ} (s : IsStandard μ ψ) (u : Unif v ϖ) : ∃ δ h, Ctx ⟨μ, ψ, δ, ϖ, h, u⟩ R a ε par :=
  s.2.elim fun δ h => ⟨δ, h, .of H.set.good s H.laws H.loc⟩
theorem Ctx.ex [Footing] (good : GoodFieldModel.GoodField K) (laws : Deligne.Laws R) (h : IsLocal a ε par) : ∃ L, Ctx L R a ε par :=
  (Pairs.exists_standard' K).elim fun L hL => ⟨L v, .of good (hL v) laws h⟩

variable (v t ε) in
structure St_factors : Prop where
  closed n m (φ φ' : CompletionLanglandsSubgroup t → ℂ) : IsParameter n φ → IsParameter m φ' → IsParameter n (dual φ) ∧ IsParameter (n * m) (φ * φ')
  factors n (φ : CompletionLanglandsSubgroup t → ℂ) : IsParameter n φ → ∃! x : Multiset ℂ × (ℂ → ℂ), Factors v ε φ x.1 x.2
  unique (φ : CompletionLanglandsSubgroup t → ℂ) β β' P P' : Factors v ε φ β P → Factors v ε φ β' P' → β = β' ∧ P = P'
  add (φ φ' : CompletionLanglandsSubgroup t → ℂ) β β' P P' : Factors v ε φ β P → Factors v ε φ' β' P' → Factors v ε (φ + φ') (β + β') (P * P')
  zero : Factors v ε (0 : CompletionLanglandsSubgroup t → ℂ) 0 1
  shift (φ : CompletionLanglandsSubgroup t → ℂ) β P (z : ℂ) : Factors v ε φ β P → Factors v ε (nu z * φ) (β.map (· * qs v z)) fun s => P (s + z)
  bounded (φ : CompletionLanglandsSubgroup t → ℂ) β P : Eff φ → (Factors v ε φ β P ↔ Roots v φ β ∧ P ∈ laurent v ∧ ∀ y : ℝ, P (1 / 2 + y * I) = Deligne.factor ε t v (Function.extend Subtype.val φ 0) β y)
  bar (φ : CompletionLanglandsSubgroup t → ℂ) β : Eff φ → dual φ = star φ ∧ Eff (dual φ) ∧ (Roots v φ β → Roots v (dual φ) (β.map (starRingEnd ℂ)))
  size (φ : CompletionLanglandsSubgroup t → ℂ) β P (x : ℝ) : Factors v ε φ β P → ∀ z ∈ β, z ≠ 0 ∧ (Slopes φ (Set.Ici x) → ‖z‖ ≤ q v ^ (-x))
  monomial (φ : CompletionLanglandsSubgroup t → ℂ) β P : Factors v ε φ β P → ∃ (k : ℤ) (c : ℂ), c ≠ 0 ∧ ∀ s, P s = c * qs v s ^ k
variable (v t ε) in
def St_exponent : Prop := ∀ n (φ : CompletionLanglandsSubgroup t → ℂ) β P D, IsParameter n φ → Factors v ε φ β P → RankinSelbergDefinitions.IsDif D → IntegrableOn (EpsilonFactors₂.codim (EpsilonFactors₂.inert t) (Function.extend Subtype.val φ 0)) (Set.Ioi 1) ∧
    ∃ c : ℕ, conductor φ β = c ∧ P (1 / 2) ≠ 0 ∧ ∀ s, P s = P (1 / 2) * ((q v ^ c * ‖RankinSelbergDefinitions.pv v D.val‖ ^ n : ℝ) : ℂ) ^ (1 / 2 - s)
variable (par) in
def St_split : Prop := ∀ n (π : Irr v n), (∃ (π₀ : Irr v n) (x : ℝ), π₀.Discrete ∧ π₀.Twist π (absPow x)) ∨ ∃ (m m' : ℕ) (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m') (x : ℝ),
  π.Embeds h τ τ' ∧ par π = par τ + par τ' ∧ Slopes (par τ) {x} ∧ (Slopes (par τ') {x} ∨ Slopes (par τ') (Set.Ioi x)) ∧
    ∀ π₁ σ σ', π.IsContragredient π₁ → τ.IsContragredient σ → τ'.IsContragredient σ' → π₁.Embeds ((add_comm m' m).trans h) σ' σ
variable (t) in
structure St_parts : Prop where
  spin k : Automorphic.IsChar (k + 1) (sym (t := t) k)
  parts n (φ : CompletionLanglandsSubgroup t → ℂ) : IsParameter n φ → ∃! σ, Parts φ σ
  eff (φ : CompletionLanglandsSubgroup t → ℂ) σ : Parts φ σ → (Eff φ ↔ ∀ k, Eff (σ k))
  irred (φ : CompletionLanglandsSubgroup t → ℂ) : Irred φ ↔ ∃ σ k, Irred σ ∧ NoMonodromy σ ∧ φ = σ * sym k
  cancel (σ σ' : CompletionLanglandsSubgroup t → ℂ) k k' : σ ≠ 0 → NoMonodromy σ → NoMonodromy σ' → σ * sym k = σ' * sym k' → σ = σ' ∧ k = k'
variable (v t ε) in
structure St_flat : Prop where
  mean (φ : CompletionLanglandsSubgroup t → ℂ) σ β P (g : CompletionLanglandsSubgroup t) (j : ℕ) : Parts φ σ → Factors v ε φ β P → WeilGroup.deg g.1.1 = primeDegreeK v * j →
    Deligne.cosetMean t (Function.extend Subtype.val (σ.sum fun k f => nu ((k : ℂ) / 2) * f) 0) g = FunctorialLifts₂.ps j β
  monodromy (φ : CompletionLanglandsSubgroup t → ℂ) σ β P β₀ P₀ s : Parts φ σ → Factors v ε φ β P → Factors v ε (flat σ) β₀ P₀ → β ≤ β₀ ∧ P s = P₀ s * ((β₀ - β).map fun z => -z * qs v s).prod
variable (t) in
structure St_classes : Prop where
  classes n : Set.range (WeilDeligne.weilDeligneCharacter (n := n) (t := t)) = {φ | IsParameter n φ} ∧ ∀ D D' : WeilDeligne n t, D.weilDeligneCharacter = D'.weilDeligneCharacter ↔ D.Iso D'
  trace n (D : WeilDeligne n t) σ g : Parts D.weilDeligneCharacter σ → (D.r (toWeil g)).trace = flat σ g
  kernel n (D : WeilDeligne n t) σ g : Parts D.weilDeligneCharacter σ → traceOn (D.r (toWeil g)) (D.layer 0) = σ.sum fun k f => nu (-((k : ℂ) / 2)) g * f g
variable (v t ε) in
structure St_deligne : Prop where
  roots n (D : WeilDeligne n t) β P (w : Weil t) (j : ℕ) : Factors v ε (dual D.weilDeligneCharacter) β P → WeilGroup.deg w.1 = -primeDegreeK v → traceOn (D.r w ^ j) D.core = FunctorialLifts₂.ps j β
  monodromy n (D : WeilDeligne n t) β P β₀ P₀ s : Factors v ε (dual D.weilDeligneCharacter) β P → Factors v ε (dual fun g => (D.r (toWeil g)).trace) β₀ P₀ →
    β ≤ β₀ ∧ P s = P₀ s * ((β₀ - β).map fun z => -z * qs v s).prod
variable (L) in
def St_step : Prop := ∀ n m m' (h : m + m' = n) (π : Irr v n) (τ : Irr v m) (τ' : Irr v m') β₁ β₁' P₁ β₂ β₂' P₂, π.Embeds h τ τ' →
  τ.Equation L.μ L.ψ β₁ β₁' P₁ → τ'.Equation L.μ L.ψ β₂ β₂' P₂ → π.Equation L.μ L.ψ (β₁ + β₂) (β₁' + β₂') (P₁ * P₂)
variable (L) in
def St_first : Prop := ∀ n m m' (h : m + m' = n) (π : Irr v n) (τ : Irr v m) (τ' : Irr v m') β, π.Embeds h τ τ' → quotients L.μ β (coeffs τ.ρ) ≤ quotients L.μ β (coeffs π.ρ)

end GeneralLinearForms.LocalBijection
