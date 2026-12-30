import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart02

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open RamanujanBound.Change (Spectral.L2 Spectral.Op Spectral.Rep Spectral.right Spectral.cusp)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}

def box (m h : ℕ) : Finset (Fin m → ℤ) := (Fintype.piFinset fun _ => Finset.Icc (-h : ℤ) h).filter fun κ => κ ≠ 0 ∧ ∑ i, κ i = 0
def PP (h : ℕ) (α : Fin m → ℂ) : ℂ := ∏ κ ∈ box m h, (1 - ∏ i, α i ^ κ i)
def val (p : (Fin m → ℤ) →₀ ℂ) (α : Fin m → ℂ) : ℂ := p.sum fun κ c => c * ∏ i, α i ^ κ i
def Sym0 (p : (Fin m → ℤ) →₀ ℂ) : Prop := (∀ (σ : Equiv.Perm (Fin m)) κ, p (κ ∘ σ) = p κ) ∧ ∀ κ ∈ p.support, ∑ i, κ i = 0
def Alt (A : (Fin m → ℤ) → ℂ) : Prop := ∀ (σ : Equiv.Perm (Fin m)) l, A (l ∘ σ) = (Equiv.Perm.sign σ : ℤ) * A l
def rho (m : ℕ) : Fin m → ℤ := fun i => -i.val
def St_alt : Prop := ∀ m h, ∃ (p : (Fin m → ℤ) →₀ ℂ) (A : (Fin m → ℤ) → ℂ), Sym0 p ∧ (∀ α, (∀ i, α i ≠ 0) → val p α = PP h α ^ 2) ∧ Alt A ∧
  (∀ l, Antitone l → A (l + rho m) = if l = 0 then 1 else 0) ∧ ∃ r > (0 : ℝ), (p.sum fun κ c => c * A (rho m + κ)) = r
structure Hecke (v : Pl k) (e : (Fin m → ℂ) → ℂ) (ν : AdicGeneralLinear v m →₀ ℂ) : Prop where
  det : ∀ x ∈ ν.support, ‖x.val.det‖ = 1
  fix : ∀ (H : Type) [Group H] (j : AdicGeneralLinear v m →* H) φ, Fix v j (KO v m) φ → Fix v j (KO v m) (act (ν.mapDomain j) φ)
  eig : ∀ (φ : G k m → ℂ) α, (∀ i, α i ≠ 0) → Sat v φ (Finset.univ.val.map α) → act (ν.mapDomain (finitePlaceEmbedding v)) φ = e α • φ
def Delta (v : Pl k) (h : ℕ) (ν : AdicGeneralLinear v m →₀ ℂ) : Prop := Hecke v (PP h · ^ 2) ν ∧
  ∃ r > (0 : ℝ), ∀ W, IsLocalWhittakerFunction v W → Fix v (.id _) (KO v m) W → (∀ g, W g ≠ 0 → ∃ y, Uni y ∧ y⁻¹ * g ∈ KO v m) → act ν W 1 = r * W 1
structure DeltaMultipleProperties (w : Pl k) (h : ℕ) (ν : G k m →₀ ℂ) : Prop where
  on : ∀ y ∈ ν.support, ∃ x : AdicGeneralLinear w m, ‖x.val.det‖ = 1 ∧ y = finitePlaceEmbedding w x
  fix : ∀ φ, Fix w (finitePlaceEmbedding w) (KO w m) φ → Fix w (finitePlaceEmbedding w) (KO w m) (act ν φ)
  gen : ∀ φ b, Sat w φ b → act ν φ ≠ 0 → Gen h b
def Free (D : Data k n) (w : Pl k) : Prop := w ∈ D.S ∧ w ∉ D.L ∧ w ≠ D.u ∧ w ≠ D.u₀
def cls (D : Data k n) (w : Pl k) (h m : ℕ) : Set (Pl k → Fin m → ℂ) :=
  {α | ∃ φ : G k m → ℂ, Arcs.InClass α φ ∧ φ ≠ 0 ∧ Eqv D.u₀ D.δ D.ϖ φ ∧ ∃ b, Sat w φ b ∧ Gen h b}
def Hyp (D : Data k n) (𝒜 : Set (Pl k → Fin m → ℂ)) : Prop := ∀ θ > (1 : ℝ), Arcs.Hyp (fun i v => conj (D.a i v)) n θ m 𝒜

variable (k)
def St_hecke : Prop := ∀ (v : Pl k) m ϖ (p : (Fin m → ℤ) →₀ ℂ), IsUnramifiedCharacterOff 1 {v}ᶜ → Unif v ϖ → Sym0 p → ∃ ν, Hecke v (val p) ν ∧
  ∀ W A, IsLocalWhittakerFunction v W → Fix v (.id _) (KO v m) W → Alt A → (∀ l, Antitone l → A (l + rho m) = (√(q v) : ℂ) ^ twoRhoPairing l * W (dg fun j => ϖ ^ l j)) →
    act ν W 1 = p.sum fun κ c => c * A (rho m + κ)
def St_delta : Prop := ∀ (v : Pl k) m h, IsUnramifiedCharacterOff 1 {v}ᶜ → ∃ ν : AdicGeneralLinear v m →₀ ℂ, Delta v h ν
def St_locDelta : Prop := ∀ n m (D : Data k n) w h (ν₀ : AdicGeneralLinear w m →₀ ℂ), Even m → 4 ≤ m → Free D w → Delta w h ν₀ →
  ∃ (F : _ → G k m → ℂ) (μ μ' ν : _) (Λ : _) (M : _), DeltaMultipleProperties w h ν ∧ D.Loc F μ Λ M ∧ D.Loc (fun τ => act ν (F τ)) μ' Λ M
def SupremumBoundForClasses : Prop := ∀ n ≥ 1, ∀ m (h : n + 1 < m) (D : Data k n) 𝒜 ε κ (η : ℝ → ℂ) M (c σ : ℝ), Hyp D 𝒜 → D.Kern h ε κ → ContDiff ℝ ∞ η → HasCompactSupport η →
  IsModulus₂ D.S M → 0 < c → ∃ C > (0 : ℝ), ∀ x ≥ (0 : ℝ), ∀ τ, ∀ α ∈ 𝒜, ∀ φ, ‖τ‖ ≤ 1 → Real.exp ((c - 1) * x) ≤ ‖τ‖ ^ n → Arcs.InClass α φ →
    D.FixU M τ φ → Arcs.IsUniformlyBoundedBy φ 1 → Arcs.IsUniformlyBoundedBy (opD D.S (fun y => conj (near η x κ y)) φ) (C * Real.exp (-σ * x))
def St_norm : Prop := ∀ m ≥ 1, ∀ (S : Finset (Pl k)) (κ : G k m → ℂ), Continuous κ → HasCompactSupport κ → IsBiInvariantIntegralFinite κ →
  ∃ T : Spectral.Op m k, (∀ w f, Arcs.Bc f → Spectral.Rep w f → Spectral.Rep (T w) (opS S κ f)) ∧ ∀ M R (ν : G k m →₀ ℂ) (A B : ℝ), IsModulus₂ S M → Rels S R → 0 < A → 0 < B →
    (∀ y ∈ ν.support, lnd y = 0) → (∀ α φ, InF M R α φ → InF M R α (act ν φ)) →
    (∀ α φ ψ, InF M R α φ → InF M R α ψ → act ν ψ ≠ 0 → Arcs.IsUniformlyBoundedBy φ 1 → Arcs.IsUniformlyBoundedBy (opD S (fun y => conj (κ y)) φ) A ∧ Arcs.IsUniformlyBoundedBy (opS S κ φ) B) →
    ∀ w, IsCuspidalLevelRelationVector M R w → ‖T (ν.sum fun y c => c • Spectral.right y w)‖ ≤ √(A * B) * ‖ν.sum fun y c => c • Spectral.right y w‖
def St_op : Prop := ∀ n ≥ 1, ∀ m (h : n + 1 < m) (D : Data k n) w j (ν : G k m →₀ ℂ) ε κ (η : ℝ → ℂ) (c σ : ℝ), Even m → 4 ≤ m → Free D w → DeltaMultipleProperties w j ν → Hyp D (cls D w j m) →
  D.Kern h ε κ → ContDiff ℝ ∞ η → HasCompactSupport η → 0 < c →
  ∃ C : ℝ, ∀ x ≥ (0 : ℝ), ∀ τ (φ : G k m → ℂ), ‖τ‖ ≤ 1 → Real.exp ((c - 1) * x) ≤ ‖τ‖ ^ n → Arcs.Aut φ → Arcs.n2 φ < ⊤ →
    (∀ z g, ln z = 0 → φ (blockScalarDiagonal m z * g) = φ g) → D.RightConditionsAtPlaces τ φ → D.Unr φ →
    Arcs.n2 (opS D.S (near η x κ) (act ν φ)) ≤ .ofReal (C * Real.exp (-σ * x)) * Arcs.n2 φ
def St_key : Prop := ∀ n ≥ 1, ∃ s : ℕ, ∀ m (h : n + 1 < m), Even m → 4 ≤ m → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (D : Data k n) w j ν (X₀ X : ConverseChoices D h ε), Free D w → DeltaMultipleProperties w j ν →
  Hyp D (cls D w j m) → X.f₀ = X₀.f₀ → (∀ τ, X.F τ = act ν (X₀.F τ)) → X.Key s
def ConverseThickness : Prop := ∀ n ≥ 1, ∃ m > n + 1, ∀ (D : Data k n) w j, Free D w → IsUnramifiedCharacterOff 1 {w}ᶜ → Hyp D (cls D w j m) → ∃ V : G k (n + 1) → ℂ, Series D.S D.sys V
def St_places : Prop := (∀ T : Set (Pl ℚ), IsUnramifiedCharacterOff 1 T) ∧ ∀ u w : Pl ℚ, ∃ (ℓ : ℕ) (l u' : Pl ℚ), 256 ≤ ℓ ∧ (∀ v : Pl ℚ, v = l ↔ (ℓ : 𝓞 ℚ) ∈ v.asIdeal) ∧ q l = ℓ ∧
  l ≠ u ∧ l ≠ w ∧ u' ≠ u ∧ u' ≠ w ∧ u' ≠ l

end GeneralLinearForms.Converse
