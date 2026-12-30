import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.LaurentMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FoundationStatement
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LimitStatements
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.HodgeFamilies.SpanningClasses
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.HodgeFamilies.ChartJetStatements
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part08

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
open PeriodBoundJetGap (Fld)
local notation "ℤi" => GaussianInt
local notation "ιc" => GaussianInt.toComplex
variable {m n k l : ℕ} {Δ : Fam m n k}

structure Geo (x : UniversalCover₂ Δ.x) where
  a : ℕ
  c : Fin m → ℤi
  un : (Fin m → ℂ) → Fin m → ℂ
  un_eq : ∀ v i, un v i = (v i + c i) / 2 ^ a
  v₀ : Fin m → ℂ
  v₀_eq : un v₀ = vv x ∧ ‖v₀‖ ≤ 3 / 4
  r : ℝ
  r_pos : 0 < r
  P : Fin Δ.d → ℂ
  far : 9 * r < ‖universalCoverComplexValue x‖ ∧ ∀ i, 9 * r < ‖P i‖ ∧ 9 * r < ‖P i - universalCoverComplexValue x‖ ∧ ∀ i' ≠ i, 9 * r < ‖P i - P i'‖
  root : ∀ v ∈ closedBall 0 2, MvPolynomial.aeval (un v) Δ.De ≠ 0 ∧ ∀ i, ∃ z ∈ ball (P i) r, MvPolynomial.aeval (zv z (un v)) Δ.s₀ = 0
  sec : ℂ × (Fin m → ℂ) → UniversalCover₂ Δ.x
  cont : ContinuousOn sec (closedBall (universalCoverComplexValue x) (2 * r) ×ˢ closedBall 0 2)
  sec_eq : sec (universalCoverComplexValue x, v₀) = x ∧ ∀ p ∈ closedBall (universalCoverComplexValue x) (2 * r) ×ˢ closedBall 0 2, (sec p).1.1 = zv p.1 (un p.2)
  Γ : ℕ
  S : Fin Γ → Ser m (Fin n)
  e : ℕ
  S_eq : ∀ γ v, MvPolynomial.eval₂ ιc v (S γ).D = 2 ^ e * (Δ.M * MvPolynomial.aeval (un v) Δ.De) ^ Δ.c ∧
    ∀ p j, MvPolynomial.eval₂ ιc v ((S γ).f p j) = 2 ^ (e * (j + 1)) * MvPolynomial.aeval (un v) (Δ.f p j)
  y : Fin Γ → ℂ
  y_eq : ∀ γ, ‖y γ‖ < 1 ∧ 1 < (S γ).R ∧ cv (S γ).Ψ (S γ).M (y γ) = universalCoverComplexValue x ∧ ∀ y' ∈ ball 0 (S γ).R,
    (cv (S γ).Ψ (S γ).M y' = 0 → y' = 0) ∧ ∀ i, r < ‖cv (S γ).Ψ (S γ).M y' - P i‖
  t : Fin Γ → Fin n → ℤ
  t_eq : ∀ γ, ∀ᶠ p in 𝓝 (y γ, v₀), ∀ a, (S γ).G a p = (Δ.Y (sec (cv (S γ).Ψ (S γ).M p.1, p.2)) *ᵥ fun b => (t γ b : ℂ)) a
  span : Submodule.span ℤ (Set.range t) = ⊤
  β : Fin Γ → ℕ
  ll : Fin Γ → ℕ
  L : Fin Γ → ℕ
  β_ne : ∀ γ, β γ ≠ 0
  bd : ∀ γ B κ y v i, ‖y‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(S γ).pt B κ (β γ) (ll γ) (L γ) y v (.inr (.inr i))‖ ≤ 1

structure Frm {N b η : ℕ} (Λ : Δ.Short N b η) where
  b₀ : Λ.G → (Λ.G × Λ.G) × Λ.G × Λ.G
  val : MvPolynomial (Λ.G × Λ.G) ℤ → Λ.G → UniversalCover₂ Δ.x → ℂ
  val_eq : ∀ P g y, val P g y = MvPolynomial.aeval (fun j => Λ.h j.1 (j.2 * g) y) P
  frame : LinearIndependent ℂ fun α g => val (.X (b₀ α).1 * .X (b₀ α).2) g (MumfordTateTateForms.AE.o Δ.x)
  t : MvPolynomial (Λ.G × Λ.G) ℤ → (Fin n → ZMod N) → ℕ → MvPolynomial (Fin m) ℤ
  t_deg : ∀ P a r, (t P a r).totalDegree ≤ (r + 1) * (Δ.c * Δ.De.totalDegree + Δ.s₀.totalDegree) + b * P.totalDegree
  t_eq : ∀ P a y, Near Δ.s₀ y → At (((Δ.M : MvPolynomial (Fin m) ℤ) * Δ.De) ^ Δ.c) (t P a) y
    (∑ g ∈ Λ.fin.elems with g.1.1 *ᵥ (fun i => (Δ.lab y i : ZMod N)) = a, val P g y)

abbrev Le (n J : ℕ) := Option (Fin n) × Fin J
abbrev Co (J : ℕ) := Fin 4 × Fin J
abbrev Va (m B Γ : ℕ) := Fin m ⊕ Fin (B + 2) ⊕ Fin Γ × Aux m B
def Pm (σ : Type) [Fintype σ] (q w ν : ℕ) := {e : σ × Fin w → Fin (ν + 1) // ∑ x, q ^ (x.2 : ℕ) * e x ≤ ν}
instance (σ : Type) [Fintype σ] (q w ν : ℕ) : Fintype (Pm σ q w ν) := by unfold Pm; infer_instance
instance (σ : Type) [Fintype σ] (q w ν : ℕ) : Nonempty (Pm σ q w ν) := ⟨⟨0, by simp⟩⟩
def pr4 (X : ℕ) : Finset Nat.Primes := ((Finset.Icc X (2 * X)).filter (· % 4 = 1)).subtype Nat.Prime
def side (Q κ b c r : ℕ) : ℕ := Q ^ (κ ^ c * (b * κ ^ c + 1 - r))

structure Cx (A : Arith) (T : Δ.Tower l) (x : UniversalCover₂ Δ.x) extends Geo x where
  prime : l.Prime
  pos : 0 < k
  wit : T.Wit
  b : Base
  F : Fld
  g : ModuleSystemFoundation A b F
  gi : ∀ j, ℤi ≃+* 𝓞 (F.L j)
  σ : ∀ j, F.L j →+* ℂ
  σ_eq : ∀ j z, σ j (gi j z) = ιc z
  𝒮 : U.PrimeJetSystems A (2 * k)
  𝒮₁ : U.PrimeJetSystems A 1
  C : ℕ
  E : ℕ
  B : ℕ
  CE : 3 ^ (2 * k + 5) * C ≤ E ∧ 8 * E ≤ B
  Cr : ℕ
  crys : ∀ p, Cr < p → p.Prime → Δ.Phi p Cr
  Q : ℕ → ℕ
  Q_top : Tendsto Q b.U atTop
  τ : ℕ → ℕ
  κ : ℕ → ℕ
  ν : ℕ → ℕ
  μ : Fin 4 → ℕ → ℕ
  J : ℕ → ℕ
  [neN : ∀ j, NeZero (l ^ ν j)]
  [nJ : ∀ j, NeZero (J j)]
  J_top : Tendsto J b.U atTop
  μ_dvd : ∀ s j, μ s j ∣ l ^ ν j ∧ μ 3 j = l ^ ν j
  num : ∀ᶠ j in (b.U : Filter ℕ), τ j = ⌊Real.log (Q j)⌋₊ ∧ b.H₀ j = τ j ^ 2 ∧ κ j ^ B ≤ Q j ∧ Q j < (κ j + 1) ^ B ∧ 2 ^ 2 ^ J j ≤ τ j ∧
    (∀ s : Fin 4, Q j ^ (8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s) ≤ μ s j ∧ μ s j < l * Q j ^ (8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s)) ∧
    ∀ X ∈ ({Q j, Q j ^ (4 * k + 2)} : Set ℕ), X ≤ C * Real.log X * (pr4 X).card ∧ Real.log X * (pr4 X).card ≤ 4 * X
  top : MonomialBoxLevel b (Va m B Γ)
  top_eq : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, top.s j v = Q j ^ (4 * k + 4)
  fr : ∀ j, Frm (T.Λ (ν j))
  Gs : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (@card _ (T.Λ (ν j)).fin) ≤ C * b.H₀ j
  Fs : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (card (Aff (Le n (J j)) (Co (J j)) (ZMod (l ^ ν j)))ˣ) ≤ C * b.H₀ j
  Ps : ∀ q : ℕ → ℕ, ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ),
    Real.log (card (Pm (Le n (J j) × Co (J j)) (q j) (2 * k) (min (q j) (2 * Q j) ^ (2 * k - 1) * (Q j / κ j ^ (2 * E))))) ≤ C * b.H₀ j
  nl : ∀ j, Le n (J j) ⊕ Co (J j) ⊕ Fin n × (Option (Va m B Γ) → Fin (κ j ^ C + 1)) ↪ ℕ
  π : ∀ j, (Aff (Le n (J j)) (Co (J j)) (ZMod (l ^ ν j)))ˣ →* Ren
  π_eq : ∀ j h ω, (fun e => coord (l ^ ν j) (nl j (.inl e)) ((π j h).1 ω)) = h.1.app (fun e => coord (l ^ ν j) (nl j (.inl e)) ω)
      (fun s => iv (coord (μ s.1 j) (nl j (.inr (.inl s)))) ω) ∧ ∀ a, (∀ e, a ≠ nm (l ^ ν j) (nl j (.inl e))) → (π j h).1 ω a = ω a
  fh : ℕ → Fin Γ → Fin n → MvPolynomial (CentreVariables m B) ℤ
  fh_eq : ∃ c > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ γ p, MumfordTateTateForms.AS.HasSmallDegreeAndCoefficients (κ j ^ 3) (fh j γ p) ∧ (S γ).Alg (2 * k) B (κ j) (β γ) (ll γ) (L γ) p (fh j γ p) ∧
    ∀ y v I (α : CentreVariables m B →₀ ℕ), ‖y‖ ≤ 1 → ‖v‖ ≤ 1 → (S γ).Jet (2 * k) p y v I → α.degree < 2 * k →
      ‖MvPolynomial.aeval ((S γ).pt B (κ j) (β γ) (ll γ) (L γ) y v) (hd α (fh j γ p)) - (MvPolynomial.rename Sum.inl I).coeff α‖ ≤ Real.exp (-c * κ j ^ (B + 2))
attribute [instance] Cx.neN Cx.nJ

end JetModuleSystems.S
