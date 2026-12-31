import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Defs

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

section
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
def Fixed (C : Set H) (x : V) : Prop := ∀ g ∈ C, ρ g x = x
def orbitMean (C : Set H) (x : V) : V := (((ρ · x) '' C).ncard : ℂ)⁻¹ • ∑ᶠ y ∈ (ρ · x) '' C, y
def comb (ν : H →₀ ℂ) : Module.End ℂ V := ν.sum fun g c => c • ρ g
end
def St_means : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (C : Subgroup H) (U : OpenSubgroup H), IsCompact (C : Set H) →
  ∃ ν : H →₀ ℂ, ↑ν.support ⊆ (C : Set H) ∧ (ν.sum fun _ c => c) = 1 ∧ (ν.sum fun _ c => ‖c‖) = 1 ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) x,
    Fixed ρ U x → orbitMean ρ C x = comb ρ ν x ∧ Fixed ρ C (comb ρ ν x)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ}
variable (v) in
abbrev Level : Type := {e : kv v // e ≠ 0 ∧ ‖e‖ < 1}
def Level.grp (e : Level v) (n : ℕ) : Set (GLv v n) := PrincipalCongruenceSubgroup₉ v n e.1
def upper (k : ℕ) : Set (GLv v n) := Set.range fun z : Blk n k → kv v => uni z
def lower (k : ℕ) : Set (GLv v n) := RankinSelbergDefinitions.transposeInverse₃ '' upper k
def diagBlocks (k : ℕ) : Set (GLv v n) := {g | ∀ a b : Fin n, a.val < k → k ≤ b.val → g.val a b = 0 ∧ g.val b a = 0}
variable (v) in
def order (c : ℂ) : ℝ := -Real.logb (q v) ‖c‖
variable (v n) in
def half (k : ℕ) : ℂ := (√(q v) : ℝ) ^ (k * (n - k))
def shuffle (m i j : ℕ) : Matrix (Fin n) (Fin n) (kv v) := of fun r c =>
  if c.val = (if r.val < i ∨ m + j ≤ r.val then r.val else if r.val < m then r.val + j else r.val - m + i) then 1 else 0
def cornerRank (m k : ℕ) (g : GLv v n) : ℕ := (of fun a b : Fin n => if m ≤ a.val ∧ b.val < k then g.val a b else 0).rank

namespace Adm
variable (π : Adm v n) (L : Place v) (k : ℕ) (c : ℂ)
def coef (Λ : Module.Dual ℂ π.V) (x : π.V) (g : GLv v n) : ℂ := Λ (π.ρ g x)
def T (e : Level v) (x : π.V) : π.V := half v n k • orbitMean π.ρ (e.grp n) (π.ρ (blockScalarDiagonal k L.ϖ) x)
def Eigenvector (e : Level v) (x : π.V) : Prop := c ≠ 0 ∧ x ≠ 0 ∧ π.T L k e x = c • x
def Exponent : Prop := k ≤ n ∧ ∃ e x, π.Eigenvector L k c e x
def Eigenmap {J : Type} [AddCommGroup J] [Module ℂ J] (ℓ : π.V →ₗ[ℂ] J) : Prop :=
  c ≠ 0 ∧ ∀ x, (∀ u ∈ upper k, ℓ (π.ρ u x) = ℓ x) ∧ half v n k • ℓ (π.ρ (blockScalarDiagonal k L.ϖ) x) = c • ℓ x
def Subquotient (σ : Adm v n) : Prop := ∃ (S : Subrepresentation π.ρ) (f : S.toRepresentation.IntertwiningMap σ.ρ), Function.Surjective f
def Whittaker (Λ : Module.Dual ℂ π.V) : Prop := ∀ u x, Uni u → Λ (π.ρ u x) = L.ψ (sup 0 u) * Λ x
def OneWhittaker (Λ : Module.Dual ℂ π.V) : Prop := ∀ Λ', π.Whittaker L Λ' ↔ ∃ a : ℂ, Λ' = a • Λ
def Pure (x : ℝ) : Prop := ∀ k c, π.Exponent L k c → k * x ≤ order v c ∧ (k = n → order v c = n * x)
def Above (x : ℝ) : Prop := ∀ k c, 0 < k → π.Exponent L k c → k * x < order v c
def IsInduced (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m') (ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) : Prop := Set.BijOn (fun x g => ℓ (π.ρ g x)) Set.univ
  {f | (∀ y a b g, Blocks h y a b → f (y * g) = levi τ τ' a b (f g)) ∧ ∃ e : Level v, ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g}
end Adm
def Irr.HasDatum (π : Irr v n) (L : Place v) (h : m + m' = n) (x : ℝ) (τ : Irr v m) (τ' : Irr v m') : Prop := τ.Pure L x ∧ τ'.Above L x ∧ π.Embeds h τ τ'

variable (L : Place v)
structure St_operators : Prop where
  split n k (e : Level v) : ∀ g ∈ e.grp n, ∃ u ∈ e.grp n ∩ upper k, ∃ y ∈ e.grp n ∩ diagBlocks k, ∃ u' ∈ e.grp n ∩ lower k, g = u * y * u'
  one n (π : Adm v n) k e x : Fixed π.ρ (e.grp n) x → π.T L k e x = half v n k • orbitMean π.ρ (e.grp n ∩ upper k) (π.ρ (blockScalarDiagonal k L.ϖ) x)
  any n (π : Adm v n) (e : Level v) x l l' : Fixed π.ρ (e.grp n) x → Antitone l → Antitone l' → letI A l y := orbitMean π.ρ (e.grp n) (π.ρ (diagPow L.ϖ l) y)
    A l x = orbitMean π.ρ (e.grp n ∩ {u | Uni u}) (π.ρ (diagPow L.ϖ l) x) ∧ A (l + l') x = A l (A l' x)
  cosets n (e : Level v) (l : Fin n → ℤ) : Antitone l → ∃ S : Finset (GLv v n), (S.card : ℝ) ≤ q v ^ twoRhoPairing l ∧ ∀ κ ∈ e.grp n, ∃ y ∈ S, y⁻¹ * κ * diagPow L.ϖ l ∈ e.grp n
variable (v) in
structure St_simple : Prop where
  schur n (π : Irr v n) (f : π.ρ.IntertwiningMap π.ρ) : ∃ c : ℂ, ∀ x, f x = c • x
  density n (π : Irr v n) (f : Module.End ℂ π.V) (S : Finset π.V) : ∃ ν, ∀ x ∈ S, comb π.ρ ν x = f x
  quotient n (π : Adm v n) (x : π.V) : 0 < n → x ≠ 0 → ∃ (σ : Irr v n) (S : Subrepresentation π.ρ) (hx : x ∈ S.toSubmodule) (f : S.toRepresentation.IntertwiningMap σ.ρ), f ⟨x, hx⟩ ≠ 0
  sub n (π : Adm v n) (e : Level v) : 0 < n → Nontrivial π.V → (∀ S : Subrepresentation π.ρ, S ≠ ⊥ → ∃ x ∈ S.toSubmodule, x ≠ 0 ∧ Fixed π.ρ (e.grp n) x) →
    ∃ (σ : Irr v n) (f : σ.ρ.IntertwiningMap π.ρ), Function.Injective f
  onto n m m' (h : m + m' = n) (π : Adm v n) τ τ' ℓ : π.IsJacquet h τ τ' ℓ → ℓ ≠ 0 → Function.Surjective ℓ
  factors m m' (τ σ : Irr v m) (τ' σ' : Irr v m') (f : τ.V ⊗[ℂ] τ'.V →ₗ[ℂ] σ.V ⊗[ℂ] σ'.V) : f ≠ 0 → (∀ a b, f ∘ₗ levi τ τ' a b = levi σ σ' a b ∘ₗ f) → τ.Iso σ ∧ τ'.Iso σ'
structure St_exponents : Prop where
  vector n (π : Adm v n) k c (ℓ : Module.Dual ℂ π.V) e (E : Submodule ℂ π.V) : π.Eigenmap L k c ℓ → (∀ x ∈ E, Fixed π.ρ (e.grp n) x ∧ π.T L k e x ∈ E) → (∃ x ∈ E, ℓ x ≠ 0) →
    ∃ x ∈ E, π.Eigenvector L k c e x
  functional n (π : Adm v n) k c : k ≤ n → (π.Exponent L k c ↔ ∃ ℓ : Module.Dual ℂ π.V, ℓ ≠ 0 ∧ π.Eigenmap L k c ℓ)
  subquotient n (π σ : Adm v n) k c : π.Subquotient σ → σ.Exponent L k c → π.Exponent L k c
  finite n (π : Irr v n) k : {c | π.Exponent L k c}.Finite ∧ (∀ c, π.Exponent L 0 c ↔ c = 1) ∧ ∃ c : ℂ, π.ρ (blockScalarDiagonal n L.ϖ) = c • 1 ∧ ∀ c', π.Exponent L n c' ↔ c' = c
  twist n (π : Irr v n) s : (∃ π', π.Twist π' (absPow s)) ∧ ∀ π' k c, π.Twist π' (absPow s) → (π.Exponent L k c ↔ π'.Exponent L k (absPow s L.ϖ ^ k * c))
  jacquet n (π : Adm v n) k c (J : Type) [AddCommGroup J] [Module ℂ J] (ℓ : π.V →ₗ[ℂ] J) (e : Level v) x : π.Eigenmap L k c ℓ →
    (∀ g ∈ e.grp n ∩ diagBlocks k, ℓ (π.ρ g x) = ℓ x) → ∃ y, Fixed π.ρ (e.grp n) y ∧ ℓ y = ℓ x
structure St_decay : Prop where
  bound n (π : Irr v (n + 1)) (r : ℝ) (Λ : Module.Dual ℂ π.V) (e : Level v) x : π.Pure L 0 → (∀ k c, 0 < k → k ≤ n → π.Exponent L k c → r < order v c) →
    Fixed π.ρ.dual (e.grp _ ∩ {u | Uni u}) Λ → ∃ C, ∀ l, Antitone l → ‖Λ (π.ρ (diagPow L.ϖ l) x)‖ ≤ C * q v ^ (-r * (l 0 - l (Fin.last n)) - twoRhoPairing l / 2)
  tempered n (π : Irr v n) : π.Tempered ↔ π.Pure L 0
  discrete n (π : Irr v n) : π.Discrete ↔ π.Pure L 0 ∧ ∀ k c, 0 < k → k < n → π.Exponent L k c → 0 < order v c
  supercuspidal n (π : Irr v n) : π.Supercuspidal ↔ ∀ k c, 0 < k → k < n → ¬ π.Exponent L k c
def St_jacquet : Prop := ∀ n m m' (h : m + m' = n) (π : Irr v n) c, 0 < m → 0 < m' → π.Exponent L m c → ∃ τ τ', π.Embeds h τ τ' ∧ τ.Exponent L m c
def St_stages : Prop := ∀ n m m' (h : m + m' = n) (π : Irr v n) τ τ', π.Embeds h τ τ' → (∀ i c, τ.Exponent L i c → π.Exponent L i c) ∧
  ∀ j c c', τ.Exponent L m c → τ'.Exponent L j c' → π.Exponent L (m + j) (c * c')
def IsSection (I : Adm v n) (h : m + m' = n) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ℓ : I.V →ₗ[ℂ] Y) (φ : (Blk n m' → kv v) → ℂ) (y : Y) (x : I.V) : Prop :=
  (∀ g, cornerRank m m' g < m' → ℓ (I.ρ g x) = 0) ∧ ∀ (w : GLv v n) z, w.val = shuffle m 0 m' → ℓ (I.ρ (w * uni z) x) = φ z • y
variable (v) in
def St_bruhat : Prop := ∀ n m m' (h : m + m' = n) k (g : GLv v n), k ≤ n → ∃ i ≤ m, cornerRank m k g ≤ m' ∧ i + cornerRank m k g = k ∧
  ∃ y a b, ∃ w : GLv v n, Blocks h y a b ∧ w.val = shuffle m i (cornerRank m k g) ∧ ∃ u ∈ upper k, ∃ κ ∈ KO v n, κ ∈ diagBlocks k ∧ g = y * w * u * κ
structure ParabolicInductionRules (I : Adm v n) (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m') (ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) : Prop where
  value : I.IsJacquet h τ τ' ℓ ∧ Function.Surjective ℓ
  frobenius (π : Adm v n) ℓ' : π.IsJacquet h τ τ' ℓ' → ∃ f : π.ρ.IntertwiningMap I.ρ, ∀ x, ℓ (f x) = ℓ' x
  sections φ y : IsLocallyConstant φ → HasCompactSupport φ → ∃! x, IsSection I h ℓ φ y x
  generate (S : Subrepresentation I.ρ) : (∀ (e : Level v) y x c, IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x → I.Eigenvector L m' c e x → x ∈ S.toSubmodule) → S = ⊤
  eigen (e : Level v) y x c : IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x → y ≠ 0 → (∀ a ∈ e.grp m, ∀ b ∈ e.grp m', levi τ τ' a b y = y) → τ'.Exponent L m' c → I.Eigenvector L m' c e x
def St_induced : Prop := ∀ n m m' (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m'), (∃ (I : Adm v n) (ℓ : _), I.IsInduced h τ τ' ℓ) ∧ ∀ (I : Adm v n) ℓ, I.IsInduced h τ τ' ℓ → ParabolicInductionRules L I h τ τ' ℓ
def St_geometric : Prop := ∀ n m m' (h : m + m' = n) (I : Adm v n) τ τ' ℓ k c e x, I.IsInduced h τ τ' ℓ → k ≤ n → I.Eigenvector L k c e x →
  ∃ i j c₁ c₂, i + j = k ∧ c = c₁ * c₂ ∧ τ.Exponent L i c₁ ∧ τ'.Exponent L j c₂ ∧ (k = m → ℓ x = 0 → 0 < j)
structure St_langlands : Prop where
  datum n (π : Irr v n) : ∃ x, π.Pure L x ∨ ∃ (m m' : ℕ) (h : m + m' = n) (τ : _) (τ' : _), π.HasDatum L h x τ τ'
  slope n m m' (h : m + m' = n) (π : Irr v n) x τ τ' k c : π.HasDatum L h x τ τ' → π.Exponent L k c → k * x ≤ order v c ∧ (m < k → k * x < order v c)
  top n m m' (h : m + m' = n) (π : Irr v n) x τ τ' ℓ c (l : Module.Dual ℂ π.V) : π.HasDatum L h x τ τ' → π.IsJacquet h τ τ' ℓ → ℓ ≠ 0 → π.Eigenmap L m c l → order v c = m * x → ∀ y, ℓ y = 0 → l y = 0
  ex n m m' (h : m + m' = n) x (τ : Irr v m) (τ' : Irr v m') : τ.Pure L x → τ'.Above L x → ∃ π : Irr v n, π.Embeds h τ τ'
  unique n m m' (h : m + m' = n) (π π' : Irr v n) x τ τ' σ σ' : π.HasDatum L h x τ τ' → π'.HasDatum L h x σ σ' → (π.Iso π' ↔ τ.Iso σ ∧ τ'.Iso σ')
def St_cell : Prop := ∀ n k (c e : (kv v)ˣ) (h : GLv v n), L.Scale c e → (∃ u ∈ lower k, h * u * h⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n e.val ∧ L.ψ (c * sup 0 (h * u * h⁻¹)) ≠ 1) ∨
  ∃ Ω : Set (GLv v n), Ω ⊆ lower k ∧ IsCompact Ω ∧ ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n e.val, ∃ u ∈ upper k, ∃ y ∈ diagBlocks k, ∃ u' ∈ Ω, κ * h = u * y * u'
def St_seen : Prop := ∀ n (π : Adm v n) Λ k c e x g, π.Whittaker L Λ → π.Eigenvector L k c e x → Λ (π.ρ g x) ≠ 0 →
  ∃ y ∈ diagBlocks k, Λ (π.ρ y x) ≠ 0 ∧ ∀ j : ℕ, Λ (π.ρ (blockScalarDiagonal k L.ϖ ^ j * y) x) = (c / half v n k) ^ j * Λ (π.ρ y x)
def Restricts (h : m + m' = n) (W : GLv v n → ℂ) (W₁ : GLv v m → ℂ) (W₂ : GLv v m' → ℂ) (r : ℝ) : Prop := ∀ g ∈ diagBlocks m', ∀ (a' : GLv v m') (a : GLv v m), Blocks ((add_comm m' m).trans h) g a' a →
  W g = if ∀ i i₀ : Fin m, i₀.val = 0 → ‖lastRow₄ a'‖ * ‖a⁻¹.val i i₀‖ ≤ r then ((√(‖a'.val.det‖ ^ m / ‖a.val.det‖ ^ m') : ℝ) : ℂ) * W₂ a' * W₁ a else 0
def RodierJacquetPiatetskiShapiroShalika : Prop := ∀ n m m' (h : m + m' = n) (I : Adm v n) (τ : Irr v m) (τ' : Irr v m') (ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) (Λ₁ : Module.Dual ℂ τ.V) (Λ₂ : Module.Dual ℂ τ'.V) (Λ : Module.Dual ℂ I.V), I.IsInduced h τ τ' ℓ → τ.OneWhittaker L Λ₁ → τ'.OneWhittaker L Λ₂ → I.Whittaker L Λ → Λ ≠ 0 →
  I.OneWhittaker L Λ ∧ ∀ (y : τ.V) (y' : τ'.V), ∃ x : I.V, ∃ r ≥ (1 : ℝ), Restricts h (I.coef Λ x) (τ.coef Λ₁ y) (τ'.coef Λ₂ y') r
def St_irreducible : Prop := ∀ n (I : Adm v n), 0 < n → Nontrivial I.V → (∀ Λ, I.Whittaker L Λ → Λ ≠ 0 → I.OneWhittaker L Λ) →
  (∀ σ : Irr v n, I.Subquotient σ.toAdm → ∃ Λ ≠ 0, σ.Whittaker L Λ) → I.ρ.IsIrreducible

end GeneralLinearForms.LocalBijection
