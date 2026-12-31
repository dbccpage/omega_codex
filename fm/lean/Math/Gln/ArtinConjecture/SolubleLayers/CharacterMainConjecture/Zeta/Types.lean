import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped

noncomputable section
namespace ArtinSoluble.C
open Z Filter
variable {p : ℕ} [Fact p.Prime]

def IsAlg (B : Base p) (G : Subgroup GQ) (χ : GQ → ℂ_[p]) (k : GQ → ℤ) : Prop :=
  ∃ π : Form, π.G = G ∧ π.IsPadicAvatar B.ι χ ∧ ∀ g, π.wt g = {k g}

structure IsLev (p : ℕ) (G : Subgroup GQ) (S : Set QPlace) : Prop extends IsFinitePlaceSet G S where
  above : ∀ v : QPlace, v.char = p → v ∈ S

structure Typ (B : Base p) where
  k : OpenSubgroup GQ
  Φ : Set GQ
  Ω : GQ → ℂ_[p]

namespace Typ
def katz (B : Base p) (star : Bool) : Typ B := ⟨B.E, B.type star, fun _ => B.Ω⟩

variable {B : Base p}

def flip (F : Flip B) (τ : GQ) : Typ B := ⟨F.k, F.type τ, fun σ => F.Ω τ σ⟩

variable (t : Typ B)

def bar : Typ B := ⟨t.k, t.Φᶜ, fun g => t.Ω (Qb.conj * g)⟩

def conn : Set QPlace := placesOf B.ι t.Φ

def mixed : Set QPlace := t.conn ∩ placesOf B.ι t.Φᶜ

structure Good : Prop where
  le_E : t.k ≤ B.E
  cm : ∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ t.k
  unr : ∀ v : QPlace, v.char = p → v.I ≤ t.k.toSubgroup
  mul_mem : ∀ g, ∀ h ∈ t.k, g * h ∈ t.Φ ↔ g ∈ t.Φ
  conj_mem : ∀ g, Qb.conj * g ∈ t.Φ ↔ g ∉ t.Φ
  Ω_mul : ∀ g, ∀ h ∈ t.k, t.Ω (g * h) = t.Ω g
  Ω_ne : ∀ g, t.Ω g ≠ 0

structure IsEnum (G : Subgroup GQ) {d : ℕ} (σ : Fin d → GQ) : Prop where
  mem : ∀ i, σ i ∈ t.Φ
  bij : ∀ g ∈ t.Φ, ∃! i, (σ i)⁻¹ * g ∈ G

def Crit (k : GQ → ℤ) : Prop := ∀ g, 1 ≤ k g ↔ g ∈ t.Φ

def val (G : Subgroup GQ) (S I : Set QPlace) (χ : GQ → ℂ_[p]) : ℂ_[p] :=
  Classical.epsilon fun z => ∃ π : Form, π.G = G ∧ π.IsPadicAvatar B.ι χ ∧ z = π.Val B.ι t.Φ t.Ω S I

structure IsEta (η : GQ → ℂ_[p]) : Prop where
  alg : IsAlg B t.k η (t.Φ.indicator 1)
  char : Z.IsChar t.k {v | v.char = p} η
  pro : ∀ g ∈ t.k, ‖η g - 1‖ < 1

def eta : GQ → ℂ_[p] := Classical.epsilon t.IsEta

def valSeq (G : Subgroup GQ) (S : Set QPlace) (χ : GQ → ℂ_[p]) (j : ℕ) : ℂ_[p] :=
  t.val G S t.conn (χ * t.eta ^ j.factorial)

def val₀ (G : Subgroup GQ) (S : Set QPlace) (χ : GQ → ℂ_[p]) : ℂ_[p] := limUnder atTop (t.valSeq G S χ)

end Typ
end ArtinSoluble.C
