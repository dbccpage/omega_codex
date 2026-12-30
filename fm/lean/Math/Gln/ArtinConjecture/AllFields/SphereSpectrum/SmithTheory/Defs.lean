import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch Finset
variable (p : ℕ) {R M M₀ N N₀ Y : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M₀] [Module R M₀] [AddCommGroup Y] [Module R Y]
  (σ : Module.End R M) (r : M →ₗ[R] M₀)

def nm : Module.End R M := ∑ i ∈ range p, σ ^ i

def per (i : ℕ) : Module.End R M := if Even i then σ - 1 else nm p σ

structure IsBrauerQuotient₃ : Prop where
  char : (p : R) = 0
  pow : σ ^ p = 1
  inv : ∀ x, r (σ x) = r x
  surj : ∀ y, ∃ x, σ x = x ∧ r x = y
  exact : ∀ i x, per p σ i x = 0 → r x = 0 → ∃ y, per p σ (i + 1) y = x

structure IsSplit : Prop where
  char : (p : R) = 0
  pow : σ ^ p = 1
  inv : r ∘ₗ σ = r
  split : ∃ (j : M₀ →ₗ[R] M) (u : Module.End R M), σ ∘ₗ j = j ∧ r ∘ₗ j = .id ∧ j ∘ₗ r + ∑ i ∈ range p, σ ^ i * u * σ ^ (p - i) = 1

def Induces (r' : N → N₀) (f : M → N) (f₀ : M₀ → N₀) : Prop := ∀ x, σ x = x → r' (f x) = f₀ (r x)

variable [DifferentialGrading M] [DifferentialGrading M₀] [DifferentialGrading Y]

def Bdd (b : ℕ) : Prop := ∃ h : Module.End R M, Deg 1 h ∧ Commute σ h ∧ ∀ n > (b : ℤ), ∀ x ∈ DifferentialGrading.X n, d (h x) + h (d x) = x

structure IsPerm : Prop extends IsSplit p σ r where
  isDifferentialGraded₅ : IsDifferentialGraded R M
  isDifferentialGraded0 : IsDifferentialGraded R M₀
  hom : IsHom 0 σ
  deg : Deg 0 r
  comm : Induces σ r r d d

open scoped Classical in
def br {Γ Γ₀ I I₀ : Type} (Φ : Sys R Γ I M) (Φ₀ : Sys R Γ₀ I₀ M₀) (j : I₀ → I) (r : M → M₀) : Φ.Ch →ₗ[R] Φ₀.Ch := Φ.desc fun s a =>
  if h : ∃ x : Γ × List I₀, s.map (Φ.act x.1) = x.2.map j then Φ₀.of h.choose.2 (r (Φ.ρ h.choose.1 a)) else 0

end ArtinAllFields.SphereSpectrum.SmithTheory
