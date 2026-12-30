import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Statement
namespace ArtinSoluble.R
open Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (Y : Family D)

structure Hecke : Prop where
  H_smul : ∀ w ∉ D.pR, ∀ γ ∈ D.kF, Y.H (γ • w) = Y.H w
  central_cont : IsCont Y.𝕋 fun g => (Y.central g : Y.𝕋)
  central_c : ∀ g, Y.central (D.cK g) = (Y.central g)⁻¹
  central_frob : ∀ w ∉ D.pR, ∀ φ : D.GK, w.IsFrob D.K φ → (Y.central φ : Y.𝕋) = (-1) ^ p * (Y.H w).coeff p
  axis_local : IsLocalHom Y.axis
  H_axis : ∀ w ∉ D.pR, ∀ φ : D.GK, w.IsFrob D.K φ → (Y.H w).map Y.axis = (Y.ind φ).charpolyRev
  ψ_cont : ∀ j, IsCont Y.O fun g : D.GK => (Y.ψ j g : Y.O)
  ψ_c : ∀ j, ∀ g ∈ D.kF, D.act g j = j → Y.ψ (-j) (D.c * g * D.c⁻¹) = (Y.ψ j g)⁻¹
  ψ_distinct : ∀ i j, i ≠ j → ∃ g ∈ D.K1, Y.ψ i g ≠ Y.ψ j g

structure HasRho : Prop where
  existsUnique : ∃! ρ, IsRho Y ρ
  a : ∀ ρ, IsRho Y ρ → FamilyAxisAndDeterminant Y ρ
  b : ∀ ρ, IsRho Y ρ → PolynomialAtMarkedPlaces Y ρ
  d : ∀ ρ, IsRho Y ρ → ArtinianLocalPointsProperty Y ρ
  e : ∀ ρ, IsRho Y ρ → IrreducibleAndUniqueUpToConjugacy Y ρ

variable {Y} in
theorem Statement.hasRho (h : Statement Y) : HasRho Y := ⟨h.1, h.a, h.b, h.d, h.e⟩

structure RepAt where
  A : Type
  [commRing : CommRing A]
  [isDomain : IsDomain A]
  [charZero : CharZero A]
  [isLocalRing : IsLocalRing A]
  [isNoetherianRing : IsNoetherianRing A]
  φ : Y.𝕋 →+* A
  [isLocalHom : IsLocalHom φ]
  ρ : MatRep D.GK (ZMod p) A
  isRep : ρ.IsRep A D.pR
  ρ_N : ∀ g : D.GK, (g : 𝔾 p) ∈ D.N → ρ g = 1
  trace_conjugate_eq_trace_inv : ∀ g, (ρ (D.cK g)).trace = (ρ g⁻¹).trace
  frob : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ f : D.GK, w.IsFrob D.K f → (ρ f).charpolyRev = (Y.H w).map φ
  patching : ∀ w ∈ D.R, ∀ τ f : D.GK, Marked.IsOver ⟨w, τ, f⟩ D.K →
    (ρ f).charpolyRev = (Y.Hplus ⟨w, τ, f⟩ * Y.Hminus ⟨w, τ, f⟩).map φ ∧
    ∀ e : Y.𝕋[X], (Y.Hplus ⟨w, τ, f⟩).reverse ∣ e → (Y.Hminus ⟨w, τ, f⟩).reverse ∣ 1 - e →
      ρ τ = 1 + (φ (Y.δ ⟨w, τ, f⟩) - 1) • aeval (ρ f) (e.map φ)

attribute [instance] RepAt.commRing RepAt.isDomain RepAt.charZero RepAt.isLocalRing RepAt.isNoetherianRing RepAt.isLocalHom

end ArtinSoluble.R
