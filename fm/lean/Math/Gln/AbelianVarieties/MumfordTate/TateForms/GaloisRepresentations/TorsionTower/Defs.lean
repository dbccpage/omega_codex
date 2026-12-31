import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG

abbrev Fn (n : ℕ) := (Fin n → ℂ) → ℂ
abbrev Mx (g : ℕ) (S : Type) := Matrix (Fin (g + g)) (Fin (g + g)) S
abbrev TensorCoordinates₂ (g k : ℕ) (S : Type) := (Fin (2 * k) → Fin (g + g)) → S
def IntegersAwayFrom₂ (K : IntermediateField ℚ ℂ) (b : ℕ) : Subring ℂ := Subring.closure (insert (b : ℂ)⁻¹ {x | x ∈ K ∧ IsIntegral ℤ x})

structure Raw (K : IntermediateField ℚ ℂ) (n g : ℕ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  o : ι
  E : Mx g ℤ
  b : ℕ
  d : MvPolynomial (Fin n) (IntegersAwayFrom₂ K b)
  T : Set (Fin n → ℂ)
  y : (Fin n → ℂ) → Fin n → ℂ
  sec : (Fin n → ℂ) → (Fin n → ℂ) → Fin n → ℂ
  a : Fn n
  θ : ι → (Fin n → ℂ) → (Fin g → ℂ) → ℂ
  P : (Fin n → ℂ) → Matrix (Fin g) (Fin (g + g)) ℂ
  η : (Fin n → ℂ) → Matrix (Fin g) (Fin (g + g)) ℂ
attribute [instance] Raw.fin

namespace Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g)
def Reg : Subalgebra (IntegersAwayFrom₂ K₀ Φ.b) (Fn n) :=
  Algebra.adjoin _ (insert Φ.a (insert (fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹) (Set.range fun i τ => Φ.y τ i)))
def fld (y : Fin n → ℂ) : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ (insert (Φ.a y) (Set.range (Φ.y y)))
def per (y : Fin n → ℂ) : Mx g ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ • Matrix.of fun a => Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) (Φ.P y) (Φ.η y) a
def Ψ (i : Φ.ι) (x : Fin (g + g) → ℂ) (y : Fin n → ℂ) (z : Fin g → ℂ) : ℂ :=
  exp (-((Φ.η y *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ x + z))) * Φ.θ i y (Φ.P y *ᵥ x + z)
def Y (N : ℕ) (m : Fin (g + g) → ℤ) (i : Φ.ι) : Fn n := fun y => Φ.Ψ i (rq N (8 • m)) y 0
def ser (z : Fin n → ℂ) (F : Fn n) : MvPowerSeries (Fin n) ℂ := tc (F ∘ Φ.sec z)
def deRhamFormOfTensor {k : ℕ} (e : TensorCoordinates₂ g k ℤ) (s : Fin (2 * k) → Fin (g + g)) : Fn n := fun y =>
  (2 * Real.pi * I : ℂ) ^ k * slotwiseTensorAction (fun _ => Φ.per y) (fun t => (e t : ℂ)) s

structure ThetaFam (l : ℕ) : Prop where
  b_dvd : Odd l ∧ Φ.b ≠ 0 ∧ 2 * l ∣ Φ.b
  dom : IsOpen Φ.T ∧ IsConnected Φ.T ∧ ∀ y ∈ Φ.T, MvPolynomial.aeval (Φ.y y) Φ.d ≠ 0
  chart : AnalyticOnNhd ℂ Φ.y Φ.T ∧ ∀ z ∈ Φ.T, AnalyticAt ℂ (Φ.sec z) 0 ∧ Φ.sec z 0 = z ∧ ∀ᶠ ξ in nhds 0, Φ.y (Φ.sec z ξ) = Φ.y z + ξ
  an : AnalyticOnNhd ℂ Φ.a Φ.T ∧ (∀ i j, AnalyticOnNhd ℂ (fun y => Φ.per y i j) Φ.T) ∧
    ∀ i, AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.θ i w.1 w.2) (Φ.T ×ˢ Set.univ)
  etale : ∃ A u w : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)), A.Monic ∧ u * A + w * A.derivative = Polynomial.C Φ.d ∧
    ∀ y ∈ Φ.T, A.eval₂ (MvPolynomial.aeval (Φ.y y)).toRingHom (Φ.a y) = 0
  klein : ∀ y ∈ Φ.T, ∃ Θ : Klein (Φ.fld y) (g + g) g Φ.ι fun _ _ _ => True,
    Θ.o = Φ.o ∧ Θ.E = Φ.E ∧ Θ.P = Φ.P y ∧ Θ.η = Φ.η y ∧ Θ.θ = fun i => Φ.θ i y
  zero : ∃ c r : Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, (∀ i, Φ.θ i y 0 = (c i).1 y) ∧ ∑ i, (r i).1 y * (c i).1 y = 1
  null : ∀ i, ∃ c : Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z, Φ.θ i y z ^ 4 = ∑ p, (c p).1 y * Φ.θ p y (z + z)
  add : ∀ i j, ∃ c : Φ.ι × Φ.ι × Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z w, Φ.θ i y (z + w) * Φ.θ j y (z - w) =
    ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2.1 y z * (Φ.θ p.2.2.1 y w * Φ.θ p.2.2.2 y w))
  wr : ∀ k i j, ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z, pd k (Φ.θ i y) z * Φ.θ j y z - Φ.θ i y z * pd k (Φ.θ j y) z =
    ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z)
  hs : ∀ k k' i, ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z, Φ.θ i y z * pd k (pd k' (Φ.θ i y)) z -
    pd k (Φ.θ i y) z * pd k' (Φ.θ i y) z = ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z)
  conn : ∀ ν, ∃ c : Mx g Φ.Reg, ∀ y ∈ Φ.T, ∀ i j, partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (c i s).1 y * Φ.per y s j
  heat : ∀ ν i, ∃ (α : Fin g × Fin g → Φ.Reg) (c : Φ.Reg), ∀ y ∈ Φ.T, ∀ x, partialDerivAt ν (fun ξ => Φ.Ψ i x (Φ.sec y ξ) 0) 0 =
    c.1 y * Φ.Ψ i x y 0 + ∑ s, (α s).1 y * pd s.1 (pd s.2 (Φ.Ψ i x y)) 0
  apart : ∀ m, (¬∀ s, (l : ℤ) ∣ m s) → ∃ r : Φ.ι × Φ.ι → Fn n, (∀ s, r s ∈ Algebra.adjoin Φ.Reg {f | ∃ m i, f = Φ.Y l m i}) ∧
    ∀ y ∈ Φ.T, ∑ s, r s y * (Φ.Y l m s.1 y * Φ.θ s.2 y 0 - Φ.Y l m s.2 y * Φ.θ s.1 y 0) = 1

structure TorsionTowerDef1 (l : ℕ) : Prop where
  b_dvd : Odd l ∧ Φ.b ≠ 0 ∧ l ∣ Φ.b
  dom : IsOpen Φ.T ∧ IsConnected Φ.T ∧ ∀ y ∈ Φ.T, MvPolynomial.aeval (Φ.y y) Φ.d ≠ 0
  chart : AnalyticOnNhd ℂ Φ.y Φ.T ∧ ∀ z ∈ Φ.T, AnalyticAt ℂ (Φ.sec z) 0 ∧ Φ.sec z 0 = z ∧ ∀ᶠ ξ in nhds 0, Φ.y (Φ.sec z ξ) = Φ.y z + ξ
  an : AnalyticOnNhd ℂ Φ.a Φ.T ∧ (∀ i j, AnalyticOnNhd ℂ (fun y => Φ.per y i j) Φ.T) ∧
    ∀ i, AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.θ i w.1 w.2) (Φ.T ×ˢ Set.univ)
  etale : ∃ A u w : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)), A.Monic ∧ u * A + w * A.derivative = Polynomial.C Φ.d ∧
    ∀ y ∈ Φ.T, A.eval₂ (MvPolynomial.aeval (Φ.y y)).toRingHom (Φ.a y) = 0
  klein : ∀ y ∈ Φ.T, ∃ Θ : Klein (Φ.fld y) (g + g) g Φ.ι fun _ _ _ => True,
    Θ.o = Φ.o ∧ Θ.E = Φ.E ∧ Θ.P = Φ.P y ∧ Θ.η = Φ.η y ∧ Θ.θ = fun i => Φ.θ i y
  wr : ∀ k i j, ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z, pd k (Φ.θ i y) z * Φ.θ j y z - Φ.θ i y z * pd k (Φ.θ j y) z =
    ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z)
  hs : ∀ k k' i, ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z, Φ.θ i y z * pd k (pd k' (Φ.θ i y)) z -
    pd k (Φ.θ i y) z * pd k' (Φ.θ i y) z = ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z)
  conn : ∀ ν, ∃ c : Mx g Φ.Reg, ∀ y ∈ Φ.T, ∀ i j, partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (c i s).1 y * Φ.per y s j
class _root_.MumfordTateTateForms.LG.Families : Type 1 where
  Mem : ∀ {K₀ : IntermediateField ℚ ℂ} {n g : ℕ}, Raw K₀ n g → ℕ → Prop
  toBase : ∀ {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {l : ℕ}, Mem Φ l → Φ.TorsionTowerDef1 l
instance _root_.MumfordTateTateForms.LG.Families.theta : Families where
  Mem Φ l := Φ.ThetaFam l
  toBase h := ⟨⟨h.b_dvd.1, h.b_dvd.2.1, (Dvd.intro_left _ rfl).trans h.b_dvd.2.2⟩, h.dom, h.chart, h.an, h.etale, h.klein, h.wr, h.hs, h.conn⟩
def Fam [𝔉 : Families] (l : ℕ) : Prop := 𝔉.Mem Φ l
section
variable {Φ} {𝔉 : Families} {l : ℕ} (h : Φ.Fam l)
include h
theorem Fam.toBase : Φ.TorsionTowerDef1 l := 𝔉.toBase h
theorem Fam.dom : IsOpen Φ.T ∧ IsConnected Φ.T ∧ ∀ y ∈ Φ.T, MvPolynomial.aeval (Φ.y y) Φ.d ≠ 0 := h.toBase.dom
theorem Fam.chart : AnalyticOnNhd ℂ Φ.y Φ.T ∧ ∀ z ∈ Φ.T, AnalyticAt ℂ (Φ.sec z) 0 ∧ Φ.sec z 0 = z ∧ ∀ᶠ ξ in nhds 0, Φ.y (Φ.sec z ξ) = Φ.y z + ξ := h.toBase.chart
theorem Fam.an : AnalyticOnNhd ℂ Φ.a Φ.T ∧ (∀ i j, AnalyticOnNhd ℂ (fun y => Φ.per y i j) Φ.T) ∧
    ∀ i, AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.θ i w.1 w.2) (Φ.T ×ˢ Set.univ) := h.toBase.an
theorem Fam.etale : ∃ A u w : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)), A.Monic ∧ u * A + w * A.derivative = Polynomial.C Φ.d ∧
    ∀ y ∈ Φ.T, A.eval₂ (MvPolynomial.aeval (Φ.y y)).toRingHom (Φ.a y) = 0 := h.toBase.etale
theorem Fam.klein : ∀ y ∈ Φ.T, ∃ Θ : Klein (Φ.fld y) (g + g) g Φ.ι fun _ _ _ => True,
    Θ.o = Φ.o ∧ Θ.E = Φ.E ∧ Θ.P = Φ.P y ∧ Θ.η = Φ.η y ∧ Θ.θ = fun i => Φ.θ i y := h.toBase.klein
theorem Fam.wr : ∀ k i j, ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z, pd k (Φ.θ i y) z * Φ.θ j y z - Φ.θ i y z * pd k (Φ.θ j y) z =
    ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z) := h.toBase.wr
theorem Fam.hs : ∀ k k' i, ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z, Φ.θ i y z * pd k (pd k' (Φ.θ i y)) z -
    pd k (Φ.θ i y) z * pd k' (Φ.θ i y) z = ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z) := h.toBase.hs
theorem Fam.conn : ∀ ν, ∃ c : Mx g Φ.Reg, ∀ y ∈ Φ.T, ∀ i j, partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (c i s).1 y * Φ.per y s j := h.toBase.conn
end

variable {p l k : ℕ} [Fact p.Prime] [Fact l.Prime] (io : ℂ →+* ℂ_[p]) (K : IntermediateField ℚ ℂ)
def val (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) (F : Fn n) : ℂ_[p] :=
  ∑' d : Fin n →₀ ℕ, io (MvPowerSeries.coeff d (Φ.ser z F)) * ∏ i, (x i - io (Φ.y z i)) ^ d i
def Near (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) : Prop := ∀ i, ‖x i - io (Φ.y z i)‖ < 1
def Sends {F : Type} [Field F] (s t : Fn n → F) (γ : Mx g ℤ_[l]) : Prop := ∀ (a : ℕ) (m m' : Fin (g + g) → ℤ),
  (fun i => (m' i : ZMod (l ^ a))) = γ.map (PadicInt.toZModPow a) *ᵥ (fun i => (m i : ZMod (l ^ a))) →
    ∃ c, ∀ i, s (Φ.Y (l ^ a) m i) = c * t (Φ.Y (l ^ a) m' i)
def act (γ : Mx g ℤ_[l]) (e : TensorCoordinates₂ g k ℤ) : TensorCoordinates₂ g k ℤ_[l] := slotwiseTensorAction (fun _ => γ) fun s => (e s : ℤ_[l])
def Slow (C : ℕ) (z : Fin n → ℂ) : Prop := ∀ (d : Fin n →₀ ℕ) i j,
  ‖io (MvPowerSeries.coeff d (Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i j))‖ ≤ (d.degree + 2) ^ C
def Good (z : Fin n → ℂ) : Prop := ¬p ∣ Φ.b ∧ (∀ i, ‖io (Φ.y z i)‖ ≤ 1) ∧ ‖io (MvPolynomial.aeval (Φ.y z) Φ.d)‖ = 1 ∧ ∃ C, Φ.Slow io C z
def Kx (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) : IntermediateField ℚ ℂ_[p] :=
  IntermediateField.adjoin ℚ (insert (Φ.val io z x Φ.a) (io '' K ∪ Set.range x))
def OnEtaleSheet (z : Fin n → ℂ) : Prop := p ≠ 2 ∨ ‖io (Φ.a z)‖ < 1
def Point (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) : Prop :=
  Φ.Good io z ∧ Φ.Near io z x ∧ ((∀ i, x i ∈ closure (io '' K)) ∧ Φ.OnEtaleSheet io z) ∧ Algebra.trdeg ℚ (Φ.Kx io K z x) ≠ 0
def PointDegOne (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) : Prop :=
  Φ.Good io z ∧ Φ.Near io z x ∧ ((∀ i, x i ∈ closure (io '' K)) ∧ Φ.OnEtaleSheet io z) ∧ Algebra.trdeg ℚ (Φ.Kx io K z x) = 1
def Gal (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) : Set (Mx g ℤ_[l]) :=
  {γ | ∃ σ : ℂ_[p] ≃ₐ[Φ.Kx io K z x] ℂ_[p], Φ.Sends (fun F => σ (Φ.val io z x F)) (Φ.val io z x) γ}
end Raw

end MumfordTateTateForms.LG
