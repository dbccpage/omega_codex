import Gln.GaussianModel.ArthurParameters.BaseChange.HilbertUnitaryRepresentations
import Gln.GaussianModel.ArthurParameters.Spectrum.HeckeDoubleCosetSum
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Levi

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix MeasureTheory Filter Topology Chevalley
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing Pointwise
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : Place E)

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

structure Convenient [Algebra E F] (w : Place F) : Prop where
  galois : IsGalois E F
  prime : (Module.finrank E F).Prime
  odd : 2 < Module.finrank E F
  liesOver : w.asIdeal.LiesOver v.asIdeal
  fixed (σ : Gal(F/E)) : σ • w.asIdeal = w.asIdeal
  split (u : Place F) (σ : Gal(F/E)) : (Module.finrank E F : 𝓞 F) ∈ u.asIdeal → σ • u.asIdeal = u.asIdeal → σ = 1

def disc : Disc (v.adicCompletionIntegers E) K := (Spectrum.exists_disc v).choose

instance : (disc v).IsField := (Spectrum.exists_disc v).choose_spec.1

theorem disc_τ : Valued.v (disc v).τ.1 = WithZero.exp (-1 : ℤ) := (Spectrum.exists_disc v).choose_spec.2

def toral {R : Type} [CommRing R] : (ι → Rˣ) →* G.points R := G.torus.codRestrict _ G.torus_mem

def radical : Subgroup (G.points K) := (G.ProUnipotentIwahori (disc v)).subgroupOf _

structure Tame where
  S : Subgroup Kˣ
  unit : ∀ s ∈ S, Valued.v s.1 = 1
  ϖ : Kˣ
  d : ℕ
  pos : 0 < d
  val : Valued.v ϖ.1 = WithZero.exp (-d : ℤ)

variable {v} (ℓ : Tame v)

def iwahori : Subgroup (G.points K) := radical G v ⊔ (Subgroup.pi .univ fun _ => ℓ.S).map (toral G)

variable (C) in
def Contracts (μ : ι → ℤ) : Prop := ∀ i, 0 < C.A i ⬝ᵥ μ

def shift (π : G.points K →* H ≃ₗᵢ[ℂ] H) (μ : ι → ℤ) : H →L[ℂ] H :=
  ((v.asIdeal.absNorm : ℂ) ^ ℓ.d) ^ (∑ i, μ i) • coset π (iwahori G ℓ) (toral G (ℓ.ϖ ^ μ ·))

structure IsEigen (π : G.points K →* H ≃ₗᵢ[ℂ] H) (χ : ι → ℂˣ) (φ : ℕ → H) : Prop where
  norm (k) : ‖φ k‖ = 1
  tendsto (μ) : Contracts C μ → Tendsto (fun k => shift G ℓ π μ (φ k) - (char μ χ).1 • φ k) atTop (𝓝 0)

variable (E) in
abbrev automorphic := regular (G.points 𝔸[E]) (G.measure E)

def Occurs (χ : ι → ℂˣ) : Prop := ∃ φ, IsSmooth (automorphic G E) φ ∧ IsEigen G ℓ ((automorphic G E).comp (G.place v)) χ φ

def Escapes (χ : ι → ℂˣ) : Prop := ∃ φ, IsSmooth (automorphic G E) φ ∧ IsEigen G ℓ ((automorphic G E).comp (G.place v)) χ φ ∧ IsNull φ

def turn (χ : ι → ℂˣ) (w : C.Weyl) (i : ι) : ℂˣ := char (w • C.simple i).co χ

def Dominant (χ : ι → ℂˣ) : Prop := ∀ i, 1 ≤ ‖(χ i).1‖

abbrev omitNode (i : ι) := G.levi (C.inclusion (· ≠ i))

end ArthurParameters.Change
