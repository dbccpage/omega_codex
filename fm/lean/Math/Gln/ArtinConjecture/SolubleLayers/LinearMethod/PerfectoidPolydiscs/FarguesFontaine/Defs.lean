import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichSpectrum
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far
open C.Rec (Unif)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {T : Type} [NormedField T] [IsUltrametricDist T] {r : C.Rec.LF.O K →+* T}

variable (U r) in
structure Per where
  B : Type
  [ring : CommRing B]
  [algebra : Algebra K B]
  N : ℝ → AbsoluteValue B ℝ
  N_add : ∀ t, IsNonarchimedean (N t)
  N_const : ∀ t k, N t (algebraMap K B k) = ‖k‖
  tm : T →*₀ B
  NormTeichmuller : ∀ t x, N t (tm x) = ‖x‖ ^ Real.exp t
  teichmullerAdd : ∀ t x y, N t (tm (x + y) - tm x - tm y) ≤ ‖U.π‖ * max (N t (tm x)) (N t (tm y))
  teichmullerResidue : ∀ t a, N t (tm (r a) - algebraMap K B a) ≤ ‖U.π‖
  orth : ∀ t (s : Finset ℤ) (c : ℤ → T), ∀ i ∈ s, N t (U.π ^ i • tm (c i)) ≤ N t (∑ i ∈ s, U.π ^ i • tm (c i))
  dense : ∀ w (a b : ℝ), ∀ ε > 0, ∃ (s : Finset ℤ) (c : ℤ → T), ∀ t ∈ Set.Icc a b, N t (w - ∑ i ∈ s, U.π ^ i • tm (c i)) ≤ ε
  complete : ∀ x : ℕ → B, (∀ t, Tendsto (fun n => N t (x (n + 1) - x n)) atTop (𝓝 0)) →
    ∃ w, ∀ t, Tendsto (fun n => N t (w - x n)) atTop (𝓝 0)
  φ : B ≃ₐ[K] B
  frobeniusTeichmuller : ∀ x, φ (tm x) = tm (x ^ p ^ U.f)
  N_φ : ∀ t w, N t (φ w) = N (t + Real.log (p ^ U.f)) w

attribute [instance] Per.ring Per.algebra

namespace Per
variable (P : Per U r)

instance : Nontrivial P.B := ⟨algebraMap K _ 1, 0, (P.N 0).ne_zero_iff.1 (by rw [P.N_const]; simp)⟩

def E (j : ℕ) : Submodule K P.B := Module.End.eigenspace P.φ.toLinearMap (U.π ^ j)

def Sums {I : Type} (u : I → P.B) (w : P.B) : Prop := ∀ t, Tendsto (fun s : Finset I => P.N t (w - ∑ i ∈ s, u i)) atTop (𝓝 0)

variable [CharP T p] [PerfectRing T p]

def term (j : ℕ) (x : T) (i : ℤ) : P.B := U.π ^ (-(i * j)) • P.tm ((frobeniusEquiv T p ^ (U.f * i)) x)

def lam (j : ℕ) (x : T) : P.B := Classical.epsilon (P.Sums (P.term j x))

end Per

variable (U) in
structure Untilt (Ω : Geo p) where
  T : Type
  [field : NormedField T]
  [ultra : IsUltrametricDist T]
  [complete : CompleteSpace T]
  [closed : IsAlgClosed T]
  [char : CharP T p]
  sharp : T →*₀ Ω
  norm_sharp : ∀ x, ‖sharp x‖ = ‖x‖
  sharp_add : ∀ x y, ‖sharp (x + y) - sharp x - sharp y‖ ≤ ‖(p : Ω)‖ * max ‖x‖ ‖y‖
  roots : ∀ u : ℕ → Ω, (∀ n, u (n + 1) ^ p = u n) → ∃ x, ∀ n y, y ^ p ^ n = x → sharp y = u n
  r : C.Rec.LF.O K →+* T
  P : Per U r
  l : C.Rec.Emb p K → P.B →+* Ω
  l_const : ∀ σ k, l σ (algebraMap K _ k) = algebraMap ℂ_[p] Ω (σ k)
  apply_teichmuller : ∀ σ x, l σ (P.tm x) = sharp x ^ p ^ U.d σ
  l_le : ∀ σ w, ‖l σ w‖ ≤ P.N (Real.log (p ^ U.d σ)) w

attribute [instance] Untilt.field Untilt.ultra Untilt.complete Untilt.closed Untilt.char

end ArtinSoluble.L.BerkovichSpaces.Far
