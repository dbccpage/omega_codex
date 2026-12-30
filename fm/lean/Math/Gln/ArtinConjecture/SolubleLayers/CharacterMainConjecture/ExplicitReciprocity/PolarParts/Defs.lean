import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Fintype ι]

variable (ι) in
structure Rad where
  w : ι → ℝ
  pos : ∀ i, 0 < w i
  generic : ∀ (a : ι → ℚ) (c : ℚ), ∑ i, a i * w i = c → a = 0

variable (ι) in
def Rad.radiiTendToOne : Filter (Rad ι) := (𝓝 0).comap Rad.w

def Rad.wt (ρ : Rad ι) (a : ι → PInvertedNaturals p) : ℝ := (p : ℝ) ^ (-∑ i, ((a i : ℚ) : ℝ) * ρ.w i)

namespace Disc
variable (D : Disc p ι X) (ρ : Rad ι)

def ord (F : X → ℂ_[p]) : ι → PInvertedNaturals p := Classical.epsilon fun a => ∀ b, ‖D.coeff F b‖ * ρ.wt b ≤ ‖D.coeff F a‖ * ρ.wt a

open Classical in
def invAt (a : ι → PInvertedNaturals p) (F : X → ℂ_[p]) : M p ι := if h : ∀ i, 0 < a i then
  ∑' n : ℕ, (D.coeff F a ^ (n + 1))⁻¹ • D.mul ((D.coeff F a • D.mon a - F) ^ n) (.single (Pole.add ⟨a, h⟩ (n • a))) else 0

def polar (g F : X → ℂ_[p]) : M p ι := D.mul g (D.invAt (D.ord ρ F) F)

def IsMonic (F : X → ℂ_[p]) (a : ι → PInvertedNaturals p) : Prop := ∀ x, ‖F x - D.mon a x‖ ≤ ‖(p : ℂ_[p])‖

def IsMono (φ : X → X) (s : Equiv.Perm ι) (l : ι → ℤ) : Prop := ∀ x i b, D.T (φ x) i b = D.T x (s i) (ppow p (l i) * b)

end Disc

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

structure Cover.IsShift {j : ℕ} (G : Cover p K (Fin (j + 1))) (U : Unif p K) : Prop where
  zero : ∀ x b, G.D.T (U.π • x) 0 b = G.D.T x (Fin.last j) b ^ p ^ U.f
  succ : ∀ x (i : Fin j), G.D.T (U.π • x) i.succ = G.D.T x i.castSucc

end ArtinSoluble.C.Rec
