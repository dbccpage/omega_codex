import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
noncomputable section
open PadicHodge
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Fintype ι]

def IsTilt (x : Fl p) (r : ℕ → ℂ_[p]) : Prop := ∀ (n : ℕ) (y : Fl p), y ^ p ^ n = x → (y.untilt : ℂ_[p]) = r n

variable (p) in
def ainfToDeRham : Ainf p →+* BdRPlus p := (algebraMap (AinfP p) (BdRPlus p)).comp (algebraMap (Ainf p) (AinfP p))

def HasTheta (b : BdRPlus p) (c : ℂ_[p]) : Prop := ∃ (m : ℕ) (r : Ainf p), (θ p r : ℂ_[p]) = p ^ m * c ∧
  (p : BdRPlus p) ^ m * b - ainfToDeRham p r ∈ (kerP p).map (algebraMap (AinfP p) (BdRPlus p))

def mu (z : P.Roots p) : BdRPlus p := ainfToDeRham p (tm (Classical.epsilon (IsTilt · fun n => (z.ζ n : ℂ_[p]))) - 1)

structure Disc.IsLift (D : Disc p ι X) (R : Subring ℂ_[p]) (x : X) (ev : D.holIn R →+* BdRPlus p) : Prop where
  theta : ∀ f, HasTheta (ev f) (f.1 x)
  teich : ∀ (f : ℕ → D.holIn R) (y : Fl p), (∀ n, f (n + 1) ^ p = f n) → IsTilt y (fun n => (f n).1 x) → ev (f 0) = ainfToDeRham p (tm y)
  cont : ∀ ρ > D.rad x, ∀ k : ℕ, ∃ m : ℕ, ∀ f : D.holIn R, (∀ y, D.rad y ≤ ρ → ‖f.1 y‖ ≤ 1) → ∃ r : Ainf p,
    (p : BdRPlus p) ^ m * ev f - ainfToDeRham p r ∈ (kerP p).map (algebraMap (AinfP p) (BdRPlus p)) ^ k

def Disc.IsPeriod (D : Disc p ι X) (z : P.Roots p) (R : Subring ℂ_[p]) (f : X → ℂ_[p]) (x : X) (c : ℂ_[p]) : Prop :=
  ∃ (h : f ∈ D.holIn R) (ev : _) (b : BdRPlus p), D.IsLift R x ev ∧ ev ⟨f, h⟩ = mu z * b ∧ HasTheta b c

namespace Cover
variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (G : Cover p K ι) (z : P.Roots p)

open Classical in
def per (v : G.X) (τ : Emb p K) : ℂ_[p] :=
  if G.q τ v = 0 then Classical.epsilon (G.D.IsPeriod z (CompletedUnramifiedField p K) (G.q τ) v) else G.q τ v

def F [DecidableEq ι] (I : ι → Emb p K) (v : G.X) (χ : K → ℂ_[p]) (k : Emb p K → ℤ) : M p ι :=
  (∏ τ, G.per z v τ ^ k τ) • G.frac I v (onUnits (smooth χ k)) k

end Cover
end ArtinSoluble.C.Rec
