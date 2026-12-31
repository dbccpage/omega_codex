import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

variable {F} in
def stdFn (𝔉 : Vec.Frame N F) (j : ℕ) (a b : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) :
    GL (Fin N) K × GL (Fin N) K → ℂ_[p] :=
  (𝔉.U j).indicator (fun k => monom m D (a * (k.1 * k.2) * b))

def TensorOperatorValue (f : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) (x : Vec.Pt K) (α β : Pole p (F.Idx N)) : ℂ_[p] :=
  tn F s (fun k => tn F (!s) (fun k' => f (k, k')) x β) x α

variable (S) in
def LocBody (𝔉 : Vec.Frame N F) (j : ℕ) : Prop :=
  ∃ r, StdOver F S s 𝔉 j r ∧ ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → ∃ u : ℤ → ℂ_[p]ˣ, StdValue F S s 𝔉 j y u

end ArtinAllFieldsProofs.AnalyticPairing
