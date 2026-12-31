import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.Main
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

variable (S) in
def PairMeasure {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
    (Ω : GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ) (α β : Pole p (F.Idx N)) : E.𝔸 Λ :=
  mu F s S Λ (fun k => mu F (!s) S Λ (fun k' => Ω (k, k')) β) α

def coset (𝔉 : Vec.Frame N F) (j : ℕ) (g a b : GL (Fin N) K) : Set (GL (Fin N) K × GL (Fin N) K) :=
  {k | (a⁻¹ * k.1, g * k.2 * g⁻¹ * b⁻¹) ∈ 𝔉.U j}

def deg (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) : ℤ := ∑ σ, (∑ i, ∑ j, (m σ i j : ℤ) - N * D σ)

variable (S) in
def StdOver (𝔉 : Vec.Frame N F) (j r : ℕ) : Prop :=
  ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K),
    algebraMap _ ℂ_[p] ∘ Ω = (𝔉.U j).indicator (fun k => monom m D (a * (k.1 * k.2) * b)) →
    ∀ α β, (PairMeasure F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β).Over r r

variable (S) in
def CosOver (𝔉 : Vec.Frame N F) (j r : ℕ) : Prop :=
  ∀ g ∈ Vec.cpt K N, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ)
    (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K),
    algebraMap _ ℂ_[p] ∘ Ω = (coset F 𝔉 j g a b).indicator (fun k => monom m D (k.1 * g * k.2)) →
    ∀ α β, (PairMeasure F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β).Over r r

variable (S) in
def StdValue (𝔉 : Vec.Frame N F) (j : ℕ) (y : Vec.Pt K × Chars G ℂ_[p]) (u : ℤ → ℂ_[p]ˣ) : Prop :=
  ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ), (∀ σ, (N : ℤ) + D σ ≤ integerWeights y.1.χ σ) →
    ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ Ω = (𝔉.U j).indicator (fun k => monom m D (a * (k.1 * k.2) * b)) →
    ∀ α β, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (PairMeasure F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β) y.2 =
      u (deg m D) * tn F s (fun k => tn F (!s) (fun k' => algebraMap _ ℂ_[p] (Ω (k, k'))) y.1 β) y.1 α

variable (S) in
def CosValue (𝔉 : Vec.Frame N F) (j : ℕ) (y : Vec.Pt K × Chars G ℂ_[p]) (u : ℤ → ℂ_[p]ˣ) : Prop :=
  ∀ g ∈ Vec.cpt K N, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ),
    (∀ σ, (N : ℤ) + D σ ≤ integerWeights y.1.χ σ) →
    ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ Ω = (coset F 𝔉 j g a b).indicator (fun k => monom m D (k.1 * g * k.2)) →
    ∀ α β, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (PairMeasure F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β) y.2 =
      u (deg m D) * tn F s (fun k => tn F (!s) (fun k' => algebraMap _ ℂ_[p] (Ω (k, k'))) y.1 β) y.1 α

end ArtinAllFieldsProofs.AnalyticPairing
