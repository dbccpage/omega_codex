import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Cochains
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SectionsAndCoordinates
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} (Λ : Legs F) (J : Type) [Fintype J]

def LegDisc : Disc p J (J → Λ.B1.X) where
  T x j := Λ.B1.D.T (x j) 0
  inj _ _ h := funext fun j => Λ.B1.D.inj (funext fun i => Subsingleton.elim 0 i ▸ congrFun h j)
  lt _ _ := Λ.B1.D.lt _ _
  surj t h := by
    choose x hx using fun j => Λ.B1.D.surj (fun _ => t j) fun _ => h j
    exact ⟨x, funext fun j => congrFun (hx j) 0⟩

def lE (σ : Emb p K) : Hol Λ.B1.D := Hol.mk _ (Λ.l σ)
def dilationPullback (u : K) : Hol Λ.B1.D →ₐ[ℂ_[p]] Hol Λ.B1.D := Hol.pull _ _ (u • ·)

variable {J}
def legAt (j : J) : Hol Λ.B1.D →ₐ[ℂ_[p]] Hol (LegDisc Λ J) := Hol.pull _ _ (· j)
def monomialPullback (u : J → Kˣ) (w : Equiv.Perm J) : Hol (LegDisc Λ J) →ₐ[ℂ_[p]] Hol (LegDisc Λ J) := Hol.pull _ _ fun y j => (u j : K) • y (w j)
def gap (i j : J) (u : K) : Hol (LegDisc Λ J) := Hol.mk _ fun y => Λ.B1.D.T (y i - u • y j) 0 1

variable (J)
def NonzeroLegsLocus : Set (Pt p (Hol (LegDisc Λ J))) := {x ∈ spec (LegDisc Λ J) | ∀ j, x (Hol.coord _ j 1) ≠ 0}
def Apart : Set (Pt p (Hol (LegDisc Λ J))) := {x ∈ NonzeroLegsLocus Λ J | ∀ i j, i ≠ j → ∀ u : Kˣ, x (gap Λ i j u) ≠ 0}

def decay (c : ℝ) (n : ℕ) (x : Pt p (Hol (LegDisc Λ J))) : ℝ :=
  c * ∏ j, min |Real.log (x (Hol.coord _ j 1))| |Real.log (x (Hol.coord _ j 1))|⁻¹ ^ n

variable {J}
open Classical in
def unitFn (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (u : Kˣ) : ℂ_[p] := if ‖(u : K)‖ = 1 then (ϑ u : ℂ_[p])⁻¹ else 0

def AlexanderSpanierDeRhamCochain.gamma (σ : Emb p K) (Ψ : Kˣ → ℂ_[p]) (r : ℝ) : AlexanderSpanierDeRhamCochain p (Hol Λ.B1.D) :=
  AlexanderSpanierDeRhamCochain.tube (spec Λ.B1.D) (fun _ : Fin 1 => lE Λ σ) (cpt Λ.B1.D ∘ fun k : K => k • Λ.t σ) (ext0 Ψ) * AlexanderSpanierDeRhamCochain.radialCocycle r (lE Λ σ)

def AlexanderSpanierDeRhamCochain.loops (ϑ : J → Kˣ →ₜ* ℂ_[p]ˣ) (σ : J → Emb p K) (o : J ↪ ℕ) (t : ℝ) : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ J)) :=
  AlexanderSpanierDeRhamCochain.prod fun j => AlexanderSpanierDeRhamCochain.map (legAt Λ j) (AlexanderSpanierDeRhamCochain.gamma Λ (σ j) (unitFn (ϑ j)) (t ^ (o j + 1)))

def eigen (σ : Emb p K) (w : Emb p K → ℤ) (ε : ℝ) : CylinderFunction ℂ_[p] (Hol Λ.B1.D) :=
  ∏ τ, ((Λ.per σ τ)⁻¹ • CylinderFunction.inv ε (lE Λ τ)) ^ (w τ).toNat

def AlexanderSpanierDeRhamCochain.radial (ε : J → Kˣ →ₜ* ℂ_[p]ˣ) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (σ : J → Emb p K) (u : J → Kˣ) (o : J ↪ ℕ) (t : ℝ) : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ J)) :=
  AlexanderSpanierDeRhamCochain.map (monomialPullback Λ u⁻¹ 1) (AlexanderSpanierDeRhamCochain.fn (∏ j, CylinderFunction.rename (legAt Λ j) (eigen Λ (σ j) (integerWeights χ) (t ^ (o j + 1) / 2))) *
    AlexanderSpanierDeRhamCochain.loops Λ (fun j => ε j * sm χ) σ o t)

def IsBounded {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] (ε : J → Kˣ →ₜ* ℂ_[p]ˣ)
    (v : (Kˣ →ₜ* ℂ_[p]ˣ) → (J → Emb p K) → (J → Kˣ) → V) : Prop :=
  ∃ c > 0, ∃ n, ∀ (I : Type) [Fintype I] (a : I → ℂ_[p]) (χ : I → Kˣ →ₜ* ℂ_[p]ˣ) (σ : I → J → Emb p K) (u : I → J → Kˣ) (o : I → J ↪ ℕ),
    (∀ i, IsAlg (χ i) ∧ ∀ τ, 1 ≤ integerWeights (χ i) τ) →
    (∃ᶠ t in 𝓝[>] 0, (weighted (decay Λ J c n)).Exact (Apart Λ J) (Fintype.card J) (∑ i, a i • AlexanderSpanierDeRhamCochain.radial Λ ε (χ i) (σ i) (u i) (o i) t)) →
    ‖∑ i, a i • v (χ i) (σ i) (u i)‖ ≤ 1
end ArtinSoluble.L.BerkovichSpaces
