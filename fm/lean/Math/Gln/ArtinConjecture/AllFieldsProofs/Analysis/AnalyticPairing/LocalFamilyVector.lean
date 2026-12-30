import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalDefs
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

open ArtinSoluble.L.Vec (Two) in
def pp (α β : Pole p (F.Idx N)) : Pole p (Two N F) :=
  ⟨Sum.elim α.e β.e, by rintro (i | i); exacts [α.pos i, β.pos i]⟩

open Classical in
def nrmInv (x : GL (Fin N) K) : NormalClosureIntegers K :=
  let n : PadicAlgCl p := ∏ σ : Emb p K, σ (Matrix.det (x : Vec.Mat K N))
  if h : n ∈ NormalClosureIntegers K ∧ n⁻¹ ∈ NormalClosureIntegers K then ⟨n⁻¹ ^ N, (NormalClosureIntegers K).pow_mem h.2 N⟩ else 0

variable {F} in
def gOf (𝔉 : Vec.Frame N F) (j : ℕ) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) : (Vec.Two N F →₀ ℕ) → NormalClosureIntegers K :=
  fun k => ext0 (fun x : GL (Fin N) K => Ω (x⁻¹, 1) * nrmInv x) (Vec.latPt (𝔉.b j) k)

def MahlerCoeffDivisible (g : (Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) : Prop :=
  ∀ n, ‖Vec.mahlerCoefficient (1 : Vec.Two N F → ℂ_[p]) (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (g k)) n‖ ≤ (p : ℝ)⁻¹ ^ n.degree

variable (S) in
def IsVecA (𝔉 : Vec.Frame N F) (j : ℕ) (A : ((Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) → Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K)) : Prop :=
  ∃ (M : ℕ) (ε : ℝ) (u : Vec.Two N F → Kˣ) (R : Type) (_ : NormedCommRing R) (_ : IsUltrametricDist R) (_ : CompleteSpace R)
    (_ : NormOneClass R) (ι : NormalClosureIntegers K →+* R) (ψ : G →* R) (T : Rˣ) (t : ℝ) (c : ℕ) (out : R → E.𝔸 (NormalClosureIntegers K))
    (κ : (Vec.Two N F →₀ ℕ) → Pole p (Vec.Two N F) → R),
    p ^ 3 * (Fintype.card (Vec.Two N F) + 1) < M ∧ Vec.OverconvergentProduct.Small 𝔉 j ((p : ℝ)⁻¹ ^ (M * 2)) ε u ∧
    (∀ z, ‖ι z‖ ≤ 1) ∧ (∀ g, ‖ψ g‖ ≤ 1) ∧ T.1 = ψ (S.π (u (.inl 𝔉.o))) - 1 ∧ 0 < t ∧ t < 1 ∧ ‖T.1‖ ≤ t ∧
    ‖T⁻¹.1‖ ≤ t⁻¹ ∧ ‖(p : R)‖ ≤ t ^ (M * 2) ∧
    (∀ g, ‖(E.ℓ g).toAdd‖ ≤ (p : ℝ)⁻¹ ^ (M * 2) * ‖(E.ℓ (S.π (u (.inl 𝔉.o)))).toAdd‖ → ‖ψ g - 1‖ ≤ t ^ (M * 2)) ∧
    (∀ (α : Type) (B : α → R), Tendsto B cofinite (𝓝 0) → Bdry.Null c fun a => out (B a)) ∧
    (∀ᶠ χ in E.near ℂ_[p], ∃ (φ : R →+* ℂ_[p]) (s : ℝ), Continuous φ ∧ 0 < s ∧ (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) ∧
      (∀ z, φ (ι z) = algebraMap (NormalClosureIntegers K) ℂ_[p] z) ∧ (∀ g, φ (ψ g) = χ g) ∧
      ∀ r, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (out r) χ = φ r) ∧
    (∀ m, Null (κ m)) ∧ (∀ m a, ‖κ m a‖ ≤ (t ^ p ^ 3)⁻¹ ^ (Fintype.card (Vec.Two N F) + m.degree)) ∧
    (∀ (φ : R →+* ℂ_[p]) (s : ℝ), 0 < s → (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) → φ.comp (ι.comp (algebraMap (Z2 p) (NormalClosureIntegers K))) = Vec.inc →
      Vec.IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ (φ T) (𝔉.g j) fun m a => φ (κ m a)) ∧
    ∀ g a, A g a = out (∑' m, Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
      (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m * κ m a)

variable (S) in
def famVec (𝔉 : Vec.Frame N F) (j : ℕ) : ((Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) → Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K) :=
  Classical.epsilon (IsVecA F S 𝔉 j)

variable {F} in
def IsPullOf (Γ : Matrix (Vec.Two N F) (Vec.Two N F) (Q2 p)) (X Y : Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K)) : Prop :=
  (∃ c, Bdry.Null c Y) ∧ ∀ᶠ χ in E.near ℂ_[p], ∃ v : C.Rec.M p (Vec.Two N F),
    (∀ a, v a = E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (X a) χ) ∧ ∀ b, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (Y b) χ = 𝔈.pull Γ v b

variable {F} in
def familyPullback (Γ : Matrix (Vec.Two N F) (Vec.Two N F) (Q2 p)) (X : Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K)) :
    Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K) :=
  Classical.epsilon (IsPullOf Γ X)

variable (S) in
def polePairVec (𝔉 : Vec.Frame N F) (j : ℕ) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) (α β : Pole p (F.Idx N)) : E.𝔸 (NormalClosureIntegers K) :=
  familyPullback (𝔉.change (-j))⁻¹ (famVec F S 𝔉 j (gOf 𝔉 j Ω)) (pp F α β)

end ArtinAllFieldsProofs.AnalyticPairing
