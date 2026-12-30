import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EisensteinKroneckerDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
open scoped ComplexOrder
namespace ArtinSoluble.L.Op
open C.Rec Loc
open Z.K (cob herm Frac)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k J I Γ A : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J]

structure Periods (Q : Quad p k 𝔈) where
  μ : (k → ℤ) → Pole p Unit → ℂ_[p]
  Ω : Bool → ℂ_[p]
  b : Bool → (FiniteAdeleRing (𝓞 k) k)ˣ
  u : Bool → Q2 p
  b_true : b true = 1
  norm_u : ∀ s, ‖u s‖ = 1
  tendsto_u : ∀ s, Tendsto Q.e ((𝓝 (b s).val).comap (algebraMap k _)) (𝓝 (u s))
  plus : Q.IsEis true (Ω true) μ
  isEis : ∀ s, Q.IsEis s (Ω s) fun φ a => M.pair (μ (dil (b s).val φ)) (𝔈.pull (.diagonal fun _ => u s) (.single a))

def tup (u : J → I) : List I := .ofFn fun i => u ((Fintype.equivFin J).symm i)

def frac (σ : k →+* ℂ) (ϕ : (J → k) → ℂ) (P R : MvPolynomial J ℂ) : Frac J :=
  fun l u => Function.extend (σ ∘ ·) ϕ 0 l * P.eval u * R.eval (star l)

def Quad.vec (Q : Quad p k 𝔈) (s : Bool) (Ψ : (J → Q2 p) → ℂ) (P R : MvPolynomial J ℂ) : M p J :=
  𝔈.cls s (Q.ι ∘ Ψ) (fun x => R.eval₂ Q.ι fun i => 𝔈.coord s (!s) (x i)) (P.map Q.ι)

structure IsForm (σ : k →+* ℂ) (U : Submodule k (J → k)) (H : Matrix J J ℂ) : Prop where
  pos : H.PosSemidef
  ker : ∀ z, herm H z z = 0 ↔ z ∈ Submodule.span ℂ ((σ ∘ ·) '' (U : Set (J → k)))

variable (k J) in
@[ext] structure FramedVertex where
  g : GL J k
  U : Submodule k (J → k)

instance : MulAction (GL J k) (FramedVertex k J) where
  smul γ v := ⟨γ * v.g, v.U.map γ.val.mulVecLin⟩
  one_smul v := FramedVertex.ext (one_mul _) (show v.U.map _ = _ by simp)
  mul_smul γ δ v := FramedVertex.ext (mul_assoc _ _ _) (show v.U.map _ = (v.U.map _).map _ by simp [Submodule.map_comp])

structure Quad.IsCochain (Q : Quad p k 𝔈) (𝔠 : Cut p) (r : ℕ) (κ : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p]) : Prop where
  witt : ∀ t φ a, κ t φ a ∈ Witt p
  deg : ∀ t, t.length ≠ r → κ t = 0
  rel : ∀ t, sInf (subs FramedVertex.U t) ≠ ⊥ → κ t = 0
  add : ∀ t φ ψ, Good 𝔠 (subs FramedVertex.U t) φ → Good 𝔠 (subs FramedVertex.U t) ψ → κ t (φ + ψ) = κ t φ + κ t ψ
  smul : ∀ (γ : GL J k) t φ, Good 𝔠 (subs FramedVertex.U (t.map (γ • ·))) φ → ∀ α,
    M.pair (κ (t.map (γ • ·)) φ) α = M.pair (κ t (φ ∘ γ.val.mulVec)) (𝔈.pull (γ.val.map Q.e) α)

structure Quad.IsKernel (Q : Quad p k 𝔈) (𝔠 : Cut p) (μ : (k → ℤ) → Pole p Unit → ℂ_[p])
    (κ : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p]) : Prop extends Q.IsCochain 𝔠 (Fintype.card J) κ where
  closed : ∀ t φ, Good 𝔠 (subs FramedVertex.U t) φ → cob (κ · φ) t = 0
  prod : ∀ (γ : J → GL J k) (φ : J → k → ℤ), (∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (φ i)) → ∀ a,
    κ (tup fun i => ⟨γ i, LinearMap.ker (LinearMap.proj i)⟩) (fun x => ∏ i, φ i (x i)) a = ∏ i, μ (φ i) (subPole (fun _ => i) a)

end ArtinSoluble.L.Op
