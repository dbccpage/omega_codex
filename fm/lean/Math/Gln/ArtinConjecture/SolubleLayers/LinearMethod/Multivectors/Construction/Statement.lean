import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Functions
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Fam
variable {p : ℕ} [Fact p.Prime] {C A Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]

variable (p) in
structure Locals where
  Fr : ∀ (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K], Blk.Frame K
  Bd : ∀ (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K], Blk.Bd (Fr K)

variable (B : Base p) (W : Basic) {L : LimitField p} [B.Over L.toSubgroup]

variable (L) in
abbrev localToClassGroup (S : Set (Place p)) (v : B.PrimesAboveP L) : v.Kˣ →ₜ* Cl L.toSubgroup S := B.comp v.emb (toCl _ S)

structure Wide (S₀ : Set (Place p)) (ν : Ch L) (S : Set (Place p)) : Prop where
  sub : S₀ ⊆ S
  unr : Z.UnrOut S ν
  full : Blk.Full (localToClassGroup B L S)
  tame : ∃ l : Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p], l ≠ 1 ∧ ∀ v u, l (localToClassGroup B L S v u) = 1

variable {B}

def base (ν : Ch L) (η : Blocks W.N A fun v : B.PrimesAboveP L => v.K) : Blocks W.N A fun v : B.PrimesAboveP L => v.K := fun v i =>
  η v i * Blk.push (Blk.cp p A) (Blk.isHom_scalarMap p A).cont (B.comp v.emb ν) * (∏ σ : Emb p v.K, Blk.emb A σ) ^ W.top

variable {W} (C)

structure Multivector (V : Values B W) (𝔏 : Locals p) (X : Forms B W L Λ) (ν : Ch L) (ι : Λ →+* A)
    (η : Blocks W.N A fun v : B.PrimesAboveP L => v.K) where
  z : ∀ S : Set (Place p), Chars (Cl L.toSubgroup S) C → ∀ δ : Blocks W.N A fun v : B.PrimesAboveP L => v.K, Multi δ
  s : Bool → ℕ → (∀ v : B.PrimesAboveP L, Chars v.Kˣ ℂ_[p]) → A
  y : L.toSubgroup
  point : IsPoint ι
  smooth : ∀ v i, IsLocallyConstant (η v i)
  distinct : ∀ v, Pairwise fun i j => ∃ u, IsUnit ((η v i u : A) - η v j u)
  s_congr : ∀ t n δ δ', (∀ (v : B.PrimesAboveP L) (u : v.Kˣ), ‖(u : v.K)‖ = 1 → δ v u = δ' v u) → s t n δ = s t n δ'
  analytic : ∀ S [Fact (IsLevel L.toSubgroup S)], Wide B X.S₀ ν S → IsAnalytic (base W ν η) (localToClassGroup B L S) (z S)
  far : ∀ S [Fact (IsLevel L.toSubgroup S)], Wide B X.S₀ ν S → HasFar (base W ν η) (localToClassGroup B L S) (z S) (fun v => 𝔏.Fr v.K) W.top
  hasΘ : ∀ S [Fact (IsLevel L.toSubgroup S)], Wide B X.S₀ ν S → V.HasΘ X ν S ∧ ∀ t, (V.Θ X ν S t).IsOver
  val : ∀ S [Fact (IsLevel L.toSubgroup S)], Wide B X.S₀ ν S → (edge B L S).Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ,
    χ = (edge B L S).θ ζ n * δ → (∀ v, High W.top (χ.comp (localToClassGroup B L S v))) →
      ∏ t, s t n (fun v => χ.comp (localToClassGroup B L S v)) = Blk.cp p A (∏ v, W.P p (χ.comp (localToClassGroup B L S v))) ∧
      ∀ t, z S (up C χ) _ (hPos (fun v : B.PrimesAboveP L => 𝔏.Bd v.K) t (blk (base W ν η) (localToClassGroup B L S) (up C χ))) =
        s t n (fun v => χ.comp (localToClassGroup B L S v)) *
          (up C χ (toCl _ S (cond t 1 y)) : C) • (edge B L S).val ι (V.Θ X ν S t) (up C χ)

end ArtinSoluble.L.Multivectors
