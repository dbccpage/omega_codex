import Gln.GaussianModel.FiniteCovers.InfinitePlace.Plane
import Gln.GaussianModel.FiniteCovers.Cells.Defs
import Gln.GaussianModel.FiniteCovers.Entropy.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Defs

noncomputable section
namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Real

structure Scene (L : Lin) [World L] [Sheaves L] [Places L] (Z : Flow) extends Local Z where
  c : GaussianFoundations.Curve L Z
  arithmetic : c.Arithmetic
  D : PrimeDivisors L Nat.Primes
  ord_eq (p) : D.ord p =ᵐ[volume] c.ord p
  T : SlidingFunctions.Tower D Z
  G : Entropy.Gauss c.C
  off : Disjoint G.sites (⋃ w, (c.factor w).sites)
  curve {Z' : Flow} (q : Onto Z Z') : Z'.Lie → ∃ C : FullCurve D Z', C.Sharp ∧ (∀ w ψ, C.K w ψ = c.kernel w (ψ ∘ q)) ∧
    (∀ ψ, C.energy ψ = c.energy (ψ ∘ q)) ∧ C.sites = (⋃ w, (c.factor w).sites) ∧ (∀ ω, C.frob ω = q (T.θ ω)) ∧
      ∀ p, (∀ u ∈ T.inertia p, q u = 1) → p ∈ C.good
  noDiffusion {Z' : Flow} [Linear Z'] (q : Onto Z Z') : HasNoDiffusionPart (fun ψ => c.energy (ψ ∘ q)) (q.hom.comp ι)
  crossings : ∃ C : ℝ, ∀ j H, Tame j H → c.κTotal {u | |Z.pos u| ≤ 1 / 2 ∧ T.galois u ∉ H} ≤ .ofReal (C * j)
  gauss : toLocal.Gauss
  periods : ∀ᵐ v, (∃ z ∈ c.stab v, Z.pos z ∈ Ioo 0 (log 2)) → ∃ g ∈ gauss.H, ∀ z ∈ c.stab v, z ∈ gauss.H → ∃ u, z = g * ι u * g⁻¹
  support {O : Set ℂ} : IsOpen O → O.Nonempty → 0 ∉ O → c.κTotal (gauss.χ ⁻¹' O) ≠ 0
  regular : ∀ᵐ v, c.κ v ≠ 0 → RegularPlace v

namespace Scene
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Scene L Z)

instance : Crossings.Arith S.c := Crossings.arith S.arithmetic

instance : PrimeCrossings S.c := S.arithmetic.primeCrossings

abbrev InGaussianSubspaces (X : L.Sub Unit) : Prop := On S.G.sites X

def ConstW (X : L.Sub Unit) : Prop := S.c.C X ∧ S.InGaussianSubspaces X

end Scene
end FiniteCoverTheory.Converse
