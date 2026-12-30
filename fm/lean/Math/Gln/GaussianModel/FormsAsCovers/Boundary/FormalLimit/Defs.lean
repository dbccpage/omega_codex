import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Complexes
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.ComplexLimits

noncomputable section
namespace FormsAsCovers.Boundary.Tower
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Big
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
open Filter Topology Real
open scoped NNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r}

abbrev mulBy {R : Type} [Ring R] [BigLength R] (y : Form 𝒜) (M : 𝔸.Mod R) : M ⟶ (tw y.g).obj M := ObjectProperty.homMk (M.obj.times y.cen y.g)

structure Ladder {R : Type} [Ring R] [BigLength R] (y : Form 𝒜) (σ : Slicing (𝔸.Mod R)) (θ : ℝ) where
  (Q I : ℕ → 𝔸.Mod R)
  ι (k) : Q k ⟶ Q (k + 1)
  j (k) : Q 0 ⟶ Q k
  j_zero : j 0 = 𝟙 _
  j_succ (k) : j k ≫ ι k = j (k + 1)
  q (k) : Q (k + 1) ⟶ I k
  tri (k) : IsTri (j (k + 1)) (q k)
  e (k) : I k ⟶ (tw y.g).obj (Q k)
  comm (k) : q k ≫ e k ≫ (tw y.g).map (ι k) = mulBy y (Q (k + 1))
  kills : Kills y (𝟙 (Q 0).obj)
  below (k) : σ.below (θ + π) (Q k)
  above (k) : σ.above θ ((tw y.g).obj (Q k))
  above_e (k) : σ.above θ (cone (e k))
  above_ι (k) : σ.above θ ((tw y.g).obj (cone (ι k)))

variable {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)]

def HasZeroLimit (U : Ultrafilter I) (c : I → ℝ≥0) (E : ∀ i, 𝔸.Large (R i)) : Prop := ∀ a j, Tendsto (fun i => c i * (E i).hl a j) U (𝓝 0)

end FormsAsCovers.Boundary.Tower
