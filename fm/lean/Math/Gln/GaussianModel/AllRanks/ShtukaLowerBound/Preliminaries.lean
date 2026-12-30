import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Defs
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.FarCycles
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeExponents
import Gln.GaussianModel.AllRanks.Growth.Entropy

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

structure FarData (m : ℕ) where
  C : Cycle (Sht.consts (matrices L) n) (Fin m)
  H : Densities → Fin m → FarHeight (matrices L) n
  c : ℝ
  pos : 0 < c
  near {R : ℝ} : 1 ≤ R → ∀ A : Lin.Sub _ Unit, Tendsto (fun r => dist (C.val r (Sht.act _ (widen n R) A)) (C.val (R ^ n * r) A)) atTop (𝓝 0)
  heights (d) : C.HasHeights d fun i => (FarHeightComposite.second (H d i)).height
  excess (d i) : Tendsto (H d i).excess (H d i).𝒰 atTop
  size (d i φ) : ((H d i).rho 0 φ).Size (c⁻¹ * mass φ) 0
  ample (d) {ψ : Fin (m + 1) → Test (Fin n) ℝ} : IsSimplex ψ → C.Ample d (fun i => (FarHeightComposite.second (H d i)).height) (fun j i => (FarHeightComposite.second (H d i)).ρ (ψ j.succ - ψ 0)) c

structure TameData where
  T : GaussianFoundations.Class (Sht (matrices L) n)
  le : (Sht.consts _ n).toClass ≤ T
  dense {ι : Type} [Finite ι] (A : Lin.Sub _ ι) : ∀ ε > 0, ∃ B, T B ∧ dist B A < ε
  bdl {ι : Type} [Finite ι] {A : Lin.Sub _ ι} : T A → ∀ s : FarHeightComposite L n, Bdl (s.emb A)
  uniform {A : Lin.Sub _ Unit} {H : FarHeight (matrices L) n} (μ : Mirror (matrices L) n) : T A → Tendsto H.excess H.𝒰 atTop →
    ∃ b, ∀ R > 0, ht (H.emb (Sht.act _ (widen n R) A)) ≤ R ^ n * b ∧ ht (H.emb (μ (Sht.act _ (widen n R) A))) ≤ b
  dim : (Sht.scaling (matrices L) n).DimLe (2 * frank n)

end Grand.Lower
