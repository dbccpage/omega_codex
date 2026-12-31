import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Lengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Defs

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open Grand.Limit RamanujanBound Filter Transport Robustness.Values
open Robustness (Sub)
open Summit.Near (EvenSiteBaseChange)
open scoped NNReal FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {H : (convex P).Convex}

def PartialClassEmbedding.Test.lin (T : PartialClassEmbedding.Test (X.self.all.axes H)) : Transport.Test H := ∑ a ∈ T.t.support, T.t a • .proj a

namespace SheafComparison

def AdaptedToRay (𝕋 : EvenSiteBaseChange X.self) (N : ℕ) (ν : ℝ) (η : ℝ≥0) {V : Type} [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] {ρ : _ →+* Module.End 𝕋.base.Cᵐᵒᵖ V} (Γ : Sub (X.self.all.deg H) ρ) : Prop :=
  ∃ (B : Bed H 𝕋) (M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (ι : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (B.n a) → 𝕋.base.C)
    (p : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] V), B.G = ⊤ ∧ B.R.IsRowMatrixModel M ι ∧ (∀ a v ω, 0 ≤ v.1 → 0 ≤ ω → Hall B.R a v ω) ∧
    (∀ x ∈ Set.Icc (1 : ℝ) N, B.R.dim (x • (convex P).polar H) ≤ ν) ∧ (∀ ⦃a b x⦄, x ∈ X.self.all.deg H (b - a) → ∀ v, p b (M.act a b x v) = ρ x (p a v)) ∧
      ∀ n ∈ Finset.Icc 1 N, letI a := n • (convex P).polar H; (p a).range ≤ Γ.row a ∧ Grand.ParametrisedFamilies.gauge _ (Γ.row a) (p a).range ≤ η

abbrev stage (𝕋 : EvenSiteBaseChange X.self) (𝒦 : Set (Deg H)) := Robustness.Values.stage 𝕋 (H := H) .polar (Robustness.Inner.kind ((X.self.all.cox H).form '' 𝒦))

variable (d) in
def HasLinks (N : ℕ) : Prop := ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Model P d⦄ ⦃𝒰 : Ultrafilter ι⦄ ⦃H : ι → (convex P).Convex⦄ (𝕋 : ι → EvenSiteBaseChange X.self) ⦃𝒦 : ∀ i, Set (Deg (H i))⦄
  ⦃T : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (H i))⦄ ⦃a : ℝ⦄, letI L i := stage (𝕋 i) (𝒦 i)
  (∀ i, IsLarge (H i).1) → (∀ i, X.IsBig (H i) ∧ (T i).IsPlain ∧ PartialClassEmbedding.Test.Suits (L i) (T i)) →
  (∀ᶠ i in 𝒰, ∀ g ∈ 𝒦 i, 0 ≤ g.1 ∧ Dom (X.self.all.rich (H i)) ((N : ℝ)⁻¹ • (convex P).polar (H i)) g) → a ∈ Set.Ioc 0 1 →
  Transport.Deep X 𝒰 (T · |>.lin) (Subtype.val '' 𝒦 ·) (fun i => (convex P).polar (H i)) a →
  ∃ σ, Robustness.Ranks.IsRank 𝒰 (L := L) N σ ∧ ∀ ⦃M m ν⦄ ⦃x : ι → ℝ⦄ ⦃η : ℝ≥0⦄, 0 < η →
    (∀ᶠ i in 𝒰, ∃ (V : ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ) (ρ : _ →+* Module.End (𝕋 i).base.Cᵐᵒᵖ V) (Γ Z : Sub (X.self.all.deg (H i)) ρ) (b : ℝ),
      PartialClassEmbedding.Test.Pair (l := L i) (T i) N Γ Z m (x i + b) b η ∧ AdaptedToRay (𝕋 i) N ν η Γ ∧ M i = Γ.sp Z) → ∀ᶠ i in 𝒰, |a * σ M - x i| ≤ N * η

end SheafComparison

end FormsAsCovers.Summit.Diagonal
