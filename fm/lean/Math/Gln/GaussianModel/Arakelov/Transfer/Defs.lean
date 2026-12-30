import Gln.GaussianModel.Arakelov.MatrixModules.Realisation
import Gln.GaussianModel.Arakelov.Digits.AdmissibleForms

noncomputable section
namespace Arakelov.Transfer
open Filter Topology GaussianVarieties GaussianCohomology RamanujanBound GaussianFoundations.Laurent Matrix
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
open Fintype (card)
variable {τ : Scale} {𝔽 Λ α J κ : Type} [Ring 𝔽] [Fintype Λ] [Fintype α] {S : Blocks} {X : Variety Qbar} [e : Embedded X S] {d : ℕ} (𝔉 : Digit.Frame X d) {g g' : τ → X.G}

def solutions (T : Submodule 𝔽 (κ → 𝔽)) (M : J → Submodule 𝔽 (κ → 𝔽)) (f : J → α → 𝔽) : Submodule 𝔽 (α → κ → 𝔽) :=
  (.pi .univ fun _ => T) ⊓ ⨅ j, (M j).comap (∑ p, (LinearMap.mulRight 𝔽 (f j p)).compLeft κ ∘ₗ .proj p)

def HasRates (g : τ → X.G) (a : S.ι → ℝ) : Prop := ∀ k, 0 < a k ∧
  if S.moving k then Tendsto (fun i => (e.degree.symm (g i) k / τ.N i : ℝ)) τ.𝒰 (𝓝 (a k)) else ∀ᶠ i in τ.𝒰, e.degree.symm (g i) k = ⌈a k⌉

def ordinary (m : S.Mark) (n : ℕ) (g : X.G) : Submodule Qbar (𝔉.V g → Qbar) :=
  (((m.ideal (S.units n)).map e.reduce).restrictScalars Qbar).comap (Fintype.linearCombination Qbar (𝔉.vec g))

variable {𝔉} (ρ : Action 𝔽 (Adm (τ := τ))) (l : Λ ↪ Site) (P : Place Λ fun i => 𝔉.V (g i)) (Q : Place Λ fun i => 𝔉.V (g' i))

def spanned (m : S.Mark) : Submodule 𝔽 (Q.κ → 𝔽) := ⨆ (f : τ → X.A) (_ : Admissible f)
  (_ : ∀ᶠ i in τ.𝒰, f i ∈ X.deg (g' i - g i) ∧ f i ∈ (m.ideal (S.units (τ.N i))).map e.reduce), (ρ.mat l P Q fun i => 𝔉.mat _ _ (f i)).vecMulLinear.range

def colon (b : ℕ) (Z : Submodule 𝔽 (Q.κ → 𝔽)) : Submodule 𝔽 (P.κ → 𝔽) := (ρ.mat l P P fun _ => 1).vecMulLinear.range ⊓
  ⨅ j, Z.comap (ρ.mat l P Q fun i => 𝔉.mat _ _ (e.reduce (S.axes Qbar (S.units (τ.N i)) j) ^ b)).vecMulLinear

structure IsMark [Norm 𝔽] [Neumann 𝔽] (m : S.Mark) (Z : Submodule 𝔽 (Q.κ → 𝔽)) : Prop where
  le : spanned ρ l P Q m ≤ Z
  realDimLeOfFinrankLe {r : ℝ} : (∀ᶠ i in τ.𝒰, Module.finrank Qbar (ordinary 𝔉 m (τ.N i) (g' i)) ≤ r * τ.N i ^ card Λ) → rdim 𝔽 Z ≤ r

end Arakelov.Transfer
