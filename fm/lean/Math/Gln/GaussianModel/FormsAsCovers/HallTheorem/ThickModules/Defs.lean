import Gln.GaussianModel.FormsAsCovers.HallTheorem.Defs
import Gln.GaussianModel.AllRanks.Variety.Defs

noncomputable section

namespace FormsAsCovers.Hall

open CategoryTheory GaussianFoundations.Laurent Grand Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K R E V : Type} [OpField K] [OpField R] [AddCommGroup E] [Module ℚ E]

def cst (X : Pads K E) : K →+* X.Lim := (UltraPower.diag late).toRingHom.comp (emb K X.F).toRingHom

structure SecMod (X : Pads K E) (j : K →ₒ R) (S : Set GaussianFoundations.Site) (deg : V → Val E → ℝ) where
  countable : S.Countable
  subset : S ⊆ Set.range odd
  act (v w : V) : X.Lim → R
  act_add {v w s t} : s ∈ X.𝒜 (deg w - deg v) → t ∈ X.𝒜 (deg w - deg v) → act v w (s + t) = act v w s + act v w t
  act_mul {u v w s t} : s ∈ X.𝒜 (deg w - deg v) → t ∈ X.𝒜 (deg v - deg u) → act v w s * act u v t = act u w (s * t)
  act_cst (v a) : act v v (cst X a) = act v v 1 * ev (j a)
  lies {v w s T} : s ∈ X.𝒜 (deg w - deg v) → Lies T s → Lies (S ∪ even '' T) (act v w s)

namespace SecMod

variable {X : Pads K E} {j : K →ₒ R} {S : Set GaussianFoundations.Site} {deg : V → Val E → ℝ} (M M' : SecMod X j S deg)

def one (v : V) : R := M.act v v 1

def ThickAt (v : V) : Prop := ∀ ε > 0, ∃ u, ∃ t > (0 : ℝ), t • X.H ≤ deg v - deg u ∧
  ∀ σ ∈ X.𝒜 (deg v - deg u), IsUnit σ → ‖M.one v‖ ≤ ‖M.act u v σ‖ + ε

def SmallJointImageWith (v w : V) (δ ε : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (f : ι → X.Lim) (y : X.Lim), (∀ i, f i ∈ X.𝒜 (deg w - deg v)) →
  ‖y‖ ≤ δ → (∀ i, y ∣ f i) → ∃ z : R, ‖z‖ ≤ ε ∧ ∀ i, z ∣ M.act v w (f i)

def HasSmallImages : Prop := ∀ v w, ∀ ε > 0, ∃ δ > 0, M.SmallJointImageWith v w δ ε

structure IsHom {C : Type*} [Category C] [Preadditive C] {Y : C} (ρ : R →+* End Y) (φ : V → End Y) : Prop where
  wild (v) : ActsOn ρ ρ S (φ v)
  comm {v w s} : s ∈ X.𝒜 (deg w - deg v) → φ w * ρ (M.act v w s) = ρ (M'.act v w s) * φ v

def Generates (u v : V) (δ ε : ℝ) : Prop := ∀ σ ∈ X.𝒜 (deg v - deg u), 1 - δ ≤ ‖σ‖ → ‖M.one v‖ ≤ ‖M.act u v σ‖ + ε

def Acts (u v w : V) (s : X.Lim) (A : R) (δ ε : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (α β : ι → X.Lim) (y : X.Lim),
  (∀ i, α i ∈ X.𝒜 (deg v - deg u)) → (∀ i, β i ∈ X.𝒜 (deg w - deg u)) → ‖y‖ ≤ δ → (∀ i, y ∣ s * α i - β i) →
    ∃ z : R, ‖z‖ ≤ ε ∧ ∀ i, z ∣ A * M.act u v (α i) - M.act u w (β i)

end SecMod

end FormsAsCovers.Hall
