import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
noncomputable section
namespace ArtinAllFields.EF.Op.BoundedChains
open Ch _root_.ArtinAllFields.Cx Filter Topology
open Sh.Par (blockParabolicSubgroup₃ bl)
variable {p N N' : ℕ} [Fact p.Prime] {K R W W₀ Y : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W₀] [Module R W₀]
  (X : Side p K) (P : Subgroup (GA K N)) (n M : ℕ)

def Bdd (Ψ : OrdinaryCoefficientSystem N K R W) : Submodule R Ψ.Ch := .span R {x | ∃ s, ∃ f ∈ Ψ.sub s, Ψ.of s f = x ∧ ∀ u ∈ cong M K N, part (wild p K) u = u →
  (∀ a, f (u * a) = f a) ∧ ∀ j ∈ s, (X.emb j.g)⁻¹ * u * X.emb j.g ∈ cong p K N}

variable (p)

def IsWildOfLevelInFrame (g u : GA K N) : Prop := part (wild p K) u = u ∧ g⁻¹ * u * g ∈ cong M K N

def stab (B : Sh.Blk N N' K) : Subgroup (GA K N) := .comap (part (wild p K))
  { carrier := {b | b ∈ blockParabolicSubgroup₃ B ∧ ∃ g ∈ cong 1 K N', ∀ v, (Lc.evG v g).val = bl B v (Lc.evG v b).val}
    one_mem' := ⟨one_mem _, 1, one_mem _, by simp⟩
    mul_mem' := fun ⟨a, g, m, e⟩ ⟨a', g', m', e'⟩ => ⟨mul_mem a a', _, mul_mem m m', fun v => by simp only [map_mul, Units.val_mul, Sh.Par.blockPart_mul (a v) (a' v), e, e']⟩
    inv_mem' := fun {b} ⟨a, g, m, e⟩ => ⟨inv_mem a, _, inv_mem m, fun v => by
      rw [map_inv]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [e, ← Sh.Par.blockPart_mul (a v) (inv_mem a v), map_inv, Units.mul_inv, Sh.Par.blockPart_one]⟩ }

def IsUniformlyLeftSmooth (f : GA K N → Y) : Prop := ∀ᶠ g in 𝓝 1, ∀ a, f (g * a) = f a
def Cpt (f : GA K N → W) : Prop := ∃ C, IsCompact C ∧ ∀ a, f a ≠ 0 → ∃ x ∈ C, ∃ b ∈ P, a = x * b
def Cell (φ : GA K N → Y) : Prop := IsLocallyConstant φ ∧ ∀ b ∈ P, ∀ a, φ (a * b) = φ a

structure IsCut (𝒮 : Submodule R (GA K N → W)) (e : W →ₗ[R] W₀) : Prop where
  left : ∀ g, ∀ f ∈ 𝒮, (fun a => f (g * a)) ∈ 𝒮
  smooth : ∀ f ∈ 𝒮, IsUniformlyLeftSmooth f
  inj : ∀ f ∈ 𝒮, (∀ a, e (f a) = 0) → f = 0
  cut : ∀ φ : GA K N → ℤ, Cell P φ → ∀ f ∈ 𝒮, ∃ f' ∈ 𝒮, ∀ a, e (f' a) = φ a • e (f a)
  supp : ∀ f ∈ 𝒮, Cpt P fun a => e (f a)
  lev : ∀ b ∈ P, ∀ h ∈ P, IsWildOfLevelInFrame p n b h → ∀ f ∈ 𝒮, ∀ a, e (f (a * h)) = e (f a)

variable {p}

structure IsRet (Ψ : OrdinaryCoefficientSystem N K R W) (H : ℕ → Module.End R Ψ.Ch) : Prop where
  deg : ∀ m, Deg 1 (H m)
  mem : ∀ x, ∀ᶠ m in atTop, x - d (H m x) - H m (d x) ∈ Bdd X M Ψ
  step : ∀ x, ∀ᶠ m in atTop, H (m + 1) x - H m x ∈ Bdd X M Ψ

end ArtinAllFields.EF.Op.BoundedChains
