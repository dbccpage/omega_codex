import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Basic

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K Ψ F V R N : Type} [OpField K] [OpField Ψ] [OpField F] [Consts K Ψ] [Ring R] [AddCommGroup N] [Module R N]

def onEven (g : 𝔖) : 𝔖 := TestsBoundedBy.halves.permCongr (g.sumCongr 1)

@[simp] theorem onEven_even (g : 𝔖) (t) : onEven g (even t) = even (g t) := by simp [onEven, even]
@[simp] theorem onEven_odd (g : 𝔖) (t) : onEven g (odd t) = odd t := by simp [onEven, odd]

def times (φ : Ψ →+* Module.End R N) (L : Set Ψ) (Z : Submodule R N) : Submodule R N := ⨆ x ∈ L, Z.map (φ x)

def word (G : Gauge R) (φ : Ψ →+* Module.End R N) (A : Subring Ψ) (Z : Submodule R N) : Submodule R N := G.closure (times φ A Z)

variable (K Ψ) in
structure Degrees where
  sec : ℕ → Set Ψ
  const (c a) : emb K Ψ a ∈ sec c
  mul {a b x y} : x ∈ sec a → y ∈ sec b → x * y ∈ sec (a + b)
  copy (g : 𝔖) {c x} : x ∈ sec c → g • x ∈ sec c

namespace Degrees

variable (B : Degrees K Ψ)

def IsTame (L : Set Ψ) : Prop := ∀ e > (1 : ENNReal), ∃ c, ∀ ⦃R N : Type⦄ [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (φ : Ψ →+* Module.End R N) (Z),
  G (times φ L Z) ⊥ ≤ e * G (times φ (B.sec c) Z) ⊥

structure IsRing (S : Set Site) (A : Subring Ψ) : Prop where
  countable : S.Countable
  subset : S ⊆ range odd
  lies ⦃x⦄ : x ∈ A → Lies (S ∪ range even) x
  copy (g : 𝔖) ⦃x⦄ : x ∈ A → onEven g • x ∈ A
  tame : B.IsTame A

structure Frame [Fintype V] (sec : V → V → AddSubgroup F) where
  S : Set Site
  ring : Subring Ψ
  isRing : B.IsRing S ring
  const (a : K) : ev (emb K Ψ a) ∈ ring
  act (v w : V) : F →+ Ψ
  mem {v w s} : s ∈ sec v w → act v w s ∈ ring
  mul {u v s} (w t) : s ∈ sec u v → act v w t * act u v s = act u w (t * s)
  orth {v v'} (u w s t) : v ≠ v' → act v w t * act u v' s = 0
  sum_one : ∑ v, act v v 1 = 1
  copy (g : 𝔖) {v w s} : s ∈ sec v w → act v w (g • s) = onEven g • act v w s

end Degrees

end FormsAsCovers.Summit.Far
