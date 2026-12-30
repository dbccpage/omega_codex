import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.Defs
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.RingActions
import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.DeFinettiLimit

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Hall
open GaussianFoundations.TestsBoundedBy (even odd)
open RamanujanBound (len rank SemiLength)
open QuaternionForms (NRing)

attribute [local instance] Abelian.hasFiniteBiproducts

structure Words (K 𝔄 : Type) [OpField K] [NRing 𝔄] where
  const : K →+* 𝔄
  const_smul (g : Laurent.Sym) (a) : const (g • a) = g • const a
  swaps (t : Finset 𝔄) : ∃ I : Finset Site, ∀ (g : Laurent.Sym) (T : Set Site), T.Countable → ↑I ⊆ T → (∀ s ∈ T, g s = s) →
    ∃ θ : 𝔄, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ x ∈ t, θ * x = g • x * θ

variable {K 𝔄 E V : Type} [OpField K] [NRing 𝔄] [AddCommGroup E] [Module ℚ E] {C : Type*} [Category C] [Abelian C] [SemiLength C] {X : C}

def wildOn {Ω : Type*} [Ring Ω] (ρ : 𝔄 →+* Ω) (S : Set Site) : Subring Ω := .centralizer (ρ '' {x | Lies Sᶜ x})

def RightExact (x y : X ⟶ X) : Prop := rank (biprod.desc x y) + rank (y ≫ x) = rank x + rank y

def LeftExact (x y : X ⟶ X) : Prop := rank (biprod.lift x y) + rank (y ≫ x) = rank x + rank y

variable (ρ : 𝔄 →+* End X)

structure IsMixture : Prop where
  symm (g : Laurent.Sym) (x) : rank (act ρ (g • x)) = rank (act ρ x)
  right {x y : 𝔄} : x ⫫ y → RightExact (act ρ x) (act ρ y)
  left {x y : 𝔄} : x ⫫ y → LeftExact (act ρ x) (act ρ y)

structure IsPure : Prop extends IsMixture ρ where
  pos : 0 < len X
  mul {x y : 𝔄} : x ⫫ y → len X * rank (act ρ (x * y)) = rank (act ρ x) * rank (act ρ y)

noncomputable def piece (p : 𝔄 × 𝔄) : X ⟶ cokernel (act ρ p.2) := act ρ p.1 ≫ cokernel.π _

variable (𝔄) in
def fresh : Filter (𝔄 × 𝔄) := ⨅ (S : Set Site) (_ : S.Countable), .principal {p | Lies Sᶜ p}

def JointImageSmall {ι : Type} [Finite ι] (f : ι → 𝔄) (ε : ℝ) : Prop :=
  ∀ᶠ p in fresh 𝔄, rank (biproduct.desc (fun i => act ρ (f i)) ≫ piece ρ p) ≤ ε * rank (piece ρ p)

def mixed {ι : Type} (ω : ι → End X) (g : Laurent.Sym) : FreeRing (𝔄 ⊕ ι) →+* End X := FreeRing.lift (Sum.elim (fun a => ρ (g • a)) ω)

structure IsWild {ι : Type} (Q : Set Site) (ω : ι → End X) : Prop where
  countable : Q.Countable
  mem (i) : ω i ∈ wildOn ρ Q
  symm {g : Laurent.Sym} : (∀ t ∈ Q, g t = t) → ∀ f, rank (mixed ρ ω g f).asHom = rank (mixed ρ ω 1 f).asHom
  exact (f) : ∃ T : Set Site, T.Countable ∧ ∀ x, Lies Tᶜ x → RightExact (act ρ x) (mixed ρ ω 1 f).asHom

def corank {B J : Type} [Ring B] [Fintype J] (ρ : B →+* End X) (e : End X) (c c' : J → End X) (o : B) (A : J → B) : ℝ :=
  rank (e * ρ o).asHom - rank (e * ∑ l, c' l * ρ (A l) * c l).asHom

structure Letter (Y : Pads K E) (W : Words K 𝔄) (S : Set Site) (deg : V → Val E → ℝ) where
  countable : S.Countable
  subset : S ⊆ Set.range odd
  act (v w : V) : Y.Lim → 𝔄
  act_add {v w s t} : s ∈ Y.𝒜 (deg w - deg v) → t ∈ Y.𝒜 (deg w - deg v) → act v w (s + t) = act v w s + act v w t
  act_mul {u v w s t} : s ∈ Y.𝒜 (deg w - deg v) → t ∈ Y.𝒜 (deg v - deg u) → act v w s * act u v t = act u w (s * t)
  act_cst (v a) : act v v (cst Y a) = act v v 1 * W.const (ev a)
  lies {v w s T} : s ∈ Y.𝒜 (deg w - deg v) → Lies T s → Lies (S ∪ even '' T) (act v w s)

namespace Letter

variable {Y : Pads K E} {W : Words K 𝔄} {S : Set Site} {deg : V → Val E → ℝ} (M M' : Letter Y W S deg)

def one (v : V) : 𝔄 := M.act v v 1

def Generates (u v : V) (δ ε : ℝ) : Prop := ∀ σ ∈ Y.𝒜 (deg v - deg u), 1 - δ ≤ ‖σ‖ → ∀ᶠ p in fresh 𝔄,
  rank (Hall.act ρ (M.one v) ≫ piece ρ p) ≤ rank (Hall.act ρ (M.act u v σ) ≫ piece ρ p) + ε * rank (piece ρ p)

def SmallJointImageWith (v w : V) (δ ε : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (f : ι → Y.Lim) (y : Y.Lim), (∀ i, f i ∈ Y.𝒜 (deg w - deg v)) → ‖y‖ ≤ δ →
  (∀ i, y ∣ f i) → JointImageSmall ρ (fun i => M.act v w (f i)) ε

def Acts (u v w : V) (s : Y.Lim) (A : 𝔄) (δ ε : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (α β : ι → Y.Lim) (y : Y.Lim),
  (∀ i, α i ∈ Y.𝒜 (deg v - deg u)) → (∀ i, β i ∈ Y.𝒜 (deg w - deg u)) → ‖y‖ ≤ δ → (∀ i, y ∣ s * α i - β i) →
    JointImageSmall ρ (fun i => A * M.act u v (α i) - M.act u w (β i)) ε

def natural : Subring (𝔄 × 𝔄) := .closure ({b | b.1 = b.2 ∧ Lies Sᶜ b.1} ∪
  {b | ∃ (g : Laurent.Sym) (v w : V), ∃ s ∈ Y.𝒜 (deg w - deg v), (∀ t ∈ S, g t = t) ∧ b = (g • M.act v w s, g • M'.act v w s)})

def Dominates (v : V) : Prop := ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (a : ι → M.natural M') (b : Matrix κ ι (M.natural M')),
  rank (Hall.act ρ (M'.one v) ≫ cokernel.π (solved (ρ.comp ((RingHom.snd 𝔄 𝔄).comp (M.natural M').subtype)) a b)) ≤
    rank (Hall.act ρ (M.one v) ≫ cokernel.π (solved (ρ.comp ((RingHom.fst 𝔄 𝔄).comp (M.natural M').subtype)) a b))

end Letter

end FormsAsCovers.Bound.Field
