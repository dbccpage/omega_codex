import Gln.GaussianModel.AllRanks.Line.TranslationGroups
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames
import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder

noncomputable section
namespace Maass.Curve
open GaussianFoundations GaussianFoundations.Galois Grand MeasureTheory

variable {k F : Lin} [Tensor k] [Tensor F] {G : HaarGroup} {P A : Type} [MulAction G P] [Points G P] (C : Curve k G P)

structure IsInfinity (I : Frame k G P → ℝ → k.Sub Unit) : Prop where
  le {T} : T ∈ C.frames → ∀ e ≥ 0, I T e ≤ T.K 0
  on {T} : T ∈ C.frames → ∀ e ≥ 0, On T.sites (I T e)
  rk_eq {T} : T ∈ C.frames → ∀ e ≥ 0, rk (I T e) = T.unit * max (T.width - e) 0
  anti {T} : T ∈ C.frames → Antitone (I T)
  move {T} : T ∈ C.frames → ∀ g e, I (T.move g) e = perm g (I T e)
  box {T T'} : T ∈ C.frames → T' ∈ C.frames → Disjoint T.sites T'.sites → ∀ {ψ : Profile G} {a b}, 0 ≤ a → 0 ≤ b → a + b ≤ ψ.mass →
    T.D T' ψ ≤ I T a ⊔ I T' b
  bezout {T T'} : T ∈ C.frames → T' ∈ C.frames → Disjoint T.sites T'.sites → ∀ {ψ φ : Profile G}, (ψ ⊔ φ).mass ≤ T.width →
    T.D T' (ψ ⊓ φ) ⊓ I T' (2 * T.width) ≤ T.D T' ψ ⊔ T.D T' φ

class IsAdditive : Prop where
  comm (g h : G) : g * h = h * g
  bound_eq : C.bound = 0
  rk_D {T T'} : T ∈ C.frames → T' ∈ C.frames → Disjoint T.sites T'.sites → ∀ ψ : Profile G,
    rk (T.D T' ψ) = T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - ψ.mass) 0)
  infinity : ∃ I, C.IsInfinity I

class IsLine [Complete k] [IsRich k] : Prop extends C.IsAdditive where
  dilate {m : ℤ} {e : G ≃ₜ* G} : MeasurePreserving e → (∀ g, e g = g ^ m) → ∀ x : P, ∀ T ∈ C.frames,
    ∃ T' ∈ C.full.frames, T'.width = T.width ∧ ∀ ψ : Profile G, T'.K (ψ.about x) = T.K ((ψ.image e).about x)

@[irreducible] def KernelAtInfinity (T : Frame k G P) (e : ℝ) : k.Sub Unit := Classical.epsilon C.IsInfinity T (max e 0)

class IsAffine [AddCommGroup A] [MulAction G A] [Translates G A] (C : Curve k G A) : Prop where
  plus_mem {T} : T ∈ C.frames → ∀ b, T.plus b ∈ C.frames

namespace Var
variable {C} [Complete k] (v : C.Var)

@[irreducible] def infty : PPoint v.field k := @Classical.epsilon _ ⟨v.val v.pt⟩ fun p =>
  p.Fixes v.const ∧ ∀ T ∈ v.frames, ∀ ψ : Profile G, p (T.K (ψ.about v.pt)) = C.KernelAtInfinity T ψ.mass

def IsInfty (p : PPoint v.field F) : Prop := ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y → p Y = p (v.infty Y)

def IsSum (p q r : PPoint v.field F) : Prop := ∀ (ι : Type) [Finite ι] (X Y Z : k.Sub ι) (c : ℝ), v.field X → v.field Y → v.field Z →
  (∀ g h : G, rk (v.val (g • v.base) X ⊔ v.val (h • v.base) Y ⊔ v.val ((g * h) • v.base) Z) ≤ c) → rk (p X ⊔ q Y ⊔ r Z) ≤ c

def HasAllPoints : Prop := ∀ p : PPoint v.field k, p.Fixes v.const → (∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y → v.const (p Y)) →
  v.IsInfty p ∨ ∃ y, v.Rational y ∧ ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y → p Y = v.val y Y

end Var
end Maass.Curve
