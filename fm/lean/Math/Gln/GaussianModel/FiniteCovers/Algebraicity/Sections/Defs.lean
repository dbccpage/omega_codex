import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Basic
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Real NeutralBundleDegrees
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [Terms W K] (Q : Surface K)

def squash (S : Finset ℕ) (R β : ℝ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (v : ℕ × G) : GaussianFoundations.Flag (W.Sub Unit) :=
  ((β : ℝ) • GaussianFoundations.Flag.shift (clip (C v) (-R) R) (if v.1 ∈ S then -R else 0))

def lam (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (B : Strip G) : GaussianFoundations.Flag (W.Sub Unit) := GaussianFoundations.Flag.shift (translateAverage C (exp B.lo) B.σ) 1

def rho (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (t : ℝ) : ℝ := GaussianFoundations.rk ((av C) (t - 1))

namespace Surface

structure Frame (S : Finset ℕ) (p p' : ℕ) (c : ℝ) : Prop where
  good : ∀ q ∈ S, Q.Good q
  fst : Q.Good p
  snd : Q.Good p'
  fst_notMem : p ∉ S
  snd_notMem : p' ∉ S
  ne : p ≠ p'
  le : 1 + log p + log p' + ∑ q ∈ S, log q ≤ c

structure Small (S : Finset ℕ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : Prop extends MarkedAt K.Split Q.Good S C where
  neutral (v) : Neutral (C v)
  range : ∃ b : ℝ, 0 ≤ b ∧ S.card * b ≤ 1 / 4 ∧ ∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const 0))

structure Thin (B : Strip G) : Prop extends B.Ok where
  lt : B.lo < B.hi
  pos : 0 < B.h
  le_half : B.h ≤ 1 / 2

def slack (c : ℝ) (B : Strip G) : ℝ := Q.cost * (B.hi - B.lo + B.h * log (2 / (B.hi - B.lo))) + B.h * c

def base (S : Finset ℕ) (p p' : ℕ) (v : ℕ × G) : GaussianFoundations.Flag (W.Sub Unit) :=
  if v.1 ∈ S then Q.curve v else if v.1 = p ∨ v.1 = p' then Q.ord v.1 else 0

abbrev horizontalVanishing (p : ℕ) (a : ℝ) : W.Sub Unit := left ((Q.ord p) a)

abbrev stripVanishing (B : Strip G) : W.Sub Unit := left (Q.ker B)

structure Spans (S : Finset ℕ) (p p' : ℕ) (c : ℝ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (U : GaussianFoundations.Flag (W.Sub Unit)) : Prop where
  inCap : U ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const 1)
  neutral : Neutral U
  made (D : CompleteSublattice (W.Sub Unit)) : (∀ X, extendedHeight X = 0 → left X ∈ D) →
    (∀ v t, right ((C v) t) ∈ D) → ∀ t, U t ∈ D
  obeys {t : ℝ} (v) : 0 < t → U t ≤ (GaussianFoundations.Flag.map (Q.base S p p' v) left + GaussianFoundations.Flag.map (C v) right) 0
  le_step {t : ℝ} (a a' : ℝ) : 0 < t → U t ⊓ Q.horizontalVanishing p' a' ⊓ Q.horizontalVanishing p a ≤ U (a + a')
  gap_ker {t a' : ℝ} {B : Strip G} : Thin B → 0 ≤ a' → a' + B.mass ≤ max t (3 / 4) →
    GaussianFoundations.exc (U t ⊓ Q.horizontalVanishing p' a') (Q.stripVanishing B) = B.mass * rho C t
  gap_ord {t a b a' : ℝ} : 0 ≤ a → a ≤ b → 0 ≤ a' → a' + b ≤ max t (3 / 4) →
    GaussianFoundations.exc (U t ⊓ Q.horizontalVanishing p' a' ⊓ Q.horizontalVanishing p a) (Q.horizontalVanishing p b) = (b - a) * rho C t
  near {B : Strip G} : Thin B →
    dist₁ (GaussianFoundations.Flag.ind (Q.stripVanishing B) ⊔ U) (GaussianFoundations.Flag.ind (Q.stripVanishing B) ⊔ GaussianFoundations.Flag.map (lam C B) right) ≤ 2 * (B.mass * Q.slack c B)

structure HasSpans : Prop where
  exists_spans {S p p' c} {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} : Q.Frame S p p' c → Q.Small S C → ∃ U, Q.Spans S p p' c C U
  layers {S p p' c U U'} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {η : ℝ} : Q.Frame S p p' c → Q.Small S C → Q.Small S C' →
    Q.Spans S p p' c C U → Q.Spans S p p' c C' U' → 0 < η → (∀ σ, Q.Agree (p, 1) C C' σ η) →
    ∃ δ > 0, ∀ a b, 0 ≤ a → a < b → b ≤ a + δ → b ≤ 3 / 4 →
      dist₁ (U ⊓ GaussianFoundations.Flag.ind (Q.horizontalVanishing p a) ⊔ GaussianFoundations.Flag.ind (Q.horizontalVanishing p b)) (U' ⊓ GaussianFoundations.Flag.ind (Q.horizontalVanishing p a) ⊔ GaussianFoundations.Flag.ind (Q.horizontalVanishing p b)) ≤ 3 * (b - a) * η

end Surface
end FiniteCoverTheory.DivisibilityMarkings.Av
