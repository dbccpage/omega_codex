import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

namespace PadicSections
namespace G

noncomputable section
open PadicSections.B PadicSections.O

variable (k F : Type) [Field k] [Field F] [Algebra k F]

def holo : Submodule k (KaehlerDifferential k F) := BoundedPoleForms k F 0

def cFix (C : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (W : Submodule k (KaehlerDifferential k F)) : Set (KaehlerDifferential k F) :=
  {ω | ω ∈ W ∧ C ω = ω}

def picTors (n : ℕ) : Set (PicardZero k F) := {x | n • x = 0}

variable {k F}

def rhZ (l : ℕ) (i : ℤ) : ℤ := (2 * i + l) / (2 * l)

theorem rhZ_zero (l : ℕ) : rhZ l 0 = 0 := by
  unfold rhZ
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; simp
  · simp only [mul_zero, zero_add]
    exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)

def divisorMapRh (l : ℕ) (D : HDiv k F) : HDiv k F := D.mapRange (rhZ l) (rhZ_zero l)

def Ord (l : ℕ) (BB Df : HDiv k F) : Prop :=
  ∀ j : ℤ, ¬ (l : ℤ) ∣ j → LSp (BB + divisorMapRh l (j • Df)) = ⊥

def FormDivIs (ω : KaehlerDifferential k F) (Z : HDiv k F) : Prop :=
  ∀ E : HDiv k F, FormIn E ω ↔ 0 ≤ Z + E

structure KummerCyclicCover (l : ℕ) (E : Type) [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] where
  y : E
  f : F
  pow : y ^ l = algebraMap F E f
  gen : Algebra.adjoin F {y} = ⊤
  deg : Module.finrank F E = l

def KummerCyclicCover.newForms {l : ℕ} {E : Type} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (c : KummerCyclicCover (k := k) (F := F) l E) :
    Submodule k (KaehlerDifferential k E) :=
  Submodule.span k {ω | ∃ j : ℕ, 0 < j ∧ j < l ∧ ∃ η : KaehlerDifferential k F,
    ω = c.y ^ j • pull E η}

def KummerCyclicCover.newHolo {l : ℕ} {E : Type} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (c : KummerCyclicCover (k := k) (F := F) l E) :
    Submodule k (KaehlerDifferential k E) :=
  holo k E ⊓ c.newForms

end

end G
end PadicSections
