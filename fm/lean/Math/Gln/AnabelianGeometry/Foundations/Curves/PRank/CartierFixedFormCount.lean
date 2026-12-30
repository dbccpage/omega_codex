import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.Cartier
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FrobeniusSemilinear.FixedVectorBound

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

def restrictStableSubmodule {k M : Type} [Field k] [AddCommGroup M] [Module k M] (C : M →+ M)
    (W : Submodule k M) (hCW : ∀ ω ∈ W, C ω ∈ W) : W →+ W where
  toFun w := ⟨C w, hCW w w.2⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem nonempty_fixed_equiv_restrictStableSubmodule {k M : Type} [Field k] [AddCommGroup M] [Module k M] (C : M →+ M)
    (W : Submodule k M) (hCW : ∀ ω ∈ W, C ω ∈ W) :
    Nonempty ({ω | ω ∈ W ∧ C ω = ω} ≃ {w : W // restrictStableSubmodule C W hCW w = w}) :=
  ⟨{ toFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
     invFun := fun w => ⟨w.1.1, w.1.2, congrArg Subtype.val w.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

theorem injOn_iff_injective_restrictStableSubmodule {k M : Type} [Field k] [AddCommGroup M] [Module k M] (C : M →+ M)
    (W : Submodule k M) (hCW : ∀ ω ∈ W, C ω ∈ W) :
    Set.InjOn C W ↔ Function.Injective (restrictStableSubmodule C W hCW) := by
  constructor
  · intro h a b hab
    exact Subtype.ext (h a.2 b.2 (congrArg Subtype.val hab))
  · intro h x hx y hy hxy
    have := @h ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext hxy)
    exact congrArg Subtype.val this

theorem restrictStableSubmodule_pow_smul (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F]
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C)
    (W : Submodule k (KaehlerDifferential k F)) (hCW : ∀ ω ∈ W, C ω ∈ W) :
    ∀ (c : k) (w : W), restrictStableSubmodule C W hCW (c ^ p • w) = c • restrictStableSubmodule C W hCW w := by
  intro c w
  apply Subtype.ext
  change C ((c ^ p • w : W) : KaehlerDifferential k F) = c • C w
  rw [Submodule.coe_smul, ← algebraMap_smul F (c ^ p), map_pow, hC.semi, algebraMap_smul]

theorem card_cartierFixed_le_and_eq_iff_injOn (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
    [Field F] [Algebra k F] (hp : p.Prime)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C)
    (W : Submodule k (KaehlerDifferential k F)) (hfd : FiniteDimensional k W)
    (hCW : ∀ ω ∈ W, C ω ∈ W) :
    (cFix k F C W).Finite ∧ Nat.card (cFix k F C W) ≤ p ^ Module.finrank k W ∧
      (Nat.card (cFix k F C W) = p ^ Module.finrank k W ↔ Set.InjOn C W) := by
  obtain ⟨hf, hle, hiff⟩ := card_fixed_le_pow_and_eq_iff_injective p hp k _ W rfl (restrictStableSubmodule C W hCW) (restrictStableSubmodule_pow_smul p k F C hC W hCW)
  obtain ⟨T⟩ := nonempty_fixed_equiv_restrictStableSubmodule C W hCW
  have hT : Nat.card (cFix k F C W) = Nat.card {w : W // restrictStableSubmodule C W hCW w = w} := Nat.card_congr T
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ T.symm), hT ▸ hle, ?_⟩
  · rw [hT, hiff, injOn_iff_injective_restrictStableSubmodule]

theorem bFixDim : CartierFixedCardIffInjective := by
  intro p k F _ _ _ _ _ hp _ C hC W _ hfd hCW
  exact (card_cartierFixed_le_and_eq_iff_injOn p k F hp C hC W hfd hCW).2.2

end G
end PadicSections
