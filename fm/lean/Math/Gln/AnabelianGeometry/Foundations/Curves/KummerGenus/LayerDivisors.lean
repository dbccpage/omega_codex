import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.KummerCharacter
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.HurwitzGeneratorsAndChain

noncomputable section

namespace PadicSections
namespace G

open B

theorem layerConstantsChange_div {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} (E : IntermediateField L (twT k L A l S))
    (f : E) (q : ℕ) :
    letI := (grdOneIota (k₁ := k) E).toAlgebra
    ∀ D : HDiv k E, IsDivOf k E f D →
      (∀ D' : HDiv (KummerCharacterVanishing.cst E) E, IsDivOf _ _ f D' → ∀ V, (q : ℤ) ∣ D' V) →
      ∀ V, (q : ℤ) ∣ D V := by
  letI := (grdOneIota (k₁ := k) E).toAlgebra
  intro D hD hq V
  let e : HPlace k E ≃ HPlace (KummerCharacterVanishing.cst E) E :=
    { toFun := fun W => ⟨W.1, fun c => by
          obtain ⟨c', hc'⟩ := (RingHom.mem_fieldRange).1 c.2
          change (c : E) ∈ W.1
          rw [← hc']
          exact W.2.1 c', W.2.2⟩
      invFun := fun W => ⟨W.1, fun c => by
          have hc : (grdOneIota (k₁ := k) E) c ∈ KummerCharacterVanishing.cst E :=
            (RingHom.mem_fieldRange).2 ⟨c, rfl⟩
          exact W.2.1 ⟨_, hc⟩, W.2.2⟩
      left_inv := fun W => rfl
      right_inv := fun W => rfl }
  have hD' : IsDivOf (KummerCharacterVanishing.cst E) E f (Finsupp.equivMapDomain e D) := by
    intro W t ht
    rw [Finsupp.equivMapDomain_apply]
    exact hD (e.symm W) t ht
  have := hq _ hD' (e V)
  rwa [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at this

end G
end PadicSections
