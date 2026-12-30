import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.BaseEmbedding

noncomputable section

namespace PadicSections
namespace G
namespace FrobSigA

open Polynomial

variable (p : ℕ) [Fact p.Prime]

def fsT : Type := AlgebraicClosure (fsK p)

instance fsT_field : Field (fsT p) := inferInstanceAs (Field (AlgebraicClosure (fsK p)))

instance fsT_ac : IsAlgClosed (fsT p) := inferInstanceAs (IsAlgClosed (AlgebraicClosure (fsK p)))

theorem fs_main : ∃ σ : HE.RatFuncZModGaloisGroup p, ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, σ c = c ^ p := by
  let i1 : Algebra (RatFunc (primeFieldAlgebraicClosure p)) (fsC p) := (fsι p).toAlgebra
  let i2 : Algebra (fsK p) (RatFunc (primeFieldAlgebraicClosure p)) := (fsm p).toAlgebra
  let i3 : Algebra (RatFunc (primeFieldAlgebraicClosure p)) (fsT p) :=
    RingHom.toAlgebra (by exact (fsψ p : RatFunc (primeFieldAlgebraicClosure p) →+* fsC p))
  let j2 : SMul (fsK p) (RatFunc (primeFieldAlgebraicClosure p)) := i2.toSMul
  let j1 : SMul (RatFunc (primeFieldAlgebraicClosure p)) (fsC p) := i1.toSMul
  have : IsScalarTower (fsK p) (RatFunc (primeFieldAlgebraicClosure p)) (fsC p) :=
    IsScalarTower.of_algebraMap_eq (R := fsK p) (S := RatFunc (primeFieldAlgebraicClosure p)) (A := fsC p)
      (fun x => (RingHom.congr_fun (fs_ιm p) x).symm)
  have : Algebra.IsAlgebraic (RatFunc (primeFieldAlgebraicClosure p)) (fsC p) := Algebra.IsAlgebraic.tower_top (K := fsK p) (RatFunc (primeFieldAlgebraicClosure p))
  let L : fsC p →ₐ[RatFunc (primeFieldAlgebraicClosure p)] fsT p := IsAlgClosed.lift
  have hL : ∀ r, (L (fsι p r) : fsC p) = fsψ p r := fun r => L.commutes r
  let s0 : fsC p →+* fsC p := L.toRingHom
  have hs0 : ∀ a : fsK p, s0 (algebraMap (fsK p) (fsC p) a) = algebraMap (fsK p) (fsC p) a := by
    intro a
    have h1 := RingHom.congr_fun (fs_ιm p) a
    have h2 := RingHom.congr_fun (fs_ψm p) a
    simp only [RingHom.comp_apply] at h1 h2
    calc s0 (algebraMap (fsK p) (fsC p) a) = s0 (fsι p (fsm p a)) := by rw [h1]
      _ = fsψ p (fsm p a) := hL _
      _ = algebraMap (fsK p) (fsC p) a := h2
  let s1 : fsC p →ₐ[fsK p] fsC p := { s0 with commutes' := hs0 }
  have hb : Function.Bijective s1 := Algebra.IsAlgebraic.algHom_bijective s1
  refine ⟨AlgEquiv.ofBijective s1 hb, ?_⟩
  rintro c ⟨n, hn, hc⟩
  have hck : c ∈ primeFieldAlgebraicClosure p := by
    rw [mem_algebraicClosure_iff]
    refine ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega)
      (Fact.out : p.Prime).one_lt, ?_⟩
    simp [hc]
  have hcι : fsι p (algebraMap _ _ (C (⟨c, hck⟩ : primeFieldAlgebraicClosure p))) = c := by
    rw [fsι_alg]
    simp [fsι0]
  have key : (L (fsι p (algebraMap _ _ (C (⟨c, hck⟩ : primeFieldAlgebraicClosure p)))) : fsC p) = c ^ p := by
    rw [hL, fsψ_alg]
    simp [fsψ0, fsι0, frobenius_def]
    rfl
  rw [hcι] at key
  exact key

end FrobSigA
end G
end PadicSections

end
