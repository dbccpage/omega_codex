import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Defs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA
variable (O : Type) [CommRing O]

structure Scal where
  (Λ κ : Type)
  [i₁ : CommRing Λ] [i₂ : IsCNL Λ] [i₃ : IsDomain Λ] [i₄ : Algebra O Λ] [i₅ : IsLocalHom (algebraMap O Λ)] [i₆ : Field κ] [i₇ : CharZero κ]
  [i₈ : IsAlgClosed κ] [i₉ : Algebra Λ κ] [i₁₀ : FaithfulSMul Λ κ]
namespace Scal
attribute [instance] i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ i₉ i₁₀
variable {O} (E : Scal O) (R : ArtinLocalAlgebra E.κ)
instance algΛ : Algebra E.Λ R := Algebra.compHom _ (algebraMap E.Λ E.κ)
instance algO : Algebra O R := Algebra.compHom _ (algebraMap O E.Λ)
instance : IsScalarTower E.Λ E.κ R := .of_algebraMap_eq' rfl
instance : IsScalarTower O E.Λ R := .of_algebraMap_eq' rfl
variable {E R} in
def res {R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') : R →ₐ[O] R' := (f.restrictScalars E.Λ).restrictScalars O
end Scal
variable {O}

@[ext] structure Tay (E : Scal O) (U : Type) [CommRing U] [Algebra O U] (R : ArtinLocalAlgebra E.κ) where
  f : U →ₐ[O] R
  pt : U →ₐ[O] E.Λ
  res : ∀ a, R.r (f a) = algebraMap _ _ (pt a)
  fin : ∃ M : Submodule E.Λ R, M.FG ∧ ∀ a, f a ∈ M

namespace Tay
variable {E : Scal O} {U U' : Type} [CommRing U] [Algebra O U] [CommRing U'] [Algebra O U'] {R R' : ArtinLocalAlgebra E.κ} (x : Tay E U R)
@[simps] def map (g : R →ₐ[E.κ] R') : Tay E U R' where
  f := (Scal.res g).comp x.f
  pt := x.pt
  res a := by
    have k (r : R →ₐ[E.κ] E.κ) := IsLocalRing.ker_eq_maximalIdeal r.toRingHom fun c => ⟨_, r.commutes c⟩
    have := ((k R.r).trans (k (R'.r.comp g)).symm).le (x := x.f a - algebraMap E.κ R (R.r (x.f a))) (by simp)
    simpa [sub_eq_zero, x.res, Scal.res] using this
  fin := let ⟨M, h, m⟩ := x.fin; ⟨M.map (g.restrictScalars E.Λ).toLinearMap, h.map _, fun a => ⟨_, m a, rfl⟩⟩
@[simps] def comp (g : U' →ₐ[O] U) : Tay E U' R := ⟨x.f.comp g, x.pt.comp g, fun _ => x.res _, x.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩
abbrev ker : Ideal U := RingHom.ker x.f
abbrev prime : Ideal U := RingHom.ker x.pt
abbrev sol {p : ℕ} [Fact p.Prime] {D : Setting p} {J n} (x : Tay E (PlainUniversalRing O D J n) R) : Pl D J n R := (uP O D J n).map x.f
end Tay
end ArtinAllFields.EF.LocalAtP
