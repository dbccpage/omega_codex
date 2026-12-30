import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.HomogeneousScaling

open MvPolynomial

namespace PadicSections
namespace G

variable {k : Type} [Field k]

noncomputable def restrictToSpanPlane (p0 q : Fin 3 → k) :
    MvPolynomial (Option (Fin 3)) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval (fun o => Option.elim o 0 (fun i => C (p0 i) * X 0 + C (q i) * X 1))

theorem restrictToSpanPlane_eval (p0 q : Fin 3 → k) (f : MvPolynomial (Option (Fin 3)) k) (w : Fin 2 → k) :
    eval w (restrictToSpanPlane p0 q f) =
      eval (fun o => Option.elim o 0 (fun i => w 0 * p0 i + w 1 * q i)) f := by
  unfold restrictToSpanPlane
  rw [mvPolynomial_eval_aeval]
  refine congrArg (fun x => eval x f) ?_
  funext o
  cases o <;> simp [mul_comm]

noncomputable def lineSubstitution (p0 q : Fin 3 → k) : Fin 3 ⊕ Fin 3 → MvPolynomial (Option (Fin 3)) k :=
  Sum.elim (fun i => C (p0 i) + X none * C (q i)) (fun i => X (some i))

theorem lineSubstitution_eval (p0 q : Fin 3 → k) (f : MvPolynomial (Fin 3 ⊕ Fin 3) k)
    (v : Option (Fin 3) → k) :
    eval v (aeval (lineSubstitution p0 q) f) =
      eval (Sum.elim (p0 + v none • q) (fun i => v (some i))) f := by
  rw [mvPolynomial_eval_aeval]
  refine congrArg (fun x => eval x f) ?_
  funext j
  cases j <;> simp [lineSubstitution, mul_comm]

theorem rename_eval (D : MvPolynomial (Fin 3) k) (v : Option (Fin 3) → k) :
    eval v (rename some D) = eval (fun i => v (some i)) D := by
  rw [eval_rename]; rfl

end G
end PadicSections
