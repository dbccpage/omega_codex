import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.GenericDirection

noncomputable section
open Classical MvPolynomial

namespace PadicSections.G.FunctionFieldLanglands.TaylorTranslationMap

variable {k : Type} [Field k] {n : ℕ}

def τ' (zt : Fin n → k) : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (zt i)) (aeval fun i => X i - C (zt i))
    (algHom_ext fun i => by simp) (algHom_ext fun i => by simp)

def Λ (z0 : k) (zt : Fin n → k) : Polynomial (MvPolynomial (Fin n) k) ≃+* MvPolynomial (Fin (n + 1)) k :=
  (Polynomial.mapEquiv (τ' zt).toRingEquiv).trans
    ((Polynomial.taylorEquiv (C z0 : MvPolynomial (Fin n) k)).toRingEquiv.trans
      (finSuccEquiv k n).symm.toRingEquiv)

theorem finSuccEquiv_eq_taylor_map (z0 : k) (zt : Fin n → k) (q : Polynomial (MvPolynomial (Fin n) k)) :
    finSuccEquiv k n (Λ z0 zt q) = Polynomial.taylor (C z0) (q.map (τ' zt).toRingEquiv.toRingHom) := by
  simp [Λ]
  rfl

variable {T : Type} [CommRing T] [Algebra k T]

def π (ψ : MvPolynomial (Fin n) k →ₐ[k] T) (x' : T) (z0 : k) (zt : Fin n → k) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] T :=
  aeval (Fin.cases (x' - algebraMap k T z0) (fun i => ψ (X i) - algebraMap k T (zt i)))

theorem taylor_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) (p : Polynomial R) :
    (Polynomial.taylor r p).map f = Polynomial.taylor (f r) (p.map f) := by
  rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.map_comp]
  simp

theorem π_Λ (ψ : MvPolynomial (Fin n) k →ₐ[k] T) (x' : T) (z0 : k) (zt : Fin n → k)
    (q : Polynomial (MvPolynomial (Fin n) k)) :
    π ψ x' z0 zt (Λ z0 zt q) = (q.map ψ.toRingHom).eval x' := by
  let πr : MvPolynomial (Fin (n + 1)) k →+* T := (π ψ x' z0 zt).toRingHom
  letI : Algebra (MvPolynomial (Fin n) k) T := (πr.comp (rename Fin.succ).toRingHom).toAlgebra
  have h := PadicSections.G.FunctionFieldLanglands.GenericDirectionExistence.eval_map_finSuccEquiv_eq T πr (fun b => rfl) (Λ z0 zt q)
  rw [finSuccEquiv_eq_taylor_map, taylor_map', Polynomial.taylor_eval] at h
  have hX : πr (X 0) = x' - algebraMap k T z0 := by simp [πr, π]
  have hC : algebraMap (MvPolynomial (Fin n) k) T (C z0) = algebraMap k T z0 := by
    show πr (rename Fin.succ (C z0)) = _
    simp [πr, π]
  rw [hX, hC, sub_add_cancel, Polynomial.map_map] at h
  show πr (Λ z0 zt q) = _
  rw [← h]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [RingHom.algebraMap_toAlgebra, πr, π, τ']
  · intro i
    simp [RingHom.algebraMap_toAlgebra, πr, π, τ']

theorem ev_π (ψ : MvPolynomial (Fin n) k →ₐ[k] T) (x' : T) (z0 : k) (zt : Fin n → k)
    (ev : T →ₐ[k] k) (h0 : ev x' = z0) (ht : ∀ i, ev (ψ (X i)) = zt i)
    (a : MvPolynomial (Fin (n + 1)) k) : ev (π ψ x' z0 zt a) = eval 0 a := by
  have : ev.comp (π ψ x' z0 zt) = aeval (0 : Fin (n + 1) → k) := by
    apply algHom_ext
    intro j
    cases j using Fin.cases with
    | zero => simp [π, h0]
    | succ i => simp [π, ht]
  have h2 := congrArg (fun f : MvPolynomial (Fin (n + 1)) k →ₐ[k] k => f a) this
  simpa [MvPolynomial.coe_aeval_eq_eval] using h2

end PadicSections.G.FunctionFieldLanglands.TaylorTranslationMap
