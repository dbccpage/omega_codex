import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.RootBound

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}

def plU (Ch : BigradedPolynomial p n) (w : Fin g → Fin n → ℂ_[p]) (a : Fin g → ℂ_[p]) (l : Fin n → ℂ_[p]) :
    Polynomial (MvPolynomial (Fin g) ℂ_[p]) :=
  MvPolynomial.aeval (Sum.elim (fun j => Polynomial.C (linearSystemPolynomials w j)) fun j =>
    Polynomial.X * Polynomial.C (MvPolynomial.C (∑ k, a k * w k j)) - Polynomial.C (MvPolynomial.C (l j))) Ch

theorem pencilPolynomial_eval (Ch : BigradedPolynomial p n) (w : Fin g → Fin n → ℂ_[p]) (a : Fin g → ℂ_[p]) (l : Fin n → ℂ_[p])
    {A : Type} [CommRing A] [Algebra ℂ_[p] A] (x : Fin g → A) (s : A) :
    ((plU Ch w a l).map (MvPolynomial.aeval x).toRingHom).eval s =
      MvPolynomial.aeval (Sum.elim (fun i => ∑ k, x k * algebraMap ℂ_[p] A (w k i)) fun j =>
        s * algebraMap ℂ_[p] A (∑ k, a k * w k j) - algebraMap ℂ_[p] A (l j)) Ch := by
  set ψ : Polynomial (MvPolynomial (Fin g) ℂ_[p]) →ₐ[ℂ_[p]] A :=
    ((Polynomial.aeval s).restrictScalars ℂ_[p]).comp (Polynomial.mapAlgHom (MvPolynomial.aeval x)) with hψ
  have h1 : ((plU Ch w a l).map (MvPolynomial.aeval x).toRingHom).eval s = ψ (plU Ch w a l) := by
    rw [hψ, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]
    rfl
  rw [h1]
  unfold plU
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f Ch) (funext fun z => ?_)
  cases z with
  | inl i =>
    simp only [Sum.elim_inl, hψ, AlgHom.comp_apply, Polynomial.coe_mapAlgHom, Polynomial.map_C,
      AlgHom.restrictScalars_apply, Polynomial.aeval_C]
    exact aeval_linearSystemPolynomials w x i
  | inr j =>
    simp only [Sum.elim_inr, hψ, AlgHom.comp_apply, Polynomial.coe_mapAlgHom, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, AlgHom.restrictScalars_apply, map_sub, map_mul,
      Polynomial.aeval_X, Polynomial.aeval_C, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
    rfl

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
