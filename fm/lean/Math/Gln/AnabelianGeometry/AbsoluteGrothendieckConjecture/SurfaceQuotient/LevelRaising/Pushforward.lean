import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Grading
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.JointContinuity

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem up_ext {j h : ℕ} (f g : padicIntMvPowerSeries p j →+* padicIntMvPowerSeries p h) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ a : Fin j → ℤ_[p], f (th p a) = g (th p a)) : f = g := by
  have hC : ∀ a : ℤ_[p], f (C a) = g (C a) := by
    intro a
    have hcf : Continuous fun a : ℤ_[p] => f (C a) :=
      hf.comp (MvPowerSeries.WithPiTopology.continuous_C (σ := Fin j) (R := ℤ_[p]))
    have hcg : Continuous fun a : ℤ_[p] => g (C a) :=
      hg.comp (MvPowerSeries.WithPiTopology.continuous_C (σ := Fin j) (R := ℤ_[p]))
    refine congrFun (PadicInt.denseRange_natCast.equalizer hcf hcg (funext fun n => ?_)) a
    simp [map_natCast]
  have hX : ∀ i : Fin j, f (X i) = g (X i) := by
    intro i
    have e : th p (Pi.single i (1 : ℤ_[p])) = (1 + X i : padicIntMvPowerSeries p j) := DeterminantFactorization.IntegralLogarithm₃.grp_single (p := p) i
    have := hfg (Pi.single i 1)
    rw [e, map_add, map_add, map_one, map_one] at this
    exact add_left_cancel this
  have hP : ∀ q : MvPolynomial (Fin j) ℤ_[p], f (q : padicIntMvPowerSeries p j) = g (q : padicIntMvPowerSeries p j) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C]; exact hC a
    | add q r hq hr => rw [MvPolynomial.coe_add, map_add, map_add, hq, hr]
    | mul_X q i hq => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hq, hX]
  have := (MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries (R := ℤ_[p]) (σ := Fin j)).equalizer
    hf hg (funext fun q => hP q)
  exact RingHom.ext fun x => congrFun this x

def up_push {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) : padicIntMvPowerSeries p j →+* padicIntMvPowerSeries p h :=
  (substAlgHom (DeterminantFactorization.IntegralLogarithm₃.push_hasSubst (p := p) y)).toRingHom

theorem up_push_apply {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    up_push p y f = DeterminantFactorization.push p y f := by
  show substAlgHom (DeterminantFactorization.IntegralLogarithm₃.push_hasSubst (p := p) y) f = _
  rw [coe_substAlgHom]
  rfl

theorem up_push_cont {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) : Continuous (up_push p y) := by
  refine continuous_pi fun I => ?_
  have := (DeterminantFactorization.IntegralLogarithm₃.jointContinuity_subst_prod_holds (p := p) (padicIntMvPowerSeries p j) Set.univ j h).1 (fun _ => y) id
    (fun _ _ => continuousOn_const)
    (fun I => (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] I).continuousOn) I
  rw [continuousOn_univ] at this
  refine this.congr fun x => ?_
  simp only [id, up_push_apply]
  rfl

theorem up_push_th {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (z : Fin j → ℤ_[p]) :
    up_push p y (th p z) = th p (Matrix.vecMul z y) := by
  rw [up_push_apply]
  exact DeterminantFactorization.IntegralLogarithm₃.push_grp (p := p) y z

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
