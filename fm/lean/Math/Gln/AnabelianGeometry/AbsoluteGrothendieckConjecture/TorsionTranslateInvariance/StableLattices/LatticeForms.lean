import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h1 h2 : ℕ}

def formPullback (q : (Fin h1 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h2 → ℤ_[p])) (c : Fin h2 → ℂ_[p]) : Fin h1 → ℂ_[p] :=
  fun i => form c (q (Pi.single i 1))

theorem form_add_left₂ (c c' : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form (c + c') a = form c a + form c' a := by
  simp [form, mul_add, Finset.sum_add_distrib]

theorem form_smul_left₂ (t : ℂ_[p]) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form (t • c) a = t * form c a := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem form_zero_left₂ (a : Fin h → ℤ_[p]) : form (0 : Fin h → ℂ_[p]) a = 0 := by simp [form]

theorem form_sum_left₂ {ι : Type} (s : Finset ι) (c : ι → Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (∑ i ∈ s, c i) a = ∑ i ∈ s, form (c i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form_zero_left₂]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, form_add_left₂, ih]

theorem form_single₂ (c : Fin h → ℂ_[p]) (i : Fin h) : form c (Pi.single i 1) = c i := by
  simp [form, Pi.single_apply]

theorem form_ext₂ (c c' : Fin h → ℂ_[p]) (hc : ∀ a, form c a = form c' a) : c = c' :=
  funext fun i => by rw [← form_single₂ c i, hc, form_single₂]

theorem latticeForm_add_right (c : Fin h → ℂ_[p]) (a a' : Fin h → ℤ_[p]) : form c (a + a') = form c a + form c a' := by
  simp [form, add_mul, Finset.sum_add_distrib]

theorem form_smul_right₂ (c : Fin h → ℂ_[p]) (t : ℤ_[p]) (a : Fin h → ℤ_[p]) :
    form c (t • a) = GaussFieldAbelConverse.zc p t * form c a := by
  simp only [form, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem form_sum_right {ι : Type} (s : Finset ι) (c : Fin h → ℂ_[p]) (a : ι → Fin h → ℤ_[p]) :
    form c (∑ i ∈ s, a i) = ∑ i ∈ s, form c (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, latticeForm_add_right, ih]

theorem formPullback_form (q : (Fin h1 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h2 → ℤ_[p])) (c : Fin h2 → ℂ_[p])
    (a : Fin h1 → ℤ_[p]) : form (formPullback q c) a = form c (q a) := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin h1 → ℤ_[p]) := by
    funext j; simp [Pi.single_apply]
  conv_rhs => rw [ha, map_sum]
  rw [form_sum_right]
  simp only [map_smul, form_smul_right₂]
  rfl

theorem formPullback_add₂ (q : (Fin h1 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h2 → ℤ_[p])) (c c' : Fin h2 → ℂ_[p]) :
    formPullback q (c + c') = formPullback q c + formPullback q c' := by
  funext i; simp [formPullback, form_add_left₂]

theorem formPullback_smul₂ (q : (Fin h1 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h2 → ℤ_[p])) (t : ℂ_[p]) (c : Fin h2 → ℂ_[p]) :
    formPullback q (t • c) = t • formPullback q c := by
  funext i; simp [formPullback, form_smul_left₂]

def formPullbackLin (q : (Fin h1 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h2 → ℤ_[p])) :
    (Fin h2 → ℂ_[p]) →ₗ[ℂ_[p]] (Fin h1 → ℂ_[p]) where
  toFun := formPullback q
  map_add' := formPullback_add₂ q
  map_smul' := formPullback_smul₂ q

theorem formPullback_comp₂ {h3 : ℕ} (q1 : (Fin h1 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h2 → ℤ_[p]))
    (q2 : (Fin h2 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h3 → ℤ_[p])) (c : Fin h3 → ℂ_[p]) :
    formPullback q1 (formPullback q2 c) = formPullback (q2.comp q1) c :=
  form_ext₂ _ _ fun a => by simp only [formPullback_form, LinearMap.comp_apply]

theorem formPullback_id₂ (c : Fin h → ℂ_[p]) : formPullback (LinearMap.id) c = c :=
  form_ext₂ _ _ fun a => by simp only [formPullback_form, LinearMap.id_apply]

end
end AbsoluteGrothendieck.W72.Sex
