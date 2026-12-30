import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (K : Type) [Field K] [Algebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] [Algebra K X.Ω] [IsScalarTower ℚ_[p] K X.Ω]
theorem isAlgebraic_iff_mem_constants {x : X.Ω} : IsAlgebraic K x ↔ x ∈ X.ConstantField₃ := by
  rw [← isAlgebraic_padic_iff_mem_Cs]
  exact ⟨fun h => h.restrictScalars _, fun h => h.tower_top K⟩
def constantsRingEquiv : Qb p ≃+* algebraicClosure K X.Ω := RingEquiv.ofBijective (X.c.codRestrict _ fun a => mem_algebraicClosure_iff.2 ((isAlgebraic_iff_mem_constants X K).2 ⟨a, rfl⟩))
  ⟨RingHom.injective _, fun y => ((isAlgebraic_iff_mem_constants X K).1 (mem_algebraicClosure_iff.1 y.2)).imp fun _ h => Subtype.ext h⟩
theorem constantsRingEquiv_coe (a : Qb p) : (constantsRingEquiv X K a : X.Ω) = X.c a := rfl
theorem constantsRingEquiv_symm (y : algebraicClosure K X.Ω) : X.c ((constantsRingEquiv X K).symm y) = y := by rw [← constantsRingEquiv_coe X K, RingEquiv.apply_symm_apply]
theorem cyclotomicCharacter_eq_padicCyclotomicChar_res (s : X.Au) (t : X.Ω ≃+* X.Ω) (h : ∀ z, t z = s z) : cyclotomicCharacter X.Ω p t = padicCyclotomicChar (X.res s) :=
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.Ω).injective
  CurvesBelowTowersStatements.chi_eq p X.c (X.res s).toRingEquiv t fun c => (c_res_eq_apply_c s c).trans (h _).symm
end
theorem h2_action_iff_forall_om_comp_eq_mul {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q) (κ : MulAut Q) (u : ℤ_[p]) :
    ActsOnSecondHomologyBy p (tp a) (tp b) κ u ↔ ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → ProPGrothendieck.om p (κ ∘ a) (κ ∘ b) l m = u * ProPGrothendieck.om p a b l m := by
  constructor
  · intro H l m hl hm
    have f : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → IsHom p ⊤ fun x => (l x).toAdd := fun l hl =>
      ⟨(continuous_toAdd.comp hl).continuousOn, fun x _ y _ => by simp⟩
    exact H _ _ (f l hl) (f m hm)
  · intro H l l' hl hl'
    let f : ∀ l : Q → ℤ_[p], IsHom p ⊤ l → Q →* Multiplicative ℤ_[p] := fun l hl =>
      MonoidHom.mk' (fun x => Multiplicative.ofAdd (l x)) fun x y => by rw [hl.2 x trivial y trivial, ofAdd_add]
    have hc : ∀ l hl, Continuous (f l hl) := fun l hl => continuous_ofAdd.comp (show Continuous l by simpa using hl.1)
    exact H (f l hl) (f l' hl') (hc _ hl) (hc _ hl')
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
theorem conj_iff_eq_action {e : Z.E} {c : Y.Q → Y.Q} : (∀ x, Z.j (c x) = e * Z.j x * e⁻¹) ↔ c = Z.κ e :=
  ⟨fun h => funext fun x => Z.con.2.1 ((h x).trans (Z.inn e x).1.symm), fun h x => h ▸ (Z.inn e x).1⟩
theorem mem_de_iff_forall_mem_iff (W : UnramifiedBaseExtension Z) {V : W.X.ValuationRings} {e : Z.E} : e ∈ W.De V ↔ ∀ y, W.π e y ∈ V ↔ y ∈ V := smul_valuationSubring_eq_iff₂
theorem pr_eq_res_pi (W : UnramifiedBaseExtension Z) (e : Z.E) : Z.pr e = W.X.res (W.π e) := DFunLike.congr_fun W.rng.2.2 e
end
end ProPGrothendieck.SurfaceActionWeightCriterion
