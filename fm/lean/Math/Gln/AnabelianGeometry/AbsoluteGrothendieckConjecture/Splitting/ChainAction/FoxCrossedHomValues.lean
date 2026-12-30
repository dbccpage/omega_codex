import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.DualityAxioms

namespace AbsoluteGrothendieck.WeightTowerSplitting.Real
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isCoc_eq_zero_of_dense_generators {G R ι : Type} [Group G] [TopologicalSpace G] [CommRing R] [TopologicalSpace R] [T2Space R]
    {χ : G →* Rˣ} {f : G → R} (hf : ProPSurfaceGroupDuality.IsCoc χ f) {b : ι → G}
    (hb : Dense (Subgroup.closure (Set.range b) : Set G)) (h0 : ∀ r, f (b r) = 0) (y : G) : f y = 0 := by
  have e : f = fun _ => 0 := by
    refine Continuous.ext_on hb hf.1 continuous_const fun y hy => ?_
    have h1 : f 1 = 0 := by
      have e := hf.2 1 1
      simp only [mul_one, map_one, Units.val_one, one_mul] at e
      linear_combination -e
    induction hy using Subgroup.closure_induction with
    | mem x hx => obtain ⟨r, rfl⟩ := hx; exact h0 r
    | one => exact h1
    | mul x y _ _ hx hy => rw [hf.2, hx, hy]; simp
    | inv x _ hx =>
      have e := hf.2 x⁻¹ x
      rw [inv_mul_cancel, h1, hx] at e
      simpa using e.symm
  exact congrFun e y

theorem crossedHom_relG_eq_fox {G R : Type} [Group G] [CommRing R] {χ : G →* Rˣ} {f : G → R}
    (hf : ∀ v w, f (v * w) = f v + χ v * f w) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → G) :
    f (ProPSurfaceGroupDuality.surfaceRelator₄ s) = ProPSurfaceGroupDuality.foxRelatorValue (χ ∘ s) (f ∘ s) := by
  let Φ : G →* ProPSurfaceGroupDuality.TwistedHeisenbergMatrix R := MonoidHom.mk' (fun v => ⟨χ v, f v, 0, 0⟩) fun v w => by
    rw [ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.mul_def]; apply ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.ext <;> simp [hf]
  exact (congrArg ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.a (surfaceRelator_comp_monoidHom Φ s)).symm

theorem re_D_chain {G V R' : Type} [Group G] [TopologicalSpace G] [Group V] [TopologicalSpace V] [CommRing R']
    [TopologicalSpace R'] [T2Space R'] [IsTopologicalRing R'] {h R : ℕ} {pr : G →* V} (hpr : Continuous pr)
    {b : Fin R → G} (hb : Dense (Subgroup.closure (Set.range b) : Set G)) {ψ : V →* (padicIntMvPowerSeries p h)ˣ}
    {D : G → Fin R → padicIntMvPowerSeries p h} (hD : Continuous D) (h1 : ∀ v y, D (v * y) = D v + (ψ (pr v) : padicIntMvPowerSeries p h) • D y)
    (h2 : ∀ r, D (b r) = Pi.single r 1) (θ : padicIntMvPowerSeries p h →+* R') (hθ : Continuous θ) {χ : V →* R'ˣ}
    (hχ : ∀ v, (χ v : R') = θ (ψ v)) {φ : V → R'} (hφ : ProPSurfaceGroupDuality.IsCoc χ φ) (y : G) :
    φ (pr y) = ∑ r, φ (pr (b r)) * θ (D y r) := by
  refine sub_eq_zero.1 (isCoc_eq_zero_of_dense_generators (χ := χ.comp pr) (f := fun y => φ (pr y) - ∑ r, φ (pr (b r)) * θ (D y r))
    ⟨(hφ.1.comp hpr).sub (continuous_finsetSum _ fun r _ =>
      continuous_const.mul (hθ.comp ((continuous_apply r).comp hD))), fun v w => ?_⟩ hb (fun r => ?_) y)
  · simp only [map_mul, hφ.2, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, MonoidHom.comp_apply, hχ,
      mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun r _ => mul_left_comm (φ (pr (b r))) (θ (ψ (pr v))) (θ (D w r))]
    ring
  · simp [h2, Pi.single_apply, apply_ite θ]

section
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group V] [TopologicalSpace V]
  [T2Space V] {h R : ℕ} {pr : G →* V} (hpr : Continuous pr) {ψ : V →* (padicIntMvPowerSeries p h)ˣ}
  {D : G → Fin R → padicIntMvPowerSeries p h} (hD : Continuous D) (h1 : ∀ v y, D (v * y) = D v + (ψ (pr v) : padicIntMvPowerSeries p h) • D y)
include hpr hD h1

theorem re_D_comm (K : Subgroup G) (hK : ∀ v ∈ K, pr v = 1) {c : G}
    (hc : c ∈ (⁅K, K⁆ : Subgroup G).topologicalClosure) : pr c = 1 ∧ D c = 0 := by
  have ha : ∀ v y, pr v = 1 → D (v * y) = D v + D y := fun v y hv => by rw [h1, hv]; simp
  have h0 : D 1 = 0 := by simpa using ha 1 1 (map_one _)
  have hi : ∀ v, pr v = 1 → D v⁻¹ = -D v := fun v hv => by
    have := ha v v⁻¹ hv
    rw [mul_inv_cancel, h0] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  let S : Subgroup G :=
    { carrier := {y | pr y = 1 ∧ D y = 0}
      one_mem' := ⟨map_one _, h0⟩
      mul_mem' := fun {x y} hx hy => ⟨by rw [map_mul, hx.1, hy.1, mul_one], by rw [ha _ _ hx.1, hx.2, hy.2, add_zero]⟩
      inv_mem' := fun {x} hx => ⟨by rw [map_inv, hx.1, inv_one], by rw [hi _ hx.1, hx.2, neg_zero]⟩ }
  have hS : IsClosed (S : Set G) := (isClosed_eq hpr continuous_const).inter (isClosed_eq hD continuous_const)
  refine Subgroup.topologicalClosure_minimal _ (t := S) (Subgroup.commutator_le.2 fun x hx y hy => ?_) hS hc
  have hx1 := hK x hx
  have hy1 := hK y hy
  refine ⟨by simp [commutatorElement_def, hx1, hy1], ?_⟩
  rw [commutatorElement_def, ha _ _ (by simp [hx1, hy1]), ha _ _ (by simp [hx1, hy1]), ha _ _ hx1, hi _ hx1, hi _ hy1]
  abel

theorem re_D_pow (e : Multiplicative ℤ_[p] →* G) (he : Continuous e) (h0 : pr (e (Multiplicative.ofAdd 1)) = 1)
    (t : ℤ_[p]) : D (e (Multiplicative.ofAdd t)) =
      (MvPowerSeries.C t : padicIntMvPowerSeries p h) • D (e (Multiplicative.ofAdd 1)) := by
  have e1 : (fun t : ℤ_[p] => D (e (Multiplicative.ofAdd t))) =
      fun t => (MvPowerSeries.C t : padicIntMvPowerSeries p h) • D (e (Multiplicative.ofAdd 1)) := by
    refine Continuous.ext_on (PadicInt.denseRange_natCast (p := p)) (hD.comp (he.comp continuous_ofAdd))
      (continuous_pi fun r => MvPowerSeries.WithPiTopology.continuous_C.mul continuous_const) ?_
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simpa using h1 1 1
    | succ n ih =>
      simp only at ih ⊢
      rw [Nat.cast_succ, add_comm, ofAdd_add, map_mul, h1, h0, ih, map_add, add_smul]
      simp
  exact congrFun e1 t
end

end
end AbsoluteGrothendieck.WeightTowerSplitting.Real
