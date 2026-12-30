import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.ProcyclicSubgroups.ProcyclicCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ContinuousAutomorphisms

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.A Filter Topology
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem towerModule_up_key {k : MulAut Y.Q} (pk : C.IsFrattiniTrivial p k) {W : Set Y.Q} (o : IsOpen W) (m : 1 ∈ W) : ∃ a, ∀ j ≥ a, ∀ y, y⁻¹ * (k ^ p ^ j) y ∈ W ∧ y⁻¹ * (k ^ p ^ j)⁻¹ y ∈ W := by
  obtain ⟨N, cr, sub⟩ := C.exists_Cr_subset_of_isOpen Y o m
  have := C.normal_of_Cr cr
  obtain ⟨n, -, tr, pw⟩ := C.exists_pow_trivial_on_level (p := p) (C.Ke_of_Cr cr pk.1)
  obtain ⟨a, rfl⟩ := pw (C.proP_surfaceGroup Y) pk
  have st : ∀ (t : ℕ) y, y⁻¹ * ((k ^ p ^ a) ^ t) y ∈ N := fun t => by
    induction t with
    | zero => intro y; simp
    | succ t ih =>
      intro y
      have := mul_mem (tr y) (ih ((k ^ p ^ a) y))
      rwa [mul_assoc, mul_inv_cancel_left, ← MulAut.mul_apply, ← pow_succ] at this
  refine ⟨a, fun j l y => ?_⟩
  have e : k ^ p ^ j = (k ^ p ^ a) ^ p ^ (j - a) := by rw [← pow_mul, pow_mul_pow_sub p l]
  refine ⟨sub (e ▸ st _ y), sub ?_⟩
  have := inv_mem (st (p ^ (j - a)) ((k ^ p ^ j)⁻¹ y))
  rwa [← e, MulAut.apply_inv_self, mul_inv_rev, inv_inv] at this
theorem exists_continuous_oneParameterGroup {k : MulAut Y.Q} (pk : C.IsFrattiniTrivial p k) : ∃ υ : Multiplicative ℤ_[p] →* MulAut Y.Q, (Continuous fun z : Multiplicative ℤ_[p] × Y.Q => υ z.1 z.2) ∧ υ (.ofAdd 1) = k := by
  have he := endomorphismsEquicontinuous_of_proP (C.proP_surfaceGroup Y) Y.sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have := OpenSubgroupCriterionFirstCase.totallyDisconnectedSpace_units_meM Y
  have : MeasureValuedCocycles.Pf (meM Y.Q)ˣ := {}
  have jt : Continuous fun z : (meM Y.Q)ˣ × Y.Q => meK z.1 z.2 := (continuous_meF_uncurry_of_equicontinuous he).comp ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd)
  have hx : meK (unitOfContinuousMulAut k pk.1 (C.continuous_inv_mulAut_of_t2 pk.1)) = k := MulEquiv.ext fun _ => rfl
  generalize unitOfContinuousMulAut k pk.1 (C.continuous_inv_mulAut_of_t2 pk.1) = x at hx
  have e1 : ∀ n y, meF (x ^ n).1 y = (k ^ n) y := fun n y => by rw [← hx, ← map_pow]; rfl
  have e2 : ∀ n y, meF ((x ^ n)⁻¹).1 y = (k ^ n)⁻¹ y := fun n y => by rw [← hx, ← map_pow, ← map_inv]; rfl
  have tn : ∀ f : ℕ → Y.Q → Y.Q, (∀ W : Set Y.Q, IsOpen W → 1 ∈ W → ∃ a, ∀ j ≥ a, ∀ y, y⁻¹ * f j y ∈ W) → ∀ y, Tendsto (fun j => f j y) atTop (𝓝 y) := fun f h y => by
    have : Tendsto (fun j => y⁻¹ * f j y) atTop (𝓝 1) := (nhds_basis_opens (1 : Y.Q)).tendsto_right_iff.2 fun W w => (h W w.2 w.1).elim fun a q => eventually_atTop.2 ⟨a, fun j l => q j l y⟩
    simpa using (tendsto_const_nhds (x := y)).mul this
  have t1 : Tendsto (fun j => (x ^ p ^ j).1) atTop (𝓝 1) := isEmbedding_meF.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun y => by
    simpa only [Function.comp_def, e1, endomorphism_one_apply] using tn (fun j => ⇑(k ^ p ^ j)) (fun W o m => (towerModule_up_key pk o m).imp fun a q j l y => (q j l y).1) y)
  have t2 : Tendsto (fun j => ((x ^ p ^ j)⁻¹).1) atTop (𝓝 1) := isEmbedding_meF.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun y => by
    simpa only [Function.comp_def, e2, endomorphism_one_apply] using tn (fun j => ⇑(k ^ p ^ j)⁻¹) (fun W o m => (towerModule_up_key pk o m).imp fun a q j l y => (q j l y).2) y)
  have t3 : Tendsto (fun j => x ^ p ^ j) atTop (𝓝 1) := Units.isInducing_embedProduct.tendsto_nhds_iff.2 (t1.prodMk_nhds (MulOpposite.continuous_op.tendsto' _ _ rfl |>.comp t2))
  obtain ⟨c, c1, -⟩ := RestrictedRamification.F.exists_padic_powers_range_eq_closure_zpowers (p := p) (x := x) fun V => (t3.eventually (V.isOpen.mem_nhds (one_mem V))).exists
  exact ⟨meK.comp c.toMonoidHom, jt.comp ((c.continuous_toFun.comp continuous_fst).prodMk continuous_snd), (congrArg meK c1).trans hx⟩
end ProPGrothendieck.SO.A.B
