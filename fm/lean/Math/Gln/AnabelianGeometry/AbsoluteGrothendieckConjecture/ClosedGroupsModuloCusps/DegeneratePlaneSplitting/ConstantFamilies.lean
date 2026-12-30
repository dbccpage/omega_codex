import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.RadiiNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.WedgeConnection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates AbsoluteGrothendieck.W71.Ch Matrix
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R : ℕ} {io : ℂ_[p] →+* CC} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}

def firstVariableInclusion : PowerSeries CC →+* PS 1 CC := (substCoordinateAlgHom (m := 1) 0).toRingHom

theorem firstVariableInclusion_eq (f : PowerSeries CC) : firstVariableInclusion f = inV 0 f := substCoordinateAlgHom_eq_inVariable 0 f

theorem firstVariableInclusion_exp (h1 : β 1 = 0) (a : Fin h → ℤ_[p]) : firstVariableInclusion (es (β 0 a)) = br β a := by
  rw [firstVariableInclusion_eq, ← c1_ex_single, br]
  congr 1
  exact funext (Fin.forall_fin_two.2 ⟨by simp, by simp [h1]⟩)

theorem firstVariableInclusion_restriction (h1 : β 1 = 0) (f : padicComplexPowerSeries p h) : firstVariableInclusion (onS io (β 0) f) = onL io β f := by
  have hs : MvPowerSeries.HasSubst fun i : Fin h => es (β 0 (Pi.single i 1)) - 1 :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      show PowerSeries.constantCoeff _ = 0
      rw [map_sub, eigensection_constantCoeff_es, map_one, sub_self]
  have hX : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 0 : PS 1 CC)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  rw [firstVariableInclusion_eq]
  show MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X 0 : PS 1 CC)) (MvPowerSeries.subst _ _) = _
  rw [MvPowerSeries.subst_comp_subst_apply hs hX, onL]
  congr 1
  funext l
  have := firstVariableInclusion_exp h1 (Pi.single l 1)
  rw [br] at this
  rw [← this, ← map_one firstVariableInclusion, ← map_sub, firstVariableInclusion_eq]
  rfl

theorem firstVariableInclusion_mem_holomorphic (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (h1 : β 1 = 0) (hr : ∀ i, 0 < r i) {f : PowerSeries CC}
    (hf : Hol (β 0) f) : firstVariableInclusion f ∈ characterSumSubring₂ (fun i => (hr i).le) hβ ⊤ := by
  obtain ⟨T, g, rfl, hg⟩ := hf _ (hr 0)
  rw [map_sum]
  refine sum_mem fun a ha => ?_
  obtain ⟨K, hK⟩ := (hg a ha).bddAbove_range
  rw [map_mul, firstVariableInclusion_exp h1, firstVariableInclusion_eq]
  exact ⟨K, DLe_bracket_mul (Set.mem_univ a) (CoordinateChange₂.Le_inVariable_of_boundedOnClosedDisc ⟨hg a ha, fun n => hK ⟨n, rfl⟩⟩)⟩

theorem firstVariableInclusion_theta (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (v : Fin R → PowerSeries CC) (i : Fin R) :
    firstVariableInclusion (ThetaConnection T v i) = WeightedEulerOperator ![1, 0] (firstVariableInclusion (v i)) + (T.map firstVariableInclusion *ᵥ fun l => firstVariableInclusion (v l)) i := by
  rw [ThetaConnection, map_add, map_mul, Bd.euler_one_zero_eq_X_mul_pderiv, firstVariableInclusion_eq (v i), pderiv_inVariable, if_pos rfl, firstVariableInclusion_eq, firstVariableInclusion_eq, CoordinateChange₂.inV_X]
  simp [mulVec, dotProduct]

theorem exists_class_representatives_fixing (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (x : CC) : ∃ yy : CC → CC, yy x = x ∧
    (∀ y, Eqv (β 0) y (yy y)) ∧ ∀ y y', Eqv (β 0) (yy y) (yy y') → yy y = yy y' := by
  classical
  have hz := additiveForm_apply_zero hβ 0
  let S : Setoid CC := ⟨Eqv (β 0), fun y => ⟨0, by rw [hz, add_zero]⟩, by
    rintro y _ ⟨a, rfl⟩
    exact ⟨-a, by rw [add_assoc, ← hβ, add_neg_cancel, hz, add_zero]⟩, by
    rintro y _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [hβ, add_assoc]⟩⟩
  let o : Quotient S → CC := fun q => if q = Quotient.mk S x then x else q.out
  have ho : ∀ q, Quotient.mk S (o q) = q := fun q => by
    simp only [o]
    split_ifs with e
    exacts [e.symm, q.out_eq]
  refine ⟨fun y => o (Quotient.mk S y), if_pos rfl, fun y => Quotient.exact (s := S) (ho _).symm, fun y y' e => ?_⟩
  have := Quotient.sound (s := S) e
  rw [ho, ho] at this
  simp only [this]

theorem eigenvector_family_firstVariableInclusion (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (h1 : β 1 = 0) {F : Subfield CC}
    {T T' : Matrix (Fin R) (Fin R) (PowerSeries CC)} {d ρ : Fin R → PowerSeries CC}
    (hg : Grd F (β 0) T d (Submodule.span (PowerSeries CC) {ρ}) T') (η : Fin R → Fin R → Fin R → PowerSeries CC)
    (hη : ∀ k l, (∀ i, Hol (β 0) (η k l i)) ∧ d ⬝ᵥ η k l = 0) (x : CC) :
    ∃ XX : Finset CC, (∀ y ∈ XX, ∀ y' ∈ XX, Eqv (β 0) y y' → y = y') ∧ (∀ y ∈ XX, Eqv (β 0) x y → y = x) ∧
      ∀ r : Fin 2 → ℝ, (∀ i, 0 < r i) → PlaneSplitting.Fam p β r (T.map firstVariableInclusion) (fun i => firstVariableInclusion (d i)) (fun i => firstVariableInclusion (ρ i))
        (fun k l i => firstVariableInclusion (η k l i)) XX := by
  classical
  obtain ⟨-, -, g3, -, -, xs, w, i0, ⟨⟨-, -, he, A1, A2, hA, -, hA2⟩, -⟩, -, d0, d1⟩ := hg
  obtain ⟨yy, y1, y2, y3⟩ := exists_class_representatives_fixing hβ x
  choose a ha using fun i => y2 (xs i)
  refine ⟨Finset.univ.image fun i => yy (xs i), ?_, ?_, fun r hr => ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact y3 _ _
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ e
    rw [← y1] at e
    exact (y3 _ _ e).symm.trans y1
  have hH : ∀ f, Hol (β 0) f → firstVariableInclusion f ∈ characterSumSubring₂ (fun i => (hr i).le) hβ ⊤ := fun f => firstVariableInclusion_mem_holomorphic hβ h1 hr
  set w' : Fin R → Fin R → PowerSeries CC := fun j => if j = i0 then 0 else es (β 0 (a j)) • w j with hw'
  have k1 : ∀ j, (∀ i, firstVariableInclusion (w' j i) ∈ characterSumSubring₂ (fun i => (hr i).le) hβ ⊤) ∧ d ⬝ᵥ w' j = 0 ∧ ∃ c, ∀ i,
      ThetaConnection T (w' j) i - (1 + PowerSeries.C (yy (xs j)) * PowerSeries.X) * w' j i = c * ρ i := fun j => by
    simp only [hw']
    split_ifs with e
    · exact ⟨fun i => by simp, by simp, 0, fun i => by simp [thetaOperator_zero]⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (g3 _ (d1 j e))
    refine ⟨fun i => ?_, by rw [dotProduct_smul, d1 j e, smul_zero], -es (β 0 (a j)) * c, fun i => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, map_mul]
      exact mul_mem (hH _ (eigensection_hol_es _)) (hH _ ((he j).1 i))
    · have e1 := congrFun hc i
      have e2 := (he j).2 i
      rw [thetaOperator_smul₂, eigensection_derivative_es, ha, map_add]
      simp only [ThetaConnection, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at e1 e2 ⊢
      linear_combination es (β 0 (a j)) * (e1 + e2)
  refine ⟨R, fun j i => firstVariableInclusion (w' j i), fun j => yy (xs j), fun j => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
    (k1 j).1, ?_, ?_⟩, fun k l => ⟨fun j => firstVariableInclusion (es (β 0 (-a j)) * (A2 *ᵥ η k l) j), fun j => ?_, ?_⟩⟩
  · simpa [dotProduct] using congrArg firstVariableInclusion (k1 j).2.1
  · obtain ⟨c, hc⟩ := (k1 j).2.2
    have e : ∀ i, WeightedEulerOperator ![1, 0] (firstVariableInclusion (w' j i)) + (T.map firstVariableInclusion *ᵥ fun l => firstVariableInclusion (w' j l)) i -
        (1 + MvPowerSeries.C (yy (xs j)) * MvPowerSeries.X 0) * firstVariableInclusion (w' j i) = firstVariableInclusion c * firstVariableInclusion (ρ i) := fun i => by
      rw [← firstVariableInclusion_theta, ← map_mul, ← hc, map_sub, map_mul, map_add, map_mul, map_one, firstVariableInclusion_eq (PowerSeries.C _),
        firstVariableInclusion_eq PowerSeries.X, inVariable_C, CoordinateChange₂.inV_X]
    funext q
    simp only [wg, e, Pi.zero_apply]
    ring
  · simp only [mulVec, dotProduct, map_mul, map_sum]
    exact mul_mem (hH _ (eigensection_hol_es _)) (sum_mem fun i _ => mul_mem (hH _ (hA j i).2) (hH _ ((hη k l).1 i)))
  · have e1 : (PowerSeries.X : PowerSeries CC) • η k l = ∑ j, (A2 *ᵥ η k l) j • w j := by
      have := congrArg (· *ᵥ η k l) hA2
      simp only [smul_mulVec, one_mulVec, ← mulVec_mulVec] at this
      rw [this]
      funext i
      simp [mulVec, dotProduct, mul_comm]
    have e2 : (A2 *ᵥ η k l) i0 = 0 := by
      have := congrArg (d ⬝ᵥ ·) e1
      simp only [dotProduct_smul, (hη k l).2, smul_zero, dotProduct_sum] at this
      rw [Finset.sum_eq_single i0 (fun j _ e => by rw [d1 j e, smul_zero]) (by simp), d0] at this
      exact (mul_eq_zero.1 this.symm).resolve_right PowerSeries.X_ne_zero
    have e3 : ∀ i, PowerSeries.X * η k l i = ∑ j, es (β 0 (-a j)) * (A2 *ᵥ η k l) j * w' j i := fun i => by
      refine (congrFun e1 i).trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hw']
      split_ifs with e
      · simp [e, e2]
      · have : es (β 0 (-a j)) * es (β 0 (a j)) = 1 := by
          rw [← expSeries_add₅, ← hβ, neg_add_cancel, additiveForm_apply_zero hβ, expSeries_zero₅]
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination -(A2 *ᵥ η k l) j * w j i * this
    have e4 : ((MvPowerSeries.X 0 : PS 1 CC) • fun i => firstVariableInclusion (η k l i)) -
        ∑ j, firstVariableInclusion (es (β 0 (-a j)) * (A2 *ᵥ η k l) j) • (fun i => firstVariableInclusion (w' j i)) = 0 := by
      funext i
      have := congrArg firstVariableInclusion (e3 i)
      rw [map_mul, firstVariableInclusion_eq PowerSeries.X, CoordinateChange₂.inV_X, map_sum] at this
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, this, ← map_mul, Pi.zero_apply, sub_self]
    rw [e4]
    funext q
    simp [wg]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
