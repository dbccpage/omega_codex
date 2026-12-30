import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.ContinuousAutomorphismTrace

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup O) (L : LayerMatrixData p O)
theorem sa_inv {K : Type} [Field K] {r : ℕ} {g : GL (Fin r) K} (h : SquareMatrixCondition g.1) : SquareMatrixCondition (g⁻¹).1 := by
  obtain ⟨s, e⟩ := h
  have := g.inv_mul
  rw [e, mul_smul_comm, mul_one] at this
  by_cases o : s = 0
  · exact ⟨0, by rw [← mul_one (g⁻¹).1, ← this, o, zero_smul, mul_zero, zero_smul]⟩
  · exact ⟨s⁻¹, by rw [← this, inv_smul_smul₀ o]⟩
include c
theorem jm (k) : ∃ J t δ, IsSurfaceCohomologyMatrix L.x L.χ (rt c k) J t δ := by
  choose α a1 a2 using (fx c L.uv).1
  have cc := WithPiTopology.continuous_constantCoeff (σ := Fin L.h ⊕ Fin L.h) ℤ_[p]
  have c1 : ∀ y, constantCoeff (L.χ y) = 1 := IR.kl_one (fx c L.uv).1 _ fun i => constantCoeff_X i
  have c0 : (of fun i => α (rt c k (L.x i))).map constantCoeff = 1 := by
    ext i j
    obtain ⟨z, m, e⟩ := ((fx c L.uv).2.1 _ _ cc (Pi.single j 1)).1 (by simp [mu])
    have e1 : z (rt c k (L.x i)) = z (L.x i) := (character_eq_iff_forall_hom_eq c L.uv _ _).1.1 (character_rt_eq c L.uv k _) (MonoidHom.mk' (fun y => .ofAdd (z y)) fun y z => by simp [(IR.mem_Zc_iff_continuous_cocycle.1 m).2, c1]) (continuous_ofAdd.comp (IR.mem_Zc_iff_continuous_cocycle.1 m).1)
    have e2 : ∀ i, z (L.x i) = (Pi.single j 1 : _ → ℤ_[p]) i := congrFun e
    rw [a1 _ _ _ cc z m] at e1
    simpa [e2, Pi.single_apply, one_apply] using e1
  obtain ⟨m, m1, m2⟩ := IR.exists_symplecticForm_mulVec_eq_mul (zero_lt_two.trans_le L.uv.2.1.1) _ c0 fun w hw => by
    obtain ⟨z, m, rfl⟩ := (zw c L.uv w).1 hw
    exact (zw c L.uv _).2 ⟨_, comp_rt_mem_zc c L.uv k (ev := .id _) m, funext fun i => a1 _ _ (.id _) continuous_id z m⟩
  obtain ⟨n, e⟩ := (isUnit_iff_constantCoeff.2 (m1 ▸ isUnit_one)).exists_right_inv
  exact ⟨_, _, n * _, fun _ => a1 _, c0, m, m1, m2, rfl, by rw [← mul_assoc, e, one_mul]⟩
theorem small_layer_rep_sub_one (k) : MatrixEntryCondition L.Φ.R ((L.ρ k).1 - 1) := fun i j => by
  obtain ⟨J, -, -, j1, j2, -⟩ := jm c L k⁻¹
  rw [← inv_inv k, L.mat k⁻¹ (fun i => rt c k⁻¹ (L.x i)) J fun i => ⟨rfl, j1 i⟩, ← L.Φ.bas.1, ← Matrix.sub_mul, show L.Φ.π * J.map (ge p _) - L.Φ.π = L.Φ.π * (J.map (ge p _) - 1) by rw [Matrix.mul_sub, Matrix.mul_one], mul_apply]
  refine L.Φ.R.valuation.map_sum_lt one_ne_zero fun a _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right' ((L.Φ.R.valuation_le_one_iff _).2 (L.Φ.int.1 a j))).trans_lt ?_
  rw [mul_apply]
  refine L.Φ.R.valuation.map_sum_lt one_ne_zero fun b _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_left' ((L.Φ.R.valuation_le_one_iff _).2 (L.Φ.int.2.1 i b))).trans_lt ?_
  rw [← Matrix.map_one (ge p _) (map_zero _) (map_one _), ← Matrix.map_sub _ (map_sub _), map_apply, valuation_lt_one_iff_constantCoeff_eq_zero, Matrix.sub_apply, map_sub, sub_eq_zero]
  exact (congrFun₂ j2 b a).trans (by simp [one_apply, apply_ite])
theorem cocycle_eq_scalar_mul (k) (h : SquareMatrixCondition (L.ρ k⁻¹).1) : ∃ s : SurfacePowerSeriesRing p L.h, constantCoeff s = 1 ∧ ∀ ev : SurfacePowerSeriesRing p L.h →+* ℂ_[p], Continuous ev → ∀ z ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp L.χ), ∀ y y' : O, y' = k.1 y → ev (L.χ y) = 1 → z y' = ev s * z y := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨J, -, -, j1, c0, -⟩ := jm c L k
  have h2 := L.uv.2.1.1
  obtain ⟨s, rfl, w⟩ := IR.scalar_integral_and_specializes h2 gi s J fun w o => by
    obtain ⟨z, m, rfl⟩ := (zw c L.uv w).1 o
    have a := act c L k m
    obtain ⟨t, e⟩ := (L.Φ.bas.2.2 _).1 (mu_cocycle_eq_zero c L.uv m)
    obtain ⟨t', e'⟩ := (L.Φ.bas.2.2 _).1 (mu_cocycle_eq_zero c L.uv (comp_rt_mem_zc c L.uv k (ev := .id _) m))
    rw [hs, smul_mulVec, one_mulVec, pc, pc] at a
    rw [← a, mulVec_smul, eq_sub_of_add_eq e.symm] at e'
    refine ⟨t' - s * t, fun i => ?_⟩
    have := congrFun e' i
    rw [show (J *ᵥ (z ∘ L.x)) i = z (rt c k (L.x i)) from (j1 i _ (.id _) continuous_id z m).symm]
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination -this
  have s1 : constantCoeff s = 1 := by
    have := small_layer_rep_sub_one c L k⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩
    rwa [hs, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, ← map_one (ge p _), ← map_sub, valuation_lt_one_iff_constantCoeff_eq_zero, map_sub, map_one, sub_eq_zero] at this
  choose α a1 a2 using (fx c L.uv).1
  refine ⟨s, s1, fun e ce z m y y' e1 e2 => ?_⟩
  obtain rfl : y' = rt c k y := Subtype.ext e1
  have v : ∀ i, z (rt c k (L.x i)) = (J.map e *ᵥ (z ∘ L.x)) i := fun i => j1 i _ e ce z m
  have v1 : z (rt c k y) - e s * z y = ∑ i, e (α y i) * (z (rt c k (L.x i)) - e s * z (L.x i)) := by
    rw [show z (rt c k y) = _ from a1 y _ e ce (z ∘ rt c k) (comp_rt_mem_zc c L.uv k m), a1 y _ e ce z m]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm, Function.comp]
  rw [← sub_eq_zero, v1]
  by_cases n : ∀ i, e (X i) = 0
  · obtain rfl : e = (zC p).comp constantCoeff := IR.continuous_eval_mvPowerSeries_ext ce (IR.continuous_padicInt_to_padicComplex₂.comp (WithPiTopology.continuous_constantCoeff _)) fun i => by simp [n]
    rw [RingHom.coe_comp, ← Matrix.map_map, c0, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at v
    simp [v, s1]
  · obtain ⟨j, n⟩ := not_forall.1 n
    have := w _ e _ (((fx c L.uv).2.1 _ e ce _).2 ⟨z, m, rfl⟩) j
    simp only [← v, Function.comp] at this
    refine (mul_eq_zero.1 ?_).resolve_left n
    simp only [Finset.mul_sum, mul_left_comm (e (X j)), this]
    simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, a2, map_sub, e2, map_one, sub_self, zero_mul]
omit c in
theorem cocycle_commutator₂ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : O →* R} {z} (m : z ∈ ContinuousTwistedCocycles ψ) (a b : O) : ψ (a * b * a⁻¹ * b⁻¹) = 1 ∧ z (a * b * a⁻¹ * b⁻¹) = (ψ a - 1) * z b - (ψ b - 1) * z a := by
  have e : ψ (a * b * a⁻¹ * b⁻¹) = 1 := by rw [map_mul, map_mul, map_mul, mul_right_comm (ψ a), ← map_mul, mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]
  have k := (IR.mem_Zc_iff_continuous_cocycle.1 m).2 (a * b * a⁻¹ * b⁻¹) b
  rw [inv_mul_cancel_right, IR.twistedCocycle_conj₂ m, e] at k
  exact ⟨e, by linear_combination -k⟩
omit c in
theorem comp_mem_cocycles_eval {ev : SurfacePowerSeriesRing p L.h →+* ℂ_[p]} (ce : Continuous ev) {z} (m : z ∈ ContinuousTwistedCocycles L.χ) : ev ∘ z ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp L.χ) :=
  IR.mem_Zc_iff_continuous_cocycle.2 ⟨ce.comp (IR.mem_Zc_iff_continuous_cocycle.1 m).1, fun u v => by simp [(IR.mem_Zc_iff_continuous_cocycle.1 m).2]⟩
omit c in
theorem mulVec_eq_of_minors_eq {v w : _ → LayerCoefficientField p L.h} (o) (e : ∀ b, ge p _ (X o) * v b - ge p _ (X b) * v o = ge p _ (X o) * w b - ge p _ (X b) * w o) : L.Φ.π *ᵥ v = L.Φ.π *ᵥ w := by
  have x0 := gn (xn (p := p) o)
  rw [show v = w + ((v o - w o) / ge p _ (X o)) • (ge p _ ∘ X) from funext fun b => mul_left_cancel₀ x0 (by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ x0]
    linear_combination e b), mulVec_add, mulVec_smul, L.Φ.bas.2.1, smul_zero, add_zero]
theorem squareMatrixCondition_of_isScalarOnTwistedCohomology (k : HomologyTrivialAutomorphisms p O) (h : IsScalarOnTwistedCohomology p O k.1) : SquareMatrixCondition (L.ρ k⁻¹).1 := by
  have h2 := L.uv.2.1.1
  let o : Fin L.h ⊕ Fin L.h := .inl ⟨0, by omega⟩
  obtain ⟨w, b0, m1, e0⟩ := IR.exists_orthogonal_minor_eq_sq h2 (X : _ → SurfacePowerSeriesRing p L.h) o
  obtain ⟨z0, m0, rfl⟩ := (zw c L.uv w).1 m1
  have D : ∀ z ∈ ContinuousTwistedCocycles L.χ, ∀ a b, z (L.x a * L.x b * (L.x a)⁻¹ * (L.x b)⁻¹) = X a * z (L.x b) - X b * z (L.x a) := fun z m a b => by simp only [(cocycle_commutator₂ m _ _).2, L.uv.2.2.2, add_sub_cancel_left]
  obtain ⟨y0, hy⟩ : ∃ y, y = L.x o * L.x b0 * (L.x o)⁻¹ * (L.x b0)⁻¹ := ⟨_, rfl⟩
  have n0 : ge p _ (z0 y0) ≠ 0 := gn (by rw [hy, D z0 m0]; exact e0.trans_ne (pow_ne_zero _ (xn o)))
  refine ⟨ge p _ (z0 (rt c k y0)) / ge p _ (z0 y0), matrix_eq_of_mulVec_pc_eq c L.uv L.Φ (.refl _) fun z m => (act c L k m).trans ?_⟩
  rw [smul_mulVec, one_mulVec]
  refine (mulVec_eq_of_minors_eq L o fun b => mul_left_cancel₀ n0 ?_).trans (mulVec_smul _ _ _)
  have : z0 y0 * z (rt c k (L.x o * L.x b * (L.x o)⁻¹ * (L.x b)⁻¹)) = z0 (rt c k y0) * z (L.x o * L.x b * (L.x o)⁻¹ * (L.x b)⁻¹) := sub_eq_zero.1 (IR.eq_zero_of_finiteOrderPoint_vanishing fun e t => by
    obtain ⟨s, hs⟩ := h (e.toMonoidHom.comp L.χ) (t.1.comp L.uv.2.2.1)
    have a := hs _ (comp_mem_cocycles_eval L t.1 m) _ (rt c k _) rfl (cocycle_commutator₂ (comp_mem_cocycles_eval L t.1 m) (L.x o) (L.x b)).1
    have a' := hs _ (comp_mem_cocycles_eval L t.1 m0) _ (rt c k y0) rfl (hy ▸ (cocycle_commutator₂ (comp_mem_cocycles_eval L t.1 m) _ _).1)
    simp only [Function.comp_apply] at a a'
    rw [map_sub, map_mul e, map_mul e, a, a']; ring)
  rw [D z m, show z (rt c k _) = _ from D _ (comp_rt_mem_zc c L.uv k (ev := .id _) m) o b] at this
  have := congrArg (ge p _) this
  simp only [map_mul, map_sub, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [this]
  field_simp
omit c L in
theorem _root_.ProPGrothendieck.PowerSeriesLayers.layerMatrixScalarCriterion_holds : LayerMatrixScalarCriterion := fun p _ Y O L c k => ⟨small_layer_rep_sub_one c L k, ⟨fun h ψ cψ => by
  obtain ⟨s, -, hs⟩ := cocycle_eq_scalar_mul c L k (map_inv L.ρ k ▸ sa_inv h)
  obtain ⟨e, ce, rfl⟩ := (fx c L.uv).2.2.1 ψ cψ
  exact ⟨e s, hs e ce⟩, fun h => by simpa only [map_inv, inv_inv] using sa_inv (squareMatrixCondition_of_isScalarOnTwistedCohomology c L k h)⟩, fun h => cocycle_eq_scalar_mul c L k (squareMatrixCondition_of_isScalarOnTwistedCohomology c L k h)⟩
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
