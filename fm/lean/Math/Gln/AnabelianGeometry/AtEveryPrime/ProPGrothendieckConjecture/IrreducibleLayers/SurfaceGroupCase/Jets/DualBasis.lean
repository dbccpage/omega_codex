import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.DualBasis
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasisExpansion
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Trace
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Unipotence


noncomputable section

namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Polynomial PadicInt ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p}

theorem iterated_difference_eq_zero_of_layer_atEveryPrime {N : Subgroup X.Q} (nN : N.Normal) {L : ℕ} (ly : IsDifferenceNilpotentLayerAtEveryPrime N L) (c : ℕ) : ∀ h : X.Q → ZMod p, (∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ N) → IteratedDifference₂ l h = 0) →
    ∀ m : List X.Q, m.length = c * L → IteratedDifference₂ m h = 0 := by
  induction c with
  | zero => intro h K m a; rw [show h = 0 from K [] rfl (by simp), B.iteratedDifference_zero₅]
  | succ c i =>
    intro h K m a
    rw [← m.take_append_drop L, B.dl_append]
    refine ly _ (fun y q n => ?_) _ (by simp [a, add_mul])
    have := i ((fun v => h (v * q)) - h) (fun l u v => by
      rw [B.iteratedDifference_sub₅, B.iteratedDifference_mul_right₃]
      funext y
      simpa [IteratedDifference₂] using congrFun (K (y * q * y⁻¹ :: l) (by simp [u]) (by simpa [nN.conj_mem q n y] using v)) y) (m.drop L) (by simp [a, add_mul])
    rw [B.iteratedDifference_sub₅, B.iteratedDifference_mul_right₃] at this
    exact sub_eq_zero.1 (congrFun this y)

theorem bd_up_atEveryPrime {N : Subgroup X.Q} (nN : N.Normal) {L c : ℕ} (ly : IsDifferenceNilpotentLayerAtEveryPrime N L) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {x : ι → X.Q}
    (tf : TransformsByAtEveryPrime ρ φ) (pl : ∀ v, SurfaceGroupOuterActions.IsKilledByAugmentationPowerAtEveryPrime N c (cbAtEveryPrime φ v)) (hx : ∀ i j, φ i (x j) = if i = j then 1 else 0) (b : ∀ i q, ‖φ i q‖ ≤ 1) : C.Up ρ (c * L) := by
  refine ⟨fun s i j => by simpa [hx] using (congrArg norm ((tf.2 j).2 s (x i))).ge.trans (b j _), fun l n i j => ?_⟩
  have key (l : List X.E) : ∀ k, l.length + k = c * L → ∃ f : X.Q → ℤ_[p], Continuous f ∧ (∀ q, (f q : ℚ_[p]) = ∑ i, (l.map fun s => ρ s - 1).prod i j * φ i q) ∧
      ∀ m : List X.Q, m.length = k → IteratedDifference₂ m (toZMod ∘ f) = 0 := by
    induction l with
    | nil =>
      intro k n
      let f : X.Q → ℤ_[p] := fun q => ⟨φ j q, b j q⟩
      let u := (algebraMap ℚ_[p] ℂ_[p]).comp (Coe.ringHom (p := p))
      refine ⟨f, (tf.2 j).1.subtype_mk _, fun q => by simp [f, one_apply], fun m a => iterated_difference_eq_zero_of_layer_atEveryPrime nN ly c _ (fun l r s => funext fun y => ?_) m (by simpa [a] using n)⟩
      have := congrFun ((pl (Pi.single j 1)).2 l r s) y
      rw [show cbAtEveryPrime φ (Pi.single j 1) = u.toAddMonoidHom ∘ f by funext q; simp [cbAtEveryPrime, Pi.single_apply, Algebra.smul_def, u, f]; rfl, bd_map] at this
      refine (bd_map (toZMod (p := p)).toAddMonoidHom f l y).trans ?_
      rw [show IteratedDifference₂ l f y = 0 from Subtype.ext (show Coe.ringHom _ = 0 by simpa [u] using this)]
      simp
    | cons s l ih =>
      intro k n
      obtain ⟨f, c, v, K⟩ := ih (k + 1) (by simp at n; omega)
      refine ⟨f ∘ X.κ s⁻¹ - f, (c.comp (continuous_action_map_atEveryPrime _)).sub c, fun q => ?_, fun m a => ?_⟩
      · rw [List.map_cons, List.prod_cons, sub_mul, one_mul]
        simp only [Pi.sub_apply, Function.comp, PadicInt.coe_sub, v, (tf.2 _).2, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, mul_left_comm]
      · rw [← iteratedDifference_comp_action_sub_eq_zero_atEveryPrime s⁻¹ k _ (isLocallyConstant_toZMod₃.comp_continuous c) K m a]
        congr 1
        exact funext fun y => map_sub _ _ _
  obtain ⟨f, -, v, K⟩ := key l 0 n
  have := toZMod_eq_zero_iff_norm_lt_one.1 (congrFun (K [] rfl) (x i))
  rw [PadicInt.norm_def, v] at this
  simpa [hx] using this

theorem bd_bas_atEveryPrime {N : Subgroup X.Q} (st : IsOpenActionStableSubgroupAtEveryPrime N) (c : ℕ) : ∃ (d : ℕ) (ρ : _) (φ : Fin d → _) (x : Fin d → X.Q), TransformsByAtEveryPrime ρ φ ∧ (∀ i j, φ i (x j) = if i = j then 1 else 0) ∧ (∀ i q, ‖φ i q‖ ≤ 1) ∧
    (∀ f, SurfaceGroupOuterActions.IsKilledByAugmentationPowerAtEveryPrime N c f → ∃ v, f = cbAtEveryPrime φ v) ∧ ∀ v, SurfaceGroupOuterActions.IsKilledByAugmentationPowerAtEveryPrime N c (cbAtEveryPrime φ v) := by
  obtain ⟨d, ρ, φ, t, -, h, h'⟩ := ((openImage_an_holds_atEveryPrime p X).2 N c st.1).2.2
  obtain ⟨d', ρ', φ', x, t', sp, hx, b⟩ := basisDualToPoints_holds_atEveryPrime p X (.span _ (Set.range φ)) (.span_of_finite _ (Set.finite_range _)) fun f m => by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
    refine ⟨by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun i _ => (t.2 i).1.const_smul _, fun e => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨ρ e⁻¹ *ᵥ a, funext fun q => ?_⟩⟩
    have := congrArg (· ⬝ᵥ a) (vecMul_of_transformsBy_atEveryPrime t e⁻¹ q)
    simp only [← dotProduct_mulVec, inv_inv] at this
    simpa [dotProduct, mul_comm] using this
  have ch {m n : ℕ} (ψ : Fin m → X.Q → ℚ_[p]) (ψ' : Fin n → X.Q → ℚ_[p]) (e : Submodule.span ℚ_[p] (Set.range ψ) = .span _ (Set.range ψ')) (v) : ∃ w, cbAtEveryPrime ψ v = cbAtEveryPrime ψ' w := by
    choose a e using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (e ▸ Submodule.subset_span ⟨i, rfl⟩ : ψ i ∈ Submodule.span ℚ_[p] (Set.range ψ'))
    refine ⟨fun k => ∑ i, a i k • v i, funext fun q => ?_⟩
    simp only [cbAtEveryPrime, ← e, Finset.sum_apply, Finset.sum_smul, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul, mul_comm]
    exact Finset.sum_comm
  refine ⟨d', ρ', φ', x, t', hx, b, fun f m => ?_, fun v => ?_⟩
  · obtain ⟨v, rfl⟩ := h f m
    exact ch _ _ sp.symm v
  · obtain ⟨w, e⟩ := ch _ _ sp v
    exact e ▸ h' st.2 w

end ProPGrothendieck.IR
