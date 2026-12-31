import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod

noncomputable section
namespace ProPGrothendieck.IR.J2
section
variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W] [AddCommGroup W'] [Module K W']
theorem eq_int [IsAlgClosed K] (A : Module.End K W) (h : ∀ z, A.HasEigenvalue z → ∃ k : ℤ, z = k) (j : ℕ) : ∃ k : ℤ, LinearMap.trace K W (A ^ j) = k := by
  obtain rfl | o := j.eq_zero_or_pos
  · exact ⟨Module.finrank K W, by simp⟩
  rw [LinearMap.trace_eq_matrix_trace K (Module.finBasis K W), Matrix.trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
  refine (multiset_sum_mem (S := (Int.castRingHom K).range) _ fun z m => ?_).imp fun _ => Eq.symm
  obtain ⟨w, a, rfl⟩ := (spectrum.map_pow_of_pos A o).le (Module.End.hasEigenvalue_iff_mem_spectrum.1 ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (Polynomial.isRoot_of_mem_roots m)))
  obtain ⟨k, rfl⟩ := h w (Module.End.hasEigenvalue_iff_mem_spectrum.2 a)
  exact pow_mem (intCast_mem _ k) j
theorem eq_sl (σ : K ≃+* K) (g : W ≃+ W') (s : ∀ c w, g (c • w) = σ c • g w) (A : Module.End K W) (A' : Module.End K W') (h : ∀ w, A' (g w) = g (A w)) :
    LinearMap.trace K W' A' = σ (LinearMap.trace K W A) := by
  let b := Module.finBasis K W
  let E : W' ≃ₗ[K] (Fin (Module.finrank K W) → K) := { (g.symm.trans b.equivFun.toAddEquiv).trans (AddEquiv.piCongrRight fun _ => σ.toAddEquiv) with
    map_smul' := σ.surjective.forall.2 fun c => g.surjective.forall.2 fun w => funext fun i => by
      change σ (b.repr (g.symm _) i) = σ c * σ (b.repr (g.symm _) i)
      rw [← s, g.symm_apply_apply, g.symm_apply_apply, map_smul, ← map_mul]; rfl }
  have e : ∀ w i, (Module.Basis.ofEquivFun E).repr (g w) i = σ (b.repr w i) := fun w i => congrArg (fun v => σ (b.repr v i)) (g.symm_apply_apply w)
  have f : ∀ i, Module.Basis.ofEquivFun E i = g (b i) := fun i => (Module.Basis.ofEquivFun E).repr.injective (Finsupp.ext fun k => by
    rw [e, Module.Basis.repr_self, b.repr_self, Finsupp.single_apply, apply_ite σ, map_one, map_zero])
  rw [LinearMap.trace_eq_matrix_trace K b, LinearMap.trace_eq_matrix_trace K (Module.Basis.ofEquivFun E), Matrix.trace, Matrix.trace, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, f, h, e]
end
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.IR.J2.InertiaTripod p} {V : Subgroup Y.T}
theorem mem_subgroupCharacterCocycles_iff {ψ F : Y.T → ℂ_[p]} : F ∈ ProPGrothendieck.IR.J2.SubgroupCharacterCocycles V ψ ↔ Continuous F ∧ F 1 = 0 ∧ ∀ v ∈ V, ∀ y, F (v * y) = F v + ψ v * F y := ⟨fun m => by
  induction m using Submodule.span_induction with
  | mem _ m => exact m
  | zero => exact ⟨continuous_zero, rfl, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, by simp [a.2.1, b.2.1], fun v m y => by simp only [Pi.add_apply, a.2.2 v m, b.2.2 v m]; ring⟩
  | smul c _ _ a => exact ⟨a.1.const_smul c, by simp [a.2.1], fun v m y => by simp only [Pi.smul_apply, a.2.2 v m, smul_eq_mul]; ring⟩, fun m => Submodule.subset_span m⟩
theorem exists_layer_additive_subgroupCharacterCocycles {ψ} (o : IsOpen (V : Set Y.T)) (c : AbsoluteGrothendieck.ScaledProcyclicMoments.IsChr p V ψ) : ∃ N, ∀ F ∈ ProPGrothendieck.IR.J2.SubgroupCharacterCocycles V ψ, ProPGrothendieck.IR.J2.Zn N F := by
  obtain ⟨N, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.inter (ψ.isLocallyConstant.isOpen_fiber 1)) ⟨one_mem V, c.2.1⟩
  exact ⟨N, fun F m => have a := mem_subgroupCharacterCocycles_iff.1 m; ⟨a.1, a.2.1, fun n i y => by rw [a.2.2 n (h i).1, show ψ n = 1 from (h i).2, one_mul]⟩⟩
def eqS : Y.H →* RingAut ℂ_[p] := (MulSemiringAction.toRingAut _ ℂ_[p]).comp ((AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p).subtype.comp Y.H.subtype)
theorem eq_mv {ψ ψ' F : Y.T → ℂ_[p]} (e : Y.H) (k : ∀ y ∈ V, Y.τ e⁻¹ y ∈ V) (h : ∀ y, ψ' y = eqS e (ψ (Y.τ e⁻¹ y))) (m : F ∈ ProPGrothendieck.IR.J2.SubgroupCharacterCocycles V ψ) : (fun y => eqS e (F (Y.τ e⁻¹ y))) ∈ ProPGrothendieck.IR.J2.SubgroupCharacterCocycles V ψ' :=
  have a := mem_subgroupCharacterCocycles_iff.1 m
  mem_subgroupCharacterCocycles_iff.2 ⟨(AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.galoisExtendCompletion_continuous e.1.1).comp (a.1.comp (Y.ct.1.comp (Continuous.prodMk_right e⁻¹))), by simp [a.2.1], fun v i y => by
    rw [map_mul, a.2.2 _ (k v i), map_add, map_mul, h]⟩
theorem eq_of (dk : ProPGrothendieck.IR.J2.DK) : ProPGrothendieck.IR.J2.MomentIntegralInertiaEquivariant := by
  intro p _ Y δ dz j Q V ψ iz mo o c
  obtain ⟨N, n⟩ := exists_layer_additive_subgroupCharacterCocycles o c
  obtain ⟨A, _, a, t⟩ := mo.2.1 V ψ o c
  obtain ⟨k, hk⟩ := eq_int A (fun z h => h.exists_hasEigenvector.elim fun F f => iz N F z (n _ F.2) (fun u => f.2 (Subtype.ext u)) ((a F).symm.trans (congrArg Subtype.val f.apply_eq_smul))) j
  refine ⟨⟨k, t.trans hk⟩, fun e ψ' u h => ?_⟩
  replace h : ∀ y, ψ' y = eqS e (ψ (Y.τ e⁻¹ y)) := h
  have i1 : ∀ z, (eqS e)⁻¹ (eqS e z) = z := (eqS e).symm_apply_apply
  have u' : ∀ y, Y.τ e⁻¹ y ∈ V ↔ y ∈ V := fun y => by rw [← u]; simp
  obtain ⟨A', _, a', t'⟩ := mo.2.1 V ψ' o ⟨fun y m => by rw [h, c.1 _ (mt (u' y).1 m), map_zero], by rw [h, map_one, c.2.1, map_one],
    fun x m y m' => by rw [h, h, h, map_mul, c.2.2 _ ((u' _).2 m) _ ((u' _).2 m'), map_mul]⟩
  let g : ProPGrothendieck.IR.J2.SubgroupCharacterCocycles V ψ ≃+ ProPGrothendieck.IR.J2.SubgroupCharacterCocycles V ψ' := ⟨⟨fun F => ⟨_, eq_mv e (fun y => (u' y).2) h F.2⟩, fun F => ⟨_, eq_mv e⁻¹ (fun y m => by rw [inv_inv]; exact (u y).2 m) (fun y => by simp [h, i1]) F.2⟩,
    fun F => Subtype.ext (funext fun y => by simp [i1]), fun F => Subtype.ext (funext fun y => by simp)⟩, fun F G => Subtype.ext (funext fun y => map_add (eqS e) _ _)⟩
  have w : ∀ F, A' (g F) = g (A F) := fun F => Subtype.ext ((a' _).trans (((dk p Y δ dz N F (n _ F.2)).2.2.2 e).trans (by rw [← a]; rfl)))
  have := eq_sl (eqS e) g (fun c F => Subtype.ext (funext fun y => map_mul (eqS e) _ _)) (A ^ j) (A' ^ j) fun F => by
    rw [Module.End.pow_apply, Module.End.pow_apply]
    exact ((Function.Semiconj.iterate_right (fun F => (w F).symm) j) F).symm
  rw [hk, map_intCast, ← hk, ← t, ← t'] at this
  have i := V.quotient_finite_of_isOpen o
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite) this
end ProPGrothendieck.IR.J2
