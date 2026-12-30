import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.DerivationCriterion

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix TrivSqZeroExt
open ProPGrothendieck.SurfaceGroupOuterActions.A (dualMatrixFst dualMatrixSnd dualMatrixSnd_mul dualMatrixSnd_one dualMatrix_ext dualMatrixFst_du dualMatrixSnd_du dualMatrixBoundedSubgroup_filtration coeffBoundedMatrices r1_lim r1_cm r1_cl)
variable {p : ℕ} [Fact p.Prime] {σ n : Type} [Fintype n] [DecidableEq n]
theorem derivation_map_one {X : Fr p} {ρ : X.Q →* Matrix n n (PS p σ)} {D} (h : IsFamilyDerivation ρ D) : D 1 = 0 := by simpa using h.2 1 1
theorem derivation_with_given_values : ForAllMatrixFamilies fun p _ X σ n _ _ ρ => ∀ ξ : X.I → Matrix n n (PS p σ), ∃! D, IsFamilyDerivation ρ D ∧ D ∘ X.z = ξ := by
  intro p _ X σ n _ _ _ _ ρ u ξ
  have i1 : ∀ q, ρ q * ρ q⁻¹ = 1 := fun q => by rw [← map_mul, mul_inv_cancel, map_one]
  have i2 : ∀ q, ρ q⁻¹ * ρ q = 1 := fun q => by rw [← map_mul, inv_mul_cancel, map_one]
  let U : X.I → GL n (DualNumber (PS p σ)) := fun i => ⟨du (ρ ∘ X.z) ξ i, du (fun i => ρ (X.z i)⁻¹) (fun i => -(ρ (X.z i)⁻¹ * ξ i * ρ (X.z i)⁻¹)) i,
    dualMatrix_ext (by rw [map_mul, map_one]; exact i1 _) (by simp [dualMatrixSnd_mul, dualMatrixSnd_one, dualMatrixFst_du, dualMatrixSnd_du, ← mul_assoc, i1]),
    dualMatrix_ext (by rw [map_mul, map_one]; exact i2 _) (by simp [dualMatrixSnd_mul, dualMatrixSnd_one, dualMatrixFst_du, dualMatrixSnd_du, mul_assoc, i2])⟩
  obtain ⟨δ, d1, dp, u1⟩ := r1_del (ρ ∘ X.z) fun i k l I => (u k l I).2 _
  have d := (norm_nonneg _).trans dp
  have u0 : ∀ q, ρ q ∈ coeffBoundedMatrices p σ n d 0 := fun q k l I => by simpa using ((u k l I).2 q).1
  have ex : ∀ k l I, ∃ L : X.Q → ℂ_[p], Continuous L ∧ ∀ f, L (FreeGroup.lift X.z f) = dualMatrixSnd (FreeGroup.lift U f).1 k l I := fun k l I => by
    obtain ⟨C, c⟩ := ((Set.finite_univ (α := X.I × n × n)).image2 (fun m K => max ‖dualMatrixSnd (U m.1).1 m.2.1 m.2.2 K‖ ‖dualMatrixSnd (U m.1)⁻¹.1 m.2.1 m.2.2 K‖)
      (Finsupp.finite_of_degree_le I.degree)).bddAbove
    refine (r1_core (dualMatrixBoundedSubgroup_filtration d (abs_nonneg C) I.degree d1.le dp) X.fr U fun i => ?_).2 ⟨⟨fun x => dualMatrixSnd x k l I, rfl⟩, fun _ _ => rfl⟩ (fun m => |C| * δ ^ (m - (1 + I.degree)))
      (by simpa using (r1_lim d d1 _).const_mul |C|) fun m x s => Nat.sub_sub .. ▸ s.2 k l I le_rfl
    refine ⟨⟨by rw [map_sub, map_one]; exact u1 i, fun k l K h => ?_⟩, u0 _, fun k l K h => ?_⟩
    · simpa [dualMatrixSnd_one] using ((le_max_left _ _).trans (c ⟨(i, k, l), trivial, K, h, rfl⟩)).trans (le_abs_self C)
    · simpa only [Nat.zero_sub, pow_zero, mul_one] using ((le_max_right _ _).trans (c ⟨(i, k, l), trivial, K, h, rfl⟩)).trans (le_abs_self C)
  choose L L1 L2 using ex
  let D : X.Q → Matrix n n (PS p σ) := fun q => of fun k l I => L k l I q
  have D2 : ∀ f, D (FreeGroup.lift X.z f) = dualMatrixSnd (FreeGroup.lift U f).1 := fun f => Matrix.ext fun k l => funext fun I => L2 k l I f
  have D3 : ∀ f, ρ (FreeGroup.lift X.z f) = dualMatrixFst (FreeGroup.lift U f).1 := fun f => DFunLike.congr_fun (FreeGroup.ext_hom (ρ.comp (FreeGroup.lift X.z))
    (dualMatrixFst.toMonoidHom.comp ((Units.coeHom _).comp (FreeGroup.lift U))) fun i => by simp [U, dualMatrixFst_du]) f
  refine existsUnique_of_exists_of_unique ⟨D, ⟨L1, (denseRange_freeGroup_lift X.pro X.fr).induction_on₂ (p := fun x y => D (x * y) = D x * ρ y + ρ x * D y)
    (r1_cl (fun k l I => (L1 k l I).comp continuous_mul) fun k l I => (r1_cm (fun k l I => (L1 k l I).comp _root_.continuous_fst) (fun k l I => (u k l I).1.comp _root_.continuous_snd) k l I).add
      (r1_cm (fun k l I => (u k l I).1.comp _root_.continuous_fst) (fun k l I => (L1 k l I).comp _root_.continuous_snd) k l I)) fun f f' => ?_⟩, funext fun i => ?_⟩ fun x y s t => ?_
  · show D (FreeGroup.lift X.z f * FreeGroup.lift X.z f') = D (FreeGroup.lift X.z f) * ρ (FreeGroup.lift X.z f') + ρ (FreeGroup.lift X.z f) * D (FreeGroup.lift X.z f')
    rw [← map_mul, D2, D2, D2, D3, D3, map_mul, Units.val_mul, dualMatrixSnd_mul]
  · simpa [U, dualMatrixSnd_du] using D2 (.of i)
  exact funext (mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{q | x q = y q}, fun {a b} (e : _ = _) (e' : _ = _) => show _ = _ by rw [s.1.2, t.1.2, e, e']⟩, (derivation_map_one s.1).trans (derivation_map_one t.1).symm⟩
    (r1_cl s.1.1 t.1.1) fun i => congrFun (s.2.trans t.2.symm) i)
end ProPGrothendieck.SurfaceGroupOuterActions.K
