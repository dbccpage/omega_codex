import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.ProjectorModRelation

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} {L : SurfaceTowerFloor p ρ W} {V : Subgroup F}
open MvPowerSeries
variable {N : Subgroup F}

theorem ex_rel_ne (A : Act L V) (hh : 1 ≤ L.h) : L.rel ≠ 0 := by
  obtain ⟨c, hc⟩ := ex_X_rel A ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := ex_vec_ne L.rel c hc
  exact fun h => hj (by rw [h]; rfl)

theorem ex_b_rel (A : Act L V) (w : L.P) (hw : L.d w = 0) : L.b L.rel w = 0 := by
  have h : L.d L.rel = 0 := by rw [← A.degree_class, ex_cl_rel, map_zero]
  rw [← A.bilinear_class _ _ h hw, ex_cl_rel]
  exact quotForm_zero_left A (by rw [A.degree_class, hw])

def chainFormLeftLinear (L : SurfaceTowerFloor p ρ W) (w : L.P) : L.P →ₗ[padicIntMvPowerSeries p L.h] padicIntMvPowerSeries p L.h where
  toFun z := L.b z w
  map_add' z z' := by simpa only [one_smul, one_mul] using ex_b_left L 1 z z' w
  map_smul' a z := by
    simp only [SurfaceTowerFloor.b, ProPSurfaceGroupDuality.bf, Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply]

theorem ex_span (A : Act L V) (hh : 1 ≤ L.h) (hNab : ∀ y ∈ N, L.ab y = 0) {r : ℕ}
    (hr : Module.finrank (padicIntMvPowerSeries p L.h) (L.ChainSpan N) = r + 1) (k : Fin r → L.P) (hk : ∀ i : Fin r, k i ∈ L.ChainSpan N)
    (hdet : (Matrix.of fun i j : Fin r => L.b (k i) (k j)).det ≠ 0) (z : L.P) (hz : z ∈ L.ChainSpan N) :
    ∃ (a : padicIntMvPowerSeries p L.h) (g : Fin r → padicIntMvPowerSeries p L.h), a ≠ 0 ∧ a • cl L z = ∑ i : Fin r, g i • cl L (k i) := by
  let v : Option (Option (Fin r)) → L.ChainSpan N := fun o =>
    o.elim ⟨z, hz⟩ fun o' => o'.elim ⟨L.rel, relation_mem_chainSpan_of_ab_eq_zero A hNab⟩ fun i => ⟨k i, hk i⟩
  have hv : ¬ LinearIndependent (padicIntMvPowerSeries p L.h) v := by
    intro h
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_option, Fintype.card_fin, hr] at this
    omega
  obtain ⟨g, hg, o, ho⟩ := Fintype.not_linearIndependent_iff.mp hv
  have e : g none • z + (g (some none) • L.rel + ∑ i : Fin r, g (some (some i)) • k i) = 0 := by
    have := congrArg (L.ChainSpan N).subtype hg
    rw [map_sum, Fintype.sum_option, Fintype.sum_option] at this
    simpa only [map_smul, map_zero, v, Option.elim, Submodule.subtype_apply] using this
  refine ⟨g none, fun i => -g (some (some i)), fun h0 => ho ?_, ?_⟩
  · rw [h0, zero_smul, zero_add] at e
    have h1 : (fun i : Fin r => g (some (some i))) = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun j => ?_)
      have := congrArg (chainFormLeftLinear L (k j)) e
      rw [map_add, map_smul, map_sum, map_zero,
        show chainFormLeftLinear L (k j) L.rel = 0 from ex_b_rel A _ (boundary_eq_zero_of_mem_chainSpan A hNab _ (hk j)), smul_zero, zero_add] at this
      simp only [map_smul, smul_eq_mul] at this
      exact this
    have h2 : ∀ i : Fin r, g (some (some i)) = 0 := fun i => congrFun h1 i
    simp only [h2, zero_smul, Finset.sum_const_zero, add_zero] at e
    rcases o with _ | _ | i
    · exact h0
    · exact (smul_eq_zero.mp e).resolve_right (ex_rel_ne A hh)
    · exact h2 i
  · have := congrArg (cl L) e
    rw [map_add, map_add, map_smul, map_smul, ex_cl_rel, smul_zero, zero_add, map_sum, map_zero] at this
    simp only [map_smul] at this
    simp only [neg_smul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left this

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
