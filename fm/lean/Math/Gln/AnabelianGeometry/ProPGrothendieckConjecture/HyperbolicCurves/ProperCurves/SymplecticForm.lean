import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.DualityLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.MaximalFamilyReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Module ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Matrix
section
variable {K : Type} [Field K] {h : ℕ}
theorem sy_antisymm (u v : Ix h → K) : sy u v = -sy v u := by
  rw [sy, sy, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
variable (K h) in
def standardSymplecticForm : LinearMap.BilinForm K (Ix h → K) := LinearMap.mk₂ K sy (fun u v w => by rw [sy_antisymm, symplecticForm_add_right₂, sy_antisymm u, sy_antisymm v, neg_add]) (fun a u v => by rw [sy_antisymm, symplecticForm_smul_right₂, sy_antisymm u, smul_eq_mul, mul_neg])
  symplecticForm_add_right₂ symplecticForm_smul_right₂
theorem standardSymplecticForm_isRefl : (standardSymplecticForm K h).IsRefl := fun u v o => (sy_antisymm v u).trans (neg_eq_zero.2 o)
theorem standardSymplecticForm_nondegenerate : (standardSymplecticForm K h).Nondegenerate := ⟨fun u o => funext fun j => (symplecticForm_dualVector u j).symm.trans (o _), fun u o => funext fun j => (symplecticForm_dualVector u j).symm.trans (standardSymplecticForm_isRefl _ _ (o _))⟩
theorem mem_symplectic_orthogonal_span {S : Set (Ix h → K)} {v : Ix h → K} (o : ∀ w ∈ S, sy w v = 0) : v ∈ (standardSymplecticForm K h).orthogonal (Submodule.span K S) :=
  fun _ m => (Submodule.span_le (p := LinearMap.ker ((standardSymplecticForm K h).flip v))).2 o m
theorem adjugate_mulVec_mem_span_of_symplectic_orthogonal (N : Matrix (Ix h) (Ix h) K) (d : N.det ≠ 0) {S S' : Set (Ix h → K)} (a : finrank K (Submodule.span K S) = h) (a' : finrank K (Submodule.span K S') = h)
    (o : ∀ w ∈ S, ∀ w' ∈ S', sy w' (N *ᵥ w) = 0) {y : Ix h → K} (q : ∀ w' ∈ S', sy y w' = 0) : N.adjugate *ᵥ y ∈ Submodule.span K S := by
  have i : Function.Injective N.mulVecLin := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det N).2 d.isUnit)
  have l : (Submodule.span K S).map N.mulVecLin ≤ (standardSymplecticForm K h).orthogonal (Submodule.span K S') := Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun w m => mem_symplectic_orthogonal_span (o w m))
  obtain ⟨w, m, rfl⟩ := (Submodule.eq_of_le_of_finrank_le l (by
    rw [LinearMap.BilinForm.finrank_orthogonal standardSymplecticForm_nondegenerate, ← (Submodule.equivMapOfInjective _ i _).finrank_eq, a, a']; simp)).ge (mem_symplectic_orthogonal_span fun w m => standardSymplecticForm_isRefl _ _ (q w m))
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact Submodule.smul_mem _ _ m
end
theorem symplectic_form_of_lemmas (_hB : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂) (rj : KoszulCocycleRows) (cq : KernelValuesFinrank) (iq : KernelIsotropy) (nq : PairingMatrixExists) : DV' := by
  classical
  intro p _ Y S O h x sy' ch X A tg cs
  obtain ⟨N, hN⟩ := nq p Y S O h x sy' ch
  have rj := rj p Y S O h x sy' ch X A
  have cq := cq p Y S O h x sy' ch X A tg cs
  have iq := (iq p Y S O h x sy' ch X A tg cs).1
  have co := (co_holds p X Y.odd _ _ _ Y.Q _ A.mp ⟨O, sy'.1⟩).2
  let ev : CharacterSpace₂ p O → AnalyticFunctionAlgebra₂ p O →+* ℂ_[p] := fun ψ => (Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p O).val.toRingHom
  have ad : ∀ ψ, N.adjugate.map (·.1 ψ) = (N.map (·.1 ψ)).adjugate := fun ψ => (ev ψ).map_adjugate N
  have dt : ∀ ψ, N.det.1 ψ = (N.map (·.1 ψ)).det := fun ψ => (ev ψ).map_det N
  obtain ⟨ψ, h1⟩ : ∃ ψ : CharacterSpace₂ p O, ∀ u ∈ O, ψ.1 u = 1 := ⟨⟨fun u => if u ∈ O then 1 else 0, cocycle_congr_character duality_isCocycle_aux fun u o => if_pos o, fun u o => if_neg o⟩, fun u o => if_pos o⟩
  refine ⟨N.adjugate, ⟨N.det.1, N.det.2, fun o => ?_, fun ζ ⟨m, t⟩ d V i => ?_⟩, fun ψ o => by rw [ad, (hN ψ).1 o, Matrix.adjugate_one], Submodule.span_le.2 ?_⟩
  · have := dt ψ
    rw [o, (hN ψ).1 h1, Matrix.det_one] at this
    exact zero_ne_one this
  · obtain ⟨ξ, e⟩ := exists_character_inv ζ
    have t' : ∀ u ∈ O, ξ.1 u ^ p ^ m = 1 := fun u o => by simp [e, t u o]
    have b := ((rj i i).2.2.2 0 ⟨duality_isCocycle_aux, by simp⟩).1 m 0 ξ ⟨by simp, fun u o => by rw [pow_add, pow_mul, t' u o]; simp⟩
    have c' := cq ξ ⟨m, t'⟩
    rw [e] at b c'
    rw [ad]
    refine adjugate_mulVec_mem_span_of_symplectic_orthogonal _ (dt ζ ▸ d) (cq ζ ⟨m, t⟩) c' ?_ ?_
    · rintro _ ⟨c, z, rfl, a⟩ _ ⟨c', z', rfl, a'⟩
      exact (iq ζ c c' ⟨m, t⟩ z z' a a').elim ((hN ζ).2.2 c c')
    · rintro _ ⟨c, z, rfl, a⟩
      rw [← (rj i i).2.1 _ c V z (by rw [b, zero_smul]; rfl), a]
      exact mul_zero _
  · rintro _ ⟨c, z, rfl, a⟩
    have hm := zc_hm_and_hm_comp weightCriterion_sy_holds sy'
    rw [SetLike.mem_coe, ← LinearMap.BilinForm.orthogonal_orthogonal standardSymplecticForm_nondegenerate standardSymplecticForm_isRefl (Submodule.span _ _)]
    intro α o
    have a' : A.bz 1 (NodalCurveWithGroup.hm O x α) = 0 := funext fun V => by
      obtain ⟨y, e⟩ := exists_sy_eq_of_linear (fun β => A.bz 1 (NodalCurveWithGroup.hm O x β) V) fun u β γ => by
        have k : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (u • NodalCurveWithGroup.hm O x β + NodalCurveWithGroup.hm O x γ) := ⟨continuousOn_const, ((hm β).1.2.1.const_smul u).add (hm γ).1.2.1, rfl, fun a m b n => ⟨by simp, by
          simp only [Pi.add_apply, Pi.smul_apply, ((hm _).1.2.2.2 a m b n).2, smul_eq_mul]; ring⟩⟩
        refine (congrFun ((co 1 _ (hm _).1).1 1 _ (fun _ _ => rfl) fun q m => Eq.trans ?_ (hm_comp_apply_of_zc weightCriterion_sy_holds sy' k m)) V).trans (congrFun ((co 1 _ (hm β).1).2.1 u _ (hm γ).1) V)
        rw [Pi.add_comp, Pi.smul_comp, (hm β).2, (hm γ).2]
      exact (e α).symm.trans (o y (Submodule.subset_span ⟨V, e⟩))
    have i1 : ∀ u ∈ O, ψ.1⁻¹ u = 1 := fun u o => by simp [h1 u o]
    obtain ⟨e, he⟩ := iq ψ c _ ⟨0, by simpa using h1⟩ (cocycle_congr_character z h1) (cocycle_congr_character (hm α).1 i1) (((co 1 c z).1 _ _ (fun u o => (h1 u o).symm) fun _ _ => rfl).symm.trans a)
      (((co 1 _ (hm α).1).1 _ _ (fun u o => (i1 u o).symm) fun _ _ => rfl).symm.trans a')
    have k := (hN ψ).2.2 _ _ e he
    rwa [(hN ψ).1 h1, Matrix.one_mulVec, (hm α).2] at k
end ProPGrothendieck.HyperbolicCurves
