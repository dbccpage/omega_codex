import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.LiftingStatement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels

theorem riemannRochSpaceReductionLifting_of_noDefect (hND : PadicSections.G.LocalCurveModels.NoDefect₂) (hM2 : PadicSections.G.LocalCurveModels.M2) (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement) :
    RiemannRochSpaceReductionLifting := by
  intro l _ Ω κ F _ _ _ _ b M D Db hDon hDb hfdD hfdR hle g hg
  obtain ⟨e, he, hind⟩ := PadicSections.G.LocalCurveModels.X.weightedOrthonormalBasis_of_noDefect hND l Ω κ F b M (fun _ => 1) (LSp D)
    (fun _ => one_ne_zero) hfdD
  simp only [one_smul] at he hind
  have hcore : ∀ s, (fun i => M.red i (e s)) ∈ GluedRiemannRochSpace M Db :=
    fun s => red_mem_gluedRiemannRochSpace M hM2 hCn D hDon Db hDb (e s) (he s).1 (he s).2
  set v : Fin (Module.finrank Ω (LSp D)) → GluedRiemannRochSpace M Db := fun s => ⟨_, hcore s⟩ with hv
  have hliR : LinearIndependent κ v :=
    LinearIndependent.of_comp (GluedRiemannRochSpace M Db).subtype hind
  have hlD : Module.finrank Ω (LSp D) ≤ Module.finrank κ (GluedRiemannRochSpace M Db) := by
    simpa using hliR.fintype_card_le_finrank
  have hsp : Submodule.span κ (Set.range v) = ⊤ :=
    hliR.span_eq_top_of_card_eq_finrank' (by simp; omega)
  have hgm : (⟨g, hg⟩ : GluedRiemannRochSpace M Db) ∈ Submodule.span κ (Set.range v) := by
    rw [hsp]; exact Submodule.mem_top
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 hgm
  have hlift : ∀ s, ∃ c : b.O, b.r c = k s := fun s => b.ok.2.1 (k s)
  choose c hc using hlift
  have hcV : ∀ i s, algebraMap Ω F (c s : Ω) ∈ M.V i := fun i s => (algebraMap_mem_valuationRing_iff M i).2 (c s).2
  refine ⟨∑ s, algebraMap Ω F (c s : Ω) * e s, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ (fun s _ => ?_)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (he s).1
  · intro i
    exact Subring.sum_mem _ (fun s _ => Subring.mul_mem _ (hcV i s) ((he s).2 i))
  · intro i
    have hmem : ∑ s, algebraMap Ω F (c s : Ω) * e s ∈ M.V i :=
      Subring.sum_mem _ (fun s _ => Subring.mul_mem _ (hcV i s) ((he s).2 i))
    have hgi : g i = ∑ s, k s • M.red i (e s) := by
      have := congrArg (fun x : GluedRiemannRochSpace M Db => (x : ∀ i, M.Fb i) i) hk
      simp only at this
      rw [← this, Submodule.coe_sum, Finset.sum_apply]
      rfl
    rw [hgi, reduction_eq_residueMap M i hmem]
    have e1 : (⟨∑ s, algebraMap Ω F (c s : Ω) * e s, hmem⟩ : M.V i) =
        ∑ s, ConstToValuationRing M i (c s) * ⟨e s, (he s).2 i⟩ := by
      apply Subtype.ext
      simp [constToValuationRing_coe]
    rw [e1, map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_mul, residueMap_const, hc, reduction_eq_residueMap M i ((he s).2 i), Algebra.smul_def]

end PadicSections.G.LocalCurveModels.X
