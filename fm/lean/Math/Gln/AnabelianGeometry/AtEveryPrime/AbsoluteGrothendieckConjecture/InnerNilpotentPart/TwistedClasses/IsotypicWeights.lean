import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.IsotypicWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.WeightOrthogonality

namespace AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup Topology

noncomputable section
open Module AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
variable {p : ℕ} [Fact p.Prime] {B : BaseAtEveryPrime p}

theorem isotypic_weights_zero_or_one_and_card_le_atEveryPrime {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p B.ρ s) (hs : s 1 = s 0) {V M : Subgroup B.F}
    (hVo : IsOpen (V : Set B.F)) (hMn : M.Normal) (hMo : IsOpen (M : Set B.F)) (hMV : M ≤ V)
    (hN : ∀ v ∈ V, ∀ u ∈ M, v * u * v⁻¹ ∈ M) {χ : V →* ℂ_[p]ˣ} (h1 : χ ≠ 1)
    (hχ : ∀ v : V, (v : B.F) ∈ M → χ v = 1) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ B.H0) (hK : actionPreservesSubgroup p B.ρ H M) {e : ℕ}
    (f : Fin e → M → ℂ_[p]) (k : Fin e → ℤ) (hI : ∀ i, f i ∈ homPsiPart p hN χ)
    (hf : ∀ i, isCyclotomicEigenHom p B.ρ M H (k i) (f i)) (li : LinearIndependent ℂ_[p] f)
    (hsp : ∀ h ∈ homPsiPart p hN χ, ∃ a : Fin e → ℂ_[p], ∑ i, a i • f i = h) :
    (∀ i, k i = 0 ∨ k i = 1) ∧ 2 * Fintype.card {i // ¬ k i = 1} ≤ e := by
  classical
  have hk : ∀ i, k i = 0 ∨ k i = 1 := fun i => B.w01 M H _ _ hMo hH hH0 (li.ne_zero i) (hf i)
  refine ⟨hk, ?_⟩
  have := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd_atEveryPrime B.ρ B.hyp.1 _ hMo
  obtain ⟨Th, hTh, -⟩ := AbsoluteGrothendieck.UniformWeights.DemushkinWeights.exists_sen_eigenspace_eq_span_homsOfWeight_atEveryPrime B.hyp.1 _ hMo
  have hc := hU _ _ hVo hMo hMn hMV χ hχ Th hTh
  have h0 := hc 0
  have h1' := hc 1
  rw [if_neg h1, add_zero] at h0 h1'
  rw [hs] at h1'
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (End.eigenspace Th ((0 : ℤ) : ℂ_[p]) ⊓ Iso p M V χ) (End.eigenspace Th ((1 : ℤ) : ℂ_[p]) ⊓ Iso p M V χ)
  have h3 : (End.eigenspace Th ((0 : ℤ) : ℂ_[p]) ⊓ Iso p M V χ) ⊓
      (End.eigenspace Th ((1 : ℤ) : ℂ_[p]) ⊓ Iso p M V χ) = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨⟨a, -⟩, b, -⟩
    have a' := End.mem_eigenspace_iff.1 a
    have b' := End.mem_eigenspace_iff.1 b
    rw [a', Int.cast_zero, Int.cast_one, zero_smul, one_smul] at b'
    exact b'.symm
  rw [h3, finrank_bot, h0, h1'] at h2
  let g : Fin e → ContinuousPadicComplexHoms p M := fun i => ⟨f i, (hI i).1⟩
  have h4 : Iso p M V χ ≤ Submodule.span ℂ_[p] (Set.range g) := by
    intro φ hφ
    obtain ⟨a, ha⟩ := hsp φ ⟨φ.2, fun v u => hφ v u _ rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, Subtype.ext ?_⟩
    rw [← ha]
    simp [g]
  have h5 := (Submodule.finrank_mono ((sup_le inf_le_right inf_le_right :
    (End.eigenspace Th ((0 : ℤ) : ℂ_[p]) ⊓ Iso p M V χ) ⊔ (End.eigenspace Th ((1 : ℤ) : ℂ_[p]) ⊓ Iso p M V χ) ≤
      _).trans h4)).trans (finrank_range_le_card g)
  rw [Fintype.card_fin] at h5
  have li' : LinearIndependent ℂ_[p] fun i : {i // ¬ k i = 1} => g i :=
    (LinearIndependent.of_comp (ContinuousPadicComplexHoms p M).subtype (v := g) li).comp _ Subtype.val_injective
  have h6 : Fintype.card {i // ¬ k i = 1} ≤ V.index * s 0 := by
    rw [← h0, ← finrank_span_eq_card li']
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    refine ⟨End.mem_eigenspace_iff.2 (hTh H 0 _ hH hH0 hK ((hk i).resolve_right i.2 ▸ hf i)),
      fun v a b hab => ?_⟩
    show f i b = _ * f i a
    rw [← (hI i).2 v a]
    exact congrArg _ (Subtype.ext hab)
  omega

end

end AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
