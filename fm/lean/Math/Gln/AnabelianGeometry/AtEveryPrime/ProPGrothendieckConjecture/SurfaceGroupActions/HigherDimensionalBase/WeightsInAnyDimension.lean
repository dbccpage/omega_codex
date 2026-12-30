import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.WeightsInAnyDimension
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.EmbeddingExtension


noncomputable section

namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.C AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroupAtEveryPrime p} {Z : AcAtEveryPrime Y}

theorem we_of_cyclotomic_weights_le_one_atEveryPrime (A : Subgroup Z.E) (H : ∀ (O : OpenSubgroup Y.Q) (f : O →* Multiplicative ℂ_[p]), Continuous f → (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧
    (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧ Z.HoldsNearOne A fun e => ∀ u v : O, (v : Y.Q) = Z.κ e u → ψ v = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ m * Z.pr e • ψ u}) : Z.HasWeightsZeroOne₂ A := by
  intro O l hl
  obtain ⟨U, hU⟩ := exists_openSubgroup_kappa_mapsTo_atEveryPrime Z O
  have := H O (MonoidHom.mk' (fun u => .ofAdd (l u)) fun u v => by
    rw [← ofAdd_add]; congr 1; simpa using (hl.2.2.2 u u.2 v v.2).2) (continuous_ofAdd.comp (continuousOn_iff_continuous_domRestrict.1 hl.2.1))
  obtain ⟨m, hm, e⟩ : ∃ m ∈ Z.WeightHomSpan₂ A O 0 ⊔ Z.WeightHomSpan₂ A O 1, ∀ u : O, m u = l u := by
    refine Submodule.span_induction (p := fun ψ _ => ∃ m ∈ Z.WeightHomSpan₂ A O 0 ⊔ Z.WeightHomSpan₂ A O 1, ∀ u : O, m u = ψ u) ?_ ⟨0, zero_mem _, by simp⟩ ?_ ?_ this
    · rintro ψ ⟨c, a, w, hw, T, k⟩
      obtain ⟨m, hm, e⟩ := exists_zc_one_extend_atEveryPrime O ψ c a
      have : m ∈ Z.WeightHomSpan₂ A O w := Submodule.subset_span ⟨hm, U ⊓ T, fun x hx hT u hu => ⟨hU x hT.1 u hu, by
        rw [e ⟨_, hU x hT.1 u hu⟩, e ⟨u, hu⟩]; exact k x hx hT.2 _ _ rfl⟩⟩
      refine ⟨m, ?_, e⟩
      interval_cases w
      exacts [Submodule.mem_sup_left this, Submodule.mem_sup_right this]
    · rintro _ _ - - ⟨m, hm, e⟩ ⟨n, hn, f⟩
      exact ⟨m + n, add_mem hm hn, fun u => by simp [e, f]⟩
    · rintro a _ - ⟨m, hm, e⟩
      exact ⟨a • m, Submodule.smul_mem _ _ hm, fun u => by simp [e]⟩
  have z : ∀ u ∈ O, (l - m) u = 0 := fun u hu => sub_eq_zero.2 (e ⟨u, hu⟩).symm
  rw [← sub_add_cancel l m]
  refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨continuousOn_const, continuousOn_const.congr z, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩,
    U, fun x _ hx u hu => ⟨hU x hx u hu, ?_⟩⟩)) hm
  · rw [z a ha, z b hb, z _ (mul_mem ha hb)]; simp
  · rw [z u hu, z _ (hU x hx u hu), show Z.pr x • (0 : ℂ_[p]) = 0 from map_zero (MulSemiringAction.toRingAut (padicAbsGaloisGroup p) ℂ_[p] _), mul_zero]

end ProPGrothendieck.SurfaceActionLimitTower.M
