import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Matrix
open IsLocalRing
noncomputable section
namespace ArtinAllFieldsProofs.LiftsAlongSurjection
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem entries_mem {R : Type} [CommRing R] (I : Ideal R) (N : Submodule R (Mat n R)) {X : Mat n R}
    (h : X ∈ I • N) (i j : Fin (n + 1)) : X i j ∈ I := by
  induction h using Submodule.smul_induction_on' with
  | smul r hr m _ => simpa using I.mul_mem_right (m i j) hr
  | add a _ b _ ha hb => exact I.add_mem ha hb

theorem mem_of_entries {R : Type} [CommRing R] (I : Ideal R) {X : Mat n R} (h : ∀ i j, X i j ∈ I) :
    X ∈ I • (⊤ : Submodule R (Mat n R)) := by
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have e : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : R) := by simp
  rw [e]
  exact Submodule.smul_mem_smul (h i j) Submodule.mem_top

section
variable {G R S : Type} [Group G] [TopologicalSpace G] [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

theorem isLift_map {x : G → Mat n R} (h : IsLift x) (φ : R →+* S) (hφ : Function.Surjective φ) :
    IsLift fun g => (x g).map φ := by
  have e : (maximalIdeal R).map φ = maximalIdeal S := map_maximalIdeal_of_surjective φ hφ
  refine ⟨fun g g' => by rw [h.mul, Matrix.map_mul], ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, ?_⟩, ?_⟩
  · intro m t
    obtain ⟨N, -, -, hc⟩ := h.cont
    filter_upwards [hc m t] with t' ht'
    refine mem_of_entries _ fun i j => ?_
    have h1 := entries_mem _ _ ht' i j
    rw [ringJacobson_eq_maximalIdeal] at h1 ⊢
    rw [← e, ← Ideal.map_pow]
    simpa using Ideal.mem_map_of_mem φ h1
  · intro g i k
    have h1 : (x g - 1) i k ∈ maximalIdeal R := h.res g i k
    have h2 := Ideal.mem_map_of_mem φ h1
    rw [e] at h2
    have h3 : ((x g).map φ - 1) i k = φ ((x g - 1) i k) := by
      simp [Matrix.one_apply, apply_ite φ]
    rw [h3]
    exact h2

end

section
variable {E : LocalLiftingRing.Cf p}

theorem isLift_ringOfIntegers_of_continuous {G : Type} [Group G] [TopologicalSpace G] (fd : FiniteDimensional ℚ_[p] E)
    (x : G → Mat n (LocalLiftingRing.OE E)) (hmul : ∀ g h, x (g * h) = x g * x h)
    (hc : ∀ i j, Continuous fun g => ((x g i j : LocalLiftingRing.OE E) : PadicAlgCl p))
    (hr : ∀ g i j, ‖(((x g - 1) i j : LocalLiftingRing.OE E) : PadicAlgCl p)‖ < 1) : IsLift x := by
  refine ⟨hmul, ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun m t => ?_⟩,
    fun g i j hu => LocalLiftingRing.unit_iff.1 hu (hr g i j)⟩
  obtain ⟨π, hπ0, hπ1, -⟩ := LocalLiftingRing.unif fd
  have hm : ((π ^ m : LocalLiftingRing.OE E) : PadicAlgCl p) ≠ 0 := by
    rw [SubmonoidClass.coe_pow]; exact pow_ne_zero _ hπ0
  have hev : ∀ i j, ∀ᶠ t' in nhds t,
      ‖((x t' i j : LocalLiftingRing.OE E) : PadicAlgCl p) - (x t i j : LocalLiftingRing.OE E)‖ < ‖((π ^ m : LocalLiftingRing.OE E) : PadicAlgCl p)‖ :=
    fun i j => by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 ((hc i j).tendsto t) _ (norm_pos_iff.2 hm)
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hev i j] with t' ht'
  refine mem_of_entries _ fun i j => ?_
  rw [ringJacobson_eq_maximalIdeal]
  refine Ideal.mem_of_dvd _ (LocalLiftingRing.dvd_of_norm hm ?_) (Ideal.pow_mem_pow (LocalLiftingRing.mem_lam.2 hπ1) m)
  simpa using (ht' i j).le

theorem mem_spanAlgebraMapPow_mul_maximalIdeal_of_norm_lt {ϖ x : LocalLiftingRing.OE E} (h0 : (ϖ : PadicAlgCl p) ≠ 0)
    (h : ‖(x : PadicAlgCl p)‖ < ‖(ϖ : PadicAlgCl p)‖) :
    x ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 (LocalLiftingRing.OE E) * maximalIdeal (LocalLiftingRing.OE E) := by
  obtain ⟨c, rfl⟩ := LocalLiftingRing.dvd_of_norm h0 h.le
  refine Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (LocalLiftingRing.mem_lam.2 ?_)
  by_contra hc
  rw [not_lt] at hc
  have := mul_le_mul_of_nonneg_left hc (norm_nonneg (ϖ : PadicAlgCl p))
  rw [mul_one, ← norm_mul] at this
  simp at h
  simp at this
  linarith

theorem map_mem_spanAlgebraMapPow_mul_maximalIdeal₂ {R B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (q : R.R →ₐ[LocalLiftingRing.OE E] B.R) (hq : Function.Surjective q) (ϖ : LocalLiftingRing.OE E) {x : R.R}
    (h : x ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 R.R * maximalIdeal R.R) : q x ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R := by
  have h1 := Ideal.mem_map_of_mem (q : R.R →+* B.R) h
  rw [Ideal.map_mul, FramedDeformation.spanAlgebraMapPow, Ideal.map_span, map_maximalIdeal_of_surjective (q : R.R →+* B.R) hq] at h1
  simpa [FramedDeformation.spanAlgebraMapPow] using h1

end
end ArtinAllFieldsProofs.LiftsAlongSurjection
