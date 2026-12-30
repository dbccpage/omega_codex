import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Statement

noncomputable section

open Topology

namespace AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime]

def inertiaAlgEndomorphism (σ : padicInertiaSubgroup p) : ℂ_[p] →ₐ[completedMaxUnramified p] ℂ_[p] :=
  { galoisExtendCompletion (σ : padicAbsGaloisGroup p) with commutes' := fun k => completedMaxUnramified_fix σ k k.2 }

theorem inertiaAlgEndomorphism_apply (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : inertiaAlgEndomorphism σ x = σ • x := rfl

def unramifiedClosureCompositum (L₀ : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L₀] :
    IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  IntermediateField.adjoin (completedMaxUnramified p)
    (Set.range fun i => (((Module.finBasis ℚ_[p] L₀ i : L₀) : PadicAlgCl p) : ℂ_[p]))

theorem unramifiedClosureCompositum_fd (L₀ : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L₀] :
    FiniteDimensional (completedMaxUnramified p) (unramifiedClosureCompositum L₀) := by
  unfold unramifiedClosureCompositum
  refine IntermediateField.finiteDimensional_adjoin ?_
  rintro _ ⟨i, rfl⟩
  exact (isAlgebraic_completedMaxUnramified_coe _).isIntegral

theorem unramifiedClosureCompositum_mem (L₀ : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L₀]
    (x : PadicAlgCl p) (hx : x ∈ L₀) : (x : ℂ_[p]) ∈ unramifiedClosureCompositum L₀ := by
  set b := Module.finBasis ℚ_[p] L₀
  have e : x = ∑ i, b.repr ⟨x, hx⟩ i • ((b i : L₀) : PadicAlgCl p) := by
    conv_lhs => rw [show x = ((⟨x, hx⟩ : L₀) : PadicAlgCl p) from rfl, ← b.sum_repr ⟨x, hx⟩]
    rw [IntermediateField.coe_sum]
    rfl
  rw [e, PadicComplex.coe_eq, map_sum]
  refine IntermediateField.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  refine IntermediateField.mul_mem _ ?_ ?_
  · exact IntermediateField.algebraMap_mem (unramifiedClosureCompositum L₀)
      (⟨_, algebraMap_mem_completedMaxUnramified (b.repr ⟨x, hx⟩ i)⟩ : completedMaxUnramified p)
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem unramifiedClosureCompositum_stable (L₀ : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L₀]
    (hN : Normal ℚ_[p] L₀) (σ : padicInertiaSubgroup p) (y : ℂ_[p]) (hy : y ∈ unramifiedClosureCompositum L₀) :
    σ • y ∈ unramifiedClosureCompositum L₀ := by
  have hle : (unramifiedClosureCompositum L₀).map (inertiaAlgEndomorphism σ) ≤ unramifiedClosureCompositum L₀ := by
    unfold unramifiedClosureCompositum
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hL : (σ : padicAbsGaloisGroup p) ((Module.finBasis ℚ_[p] L₀ i : L₀) : PadicAlgCl p) ∈ L₀ :=
      IntermediateField.normal_iff_forall_map_le'.mp hN (σ : padicAbsGaloisGroup p)
        ⟨((Module.finBasis ℚ_[p] L₀ i : L₀) : PadicAlgCl p), (Module.finBasis ℚ_[p] L₀ i).2, rfl⟩
    have hmem := unramifiedClosureCompositum_mem L₀ _ hL
    rw [← padicAbsGalois_smul_coe] at hmem
    exact hmem
  apply hle
  rw [← SetLike.mem_coe, IntermediateField.coe_map]
  exact ⟨y, hy, rfl⟩

theorem unramifiedClosureCompositum_fix (L₀ : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L₀]
    (σ : padicInertiaSubgroup p) (hσ : ∀ y ∈ unramifiedClosureCompositum L₀, σ • y = y) :
    (σ : padicAbsGaloisGroup p) ∈ L₀.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h := hσ _ (unramifiedClosureCompositum_mem L₀ x hx)
  change (σ : padicAbsGaloisGroup p) • (x : ℂ_[p]) = _ at h
  rw [padicAbsGalois_smul_coe, PadicComplex.coe_eq, PadicComplex.coe_eq] at h
  exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective h

theorem openSubgroupContainsFixer_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.openSubgroupContainsFixer p := by
  intro U hU
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  have h1 : (1 : padicAbsGaloisGroup p) ∈ W := by
    have : (1 : padicInertiaSubgroup p) ∈ (U : Set (padicInertiaSubgroup p)) := U.one_mem
    rw [← hWU] at this
    exact this
  obtain ⟨L₀, hfd, hN, hsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal ℚ_[p] (PadicAlgCl p) W).mp (hW.mem_nhds h1)
  refine ⟨unramifiedClosureCompositum L₀, unramifiedClosureCompositum_fd L₀, unramifiedClosureCompositum_stable L₀ hN, fun σ hσ => ?_⟩
  have hW' : (σ : padicAbsGaloisGroup p) ∈ W := hsub (unramifiedClosureCompositum_fix L₀ σ hσ)
  have : σ ∈ (U : Set (padicInertiaSubgroup p)) := by
    rw [← hWU]
    exact hW'
  exact this

end AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence
