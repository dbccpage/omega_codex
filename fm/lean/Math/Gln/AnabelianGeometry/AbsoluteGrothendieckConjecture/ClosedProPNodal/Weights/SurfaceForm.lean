import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.HodgeTateWeights.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightDuality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal.NodalWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)}
variable {F : Type} [Group F] [TopologicalSpace F] {ρ : H0 →* MulAut F} {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)}

variable (p) in
def surfaceSystemForm (a b : Fin g → (⊤ : Subgroup F)) :
    ((⊤ : Subgroup F) → ℂ_[p]) →ₗ[ℂ_[p]] ((⊤ : Subgroup F) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  LinearMap.mk₂ ℂ_[p] (intersectionFormCp p a b)
    (fun x x' y => by
      simp only [intersectionFormCp, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c x y => by
      simp only [intersectionFormCp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun x y y' => by
      simp only [intersectionFormCp, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c x y => by
      simp only [intersectionFormCp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

variable [IsTopologicalGroup F] [CompactSpace F]

theorem exists_dual_coordinates_of_surfSys (hS : SurfSys p ⊤ g a b) : ∃ π : Fin g ⊕ Fin g → F → ℤ_[p], ht_Rep (Sum.elim a b) π := by
  classical
  obtain ⟨π, hπ, hπe⟩ := u0_h2_dual p hS
  refine ⟨π, hπ, fun φ hφ u => ?_⟩
  have hh : φ - (fun u : (⊤ : Subgroup F) => ∑ j, φ (Sum.elim a b j) * (rankOneBaseCp p).ι (π j u)) ∈
      ContinuousPadicComplexHoms p (⊤ : Subgroup F) := Submodule.sub_mem _ hφ (ht_comb hπ _)
  have hk : ∀ k, (φ - (fun u : (⊤ : Subgroup F) => ∑ j, φ (Sum.elim a b j) * (rankOneBaseCp p).ι (π j u)))
      (Sum.elim a b k) = 0 := fun k => by
    simp only [Pi.sub_apply, hπe, apply_ite (rankOneBaseCp p).ι, map_one, map_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
  have h0 := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf (p := p) ⊤ isOpen_univ a b hS _ hh (fun i => hk (.inl i))
    (fun i => hk (.inr i))
  exact sub_eq_zero.1 (congrFun h0 u)

theorem surfaceSystemForm_nondegenerate (hS : SurfSys p ⊤ g a b) :
    ∀ φ ∈ ContinuousPadicComplexHoms p (⊤ : Subgroup F), (∀ ψ ∈ ContinuousPadicComplexHoms p (⊤ : Subgroup F), surfaceSystemForm p a b φ ψ = 0) → φ = 0 := by
  intro φ hφ h0
  have := u0_h2_nondeg p isOpen_univ hS ⟨φ, hφ⟩ fun ψ => h0 ψ ψ.2
  exact congrArg Subtype.val this

theorem surfaceSystemForm_twist (hS : SurfSys p ⊤ g a b) (hC : ActsOnFormByCyclotomicChar p ρ a b) (σ : H0) :
    ∀ ψ ∈ ContinuousPadicComplexHoms p (⊤ : Subgroup F), ∀ ψ' ∈ ContinuousPadicComplexHoms p (⊤ : Subgroup F),
      surfaceSystemForm p a b (ht_tw ρ σ ψ) (ht_tw ρ σ ψ') =
        cyclotomicCharPow p σ 1 * ((σ : padicInertiaSubgroup p)⁻¹ • surfaceSystemForm p a b ψ ψ') := by
  classical
  intro ψ hψ ψ' hψ'
  obtain ⟨π, hπ, hrep⟩ := exists_dual_coordinates_of_surfSys hS
  set T : ((⊤ : Subgroup F) → ℂ_[p]) → (⊤ : Subgroup F) → ℂ_[p] :=
    fun f u => f (iso0_t (ρ σ (u : F))) with hT
  have hrel : ∀ j j', om p a b (fun z => π j (ρ σ z)) (fun z => π j' (ρ σ z)) =
      cyclotomicCharPadicInt₃ p σ * om p a b (π j) (π j') := fun j j' => hC σ (π j) (π j') (hπ j) (hπ j')
  have hTotalTermRep : ∀ f, isContinuousHomToCp p ⊤ f → ∀ u, T f u =
      ∑ j, f (Sum.elim a b j) * (rankOneBaseCp p).ι (π j (ρ σ (u : F))) := fun f hf u => hrep f hf _
  have hc : (rankOneBaseCp p).ι (cyclotomicCharPadicInt₃ p σ) = cyclotomicCharPow p σ 1 := by simp [cyclotomicCharPow]
  have E1 : intersectionFormCp p a b (T ψ) (T ψ') = cyclotomicCharPow p σ 1 * intersectionFormCp p a b ψ ψ' := by
    rw [intersectionFormCp_sum_left p a b (T ψ) (T ψ') _ _ (hTotalTermRep ψ hψ),
      intersectionFormCp_sum_left p a b ψ ψ' _ _ (hrep ψ hψ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intersectionFormCp_sum_right p a b _ (T ψ') _ _ (hTotalTermRep ψ' hψ'),
      intersectionFormCp_sum_right p a b _ ψ' _ _ (hrep ψ' hψ'), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have hio : intersectionFormCp p a b (fun u => (rankOneBaseCp p).ι (π j (ρ σ (u : F))))
        (fun u => (rankOneBaseCp p).ι (π j' (ρ σ (u : F)))) =
        (rankOneBaseCp p).ι (om p a b (fun z => π j (ρ σ z)) (fun z => π j' (ρ σ z))) :=
      intersectionFormCp_coe p a b (fun z => π j (ρ σ z)) (fun z => π j' (ρ σ z))
    rw [hio, intersectionFormCp_coe, hrel, map_mul, hc]
    ring
  have E2 : intersectionFormCp p a b (ht_tw ρ σ ψ) (ht_tw ρ σ ψ') =
      (σ : padicInertiaSubgroup p)⁻¹ • intersectionFormCp p a b (T ψ) (T ψ') := by
    unfold intersectionFormCp
    rw [padicInertia_smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inertia_smul_sub_Cp, padicInertia_smul_mul, padicInertia_smul_mul]
    rfl
  change intersectionFormCp p a b _ _ = _ * (_ • intersectionFormCp p a b _ _)
  rw [E2, E1, padicInertia_smul_mul, ht_fix]

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal.NodalWeights
