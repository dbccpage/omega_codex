import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def crossedHomBasisRows {d r : ℕ} (b : Fin d → (⊤ : Subgroup F)) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ)
    (φ : Fin r → (⊤ : Subgroup F) → ℂ_[p]) : Fin (r + 1) → Fin d → ℂ_[p] :=
  Fin.snoc (α := fun _ => Fin d → ℂ_[p]) (fun i j => φ i (b j)) (fun j => (ψ (b j) : ℂ_[p]) - 1)

theorem psi1_Z (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p ⊤ ψ) :
    (fun v => (ψ v : ℂ_[p]) - 1) ∈ crossedHomSubmodule p ⊤ ψ := by
  refine ⟨(hψ.1.comp fun u : ℂ_[p]ˣ => (u : ℂ_[p]) - 1).continuous, fun v w => ?_⟩
  show (ψ (v * w) : ℂ_[p]) - 1 = ((ψ v : ℂ_[p]) - 1) + (ψ v : ℂ_[p]) * ((ψ w : ℂ_[p]) - 1)
  rw [map_mul, Units.val_mul]
  ring

variable [IsTopologicalGroup F] [CompactSpace F]

theorem crossedHomBasisRows_linearIndependent_and_span {d r : ℕ} {b : Fin d → (⊤ : Subgroup F)} (hb : IsFreeProPBasis p ⊤ d b)
    (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p ⊤ ψ) (hψ1 : ψ ≠ 1)
    {φ : Fin r → (⊤ : Subgroup F) → ℂ_[p]} (hφZ : ∀ i, φ i ∈ crossedHomSubmodule p ⊤ ψ)
    (hφli : ∀ c : Fin r → ℂ_[p], (∑ i, c i • φ i) ∈ coboundarySubmodule p ⊤ ψ → c = 0)
    (hφsp : ∀ f ∈ crossedHomSubmodule p ⊤ ψ, ∃ c : Fin r → ℂ_[p], f - ∑ i, c i • φ i ∈ coboundarySubmodule p ⊤ ψ) :
    LinearIndependent ℂ_[p] (crossedHomBasisRows b ψ φ) ∧ ⊤ ≤ Submodule.span ℂ_[p] (Set.range (crossedHomBasisRows b ψ φ)) := by
  classical
  have hVo : IsOpen ((⊤ : Subgroup F) : Set F) := isOpen_univ
  refine ⟨?_, fun c _ => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    set Φc : (⊤ : Subgroup F) → ℂ_[p] :=
      (∑ i, g (Fin.castSucc i) • φ i) + g (Fin.last r) • fun v => (ψ v : ℂ_[p]) - 1 with hΦc
    have hΦZ : Φc ∈ crossedHomSubmodule p ⊤ ψ := (crossedHomSubmodule p ⊤ ψ).add_mem
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφZ i))
      (Submodule.smul_mem _ _ (psi1_Z ψ hψ))
    have hΦb : ∀ j, Φc (b j) = 0 := by
      intro j
      have := congrFun hg j
      simp only [Fin.sum_univ_castSucc, crossedHomBasisRows, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply] at this
      simp only [hΦc, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact this
    have h0 : Φc = 0 := (AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.existsUnique_crossedHom_of_freeProPBasis hVo hb ψ hψ 0).unique ⟨hΦZ, hΦb⟩
      ⟨(crossedHomSubmodule p ⊤ ψ).zero_mem, fun _ => rfl⟩
    have hB : (∑ i, g (Fin.castSucc i) • φ i) ∈ coboundarySubmodule p ⊤ ψ := by
      refine Submodule.mem_span_singleton.mpr ⟨-g (Fin.last r), ?_⟩
      rw [hΦc] at h0
      rw [neg_smul]
      exact (eq_neg_of_add_eq_zero_left h0).symm
    have hc := hφli _ hB
    have hl : g (Fin.last r) = 0 := by
      obtain ⟨v, hv⟩ : ∃ v, ψ v ≠ 1 := by
        by_contra hne
        push Not at hne
        exact hψ1 (MonoidHom.ext hne)
      have h1 := congrFun h0 v
      have h2 : ∀ i, g (Fin.castSucc i) = 0 := fun i => congrFun hc i
      simp only [hΦc, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, zero_mul,
        Finset.sum_const_zero, zero_add, Pi.zero_apply] at h1
      have hv' : (ψ v : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hv (Units.val_eq_one.mp h))
      exact (mul_eq_zero.mp h1).resolve_right hv'
    intro a
    refine Fin.lastCases hl (fun i => congrFun hc i) a
  · obtain ⟨φ', ⟨hφ'Z, hφ'b⟩, -⟩ := AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.existsUnique_crossedHom_of_freeProPBasis hVo hb ψ hψ c
    obtain ⟨cc, hcc⟩ := hφsp φ' hφ'Z
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hcc
    refine (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).2 ⟨Fin.snoc (α := fun _ => ℂ_[p]) cc t, ?_⟩
    funext j
    have := congrFun ht (b j)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply] at this
    simp only [Fin.sum_univ_castSucc, crossedHomBasisRows, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    linear_combination this + hφ'b j

theorem homBasisValues_linearIndependent_and_span {d r : ℕ} {b : Fin d → (⊤ : Subgroup F)} (hb : IsFreeProPBasis p ⊤ d b)
    {φ : Fin r → (⊤ : Subgroup F) → ℂ_[p]} (hφZ : ∀ i, φ i ∈ crossedHomSubmodule p ⊤ 1)
    (hφsp : ∀ f ∈ crossedHomSubmodule p ⊤ 1, ∃ c : Fin r → ℂ_[p], f - ∑ i, c i • φ i ∈ coboundarySubmodule p ⊤ 1)
    (hφli : ∀ c : Fin r → ℂ_[p], (∑ i, c i • φ i) ∈ coboundarySubmodule p ⊤ 1 → c = 0) (hψ : IsPPowerOrderChar p (⊤ : Subgroup F) 1) :
    LinearIndependent ℂ_[p] (fun i j => φ i (b j)) ∧
      ⊤ ≤ Submodule.span ℂ_[p] (Set.range fun i j => φ i (b j)) := by
  classical
  have hVo : IsOpen ((⊤ : Subgroup F) : Set F) := isOpen_univ
  have hB0 : ∀ f ∈ coboundarySubmodule p (⊤ : Subgroup F) 1, f = 0 := by
    intro f hf
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hf
    funext v
    simp
  refine ⟨?_, fun c _ => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hΦZ : (∑ i, g i • φ i) ∈ crossedHomSubmodule p ⊤ 1 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφZ i)
    have hΦb : ∀ j, (∑ i, g i • φ i) (b j) = 0 := by
      intro j
      have := congrFun hg j
      simpa [Finset.sum_apply] using this
    have h0 : (∑ i, g i • φ i) = 0 := (AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.existsUnique_crossedHom_of_freeProPBasis hVo hb 1 hψ 0).unique ⟨hΦZ, hΦb⟩
      ⟨(crossedHomSubmodule p ⊤ 1).zero_mem, fun _ => rfl⟩
    exact congrFun (hφli g (by rw [h0]; exact Submodule.zero_mem _))
  · obtain ⟨φ', ⟨hφ'Z, hφ'b⟩, -⟩ := AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.existsUnique_crossedHom_of_freeProPBasis hVo hb 1 hψ c
    obtain ⟨cc, hcc⟩ := hφsp φ' hφ'Z
    have h0 := sub_eq_zero.mp (hB0 _ hcc)
    refine (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).2 ⟨cc, ?_⟩
    funext j
    rw [← hφ'b j, h0]
    simp [Finset.sum_apply]
end

end
end AbsoluteGrothendieck.DeterminantFactorization.De
