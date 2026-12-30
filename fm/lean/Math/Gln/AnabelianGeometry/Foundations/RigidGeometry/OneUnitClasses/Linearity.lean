import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.PadicVectorSpace
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
variable {K K' : Type} [NormedCommRing K] [NormedCommRing K']

theorem exists_induced_classMap_filtered (C : Ce K) (C' : Ce K') (φ : K →+* K') (hφ : C.IsContractingMorphism C' φ) :
    ∃ ψ : C.Q →+ C'.Q, (∀ u, IsUnit u → ψ (C.cl u) = C'.cl (φ u)) ∧ ∀ ρ, ∀ g ∈ C.G ρ, ψ g ∈ C'.G ρ := by
  let f0 : Additive Kˣ →+ Additive K'ˣ := MonoidHom.toAdditive (Units.map φ.toMonoidHom)
  have hU : ∀ u : K, U1 u → U1 (φ u) ∧ ‖φ u - 1‖ ≤ ‖u - 1‖ := by
    intro u hu
    have : ‖φ u - 1‖ ≤ ‖u - 1‖ := by rw [← map_one φ, ← map_sub]; exact (hφ _).1
    exact ⟨lt_of_le_of_lt this hu, this⟩
  have hle : AddSubgroup.closure {u : Additive Kˣ | U1 (u.toMul : K) ∧ ((u.toMul : K) ∈ C.A ∨ (u.toMul : K) ∈ C.B)} ≤
      (AddSubgroup.closure {u : Additive K'ˣ | U1 (u.toMul : K') ∧ ((u.toMul : K') ∈ C'.A ∨ (u.toMul : K') ∈ C'.B)}).comap f0 := by
    rw [AddSubgroup.closure_le]
    intro u hu
    refine AddSubgroup.subset_closure ⟨(hU _ hu.1).1, ?_⟩
    rcases hu.2 with h | h
    · exact Or.inl ((hφ _).2.1 h)
    · exact Or.inr ((hφ _).2.2 h)
  let ψ : C.Q →+ C'.Q := QuotientAddGroup.map _ _ f0 hle
  have hcl : ∀ u, IsUnit u → ψ (C.cl u) = C'.cl (φ u) := by
    intro u hu
    unfold Ce.cl
    rw [dif_pos hu, dif_pos (hu.map φ)]
    simp only [ψ, QuotientAddGroup.map_mk]
    show (QuotientAddGroup.mk (Additive.ofMul (Units.map (φ : K →* K') hu.unit)) : C'.Q) = _
    exact congrArg _ (congrArg _ (Units.ext rfl))
  refine ⟨ψ, hcl, fun ρ g hg => ?_⟩
  have : C.G ρ ≤ (C'.G ρ).comap ψ := by
    rw [Ce.G, AddSubgroup.closure_le]
    rintro _ ⟨u, ⟨hu1, hur⟩, rfl⟩
    by_cases hu : IsUnit u
    · show ψ (C.cl u) ∈ C'.G ρ
      rw [hcl u hu]
      exact AddSubgroup.subset_closure ⟨φ u, ⟨(hU u hu1).1, (hU u hu1).2.trans hur⟩, rfl⟩
    · show ψ (C.cl u) ∈ C'.G ρ
      unfold Ce.cl
      rw [dif_neg hu, map_zero]; exact zero_mem _
  exact this hg

theorem compatibleSeq_map_padic_smul (h1 : N1) (h2 : N2) (C : Ce K) (C' : Ce K') {l : ℕ} [hl : Fact l.Prime]
    (hll : ‖(l : K)‖ < 1) (hll' : ‖(l : K')‖ < 1) [Module ℚ_[l] (C.Z l)] [Module ℚ_[l] (C'.Z l)]
    (φ : C.Z l →+ C'.Z l) (hm : C.IsFilteredModule l) (hm' : C'.IsFilteredModule l) (hct : C.IsRadiusContinuous C' φ) (c : ℚ_[l]) (x : C.Z l) :
    φ (c • x) = c • φ x := by
  obtain ⟨ρ, hρ, ρ', hρ', hφ⟩ := hct
  rw [← sub_eq_zero]
  refine compatibleSeq_eq_of_sub_mem_filtration h2 C' hl.out hll' (le_max_right ρ' 0) (max_lt hρ' one_pos) _ 0 fun n => ?_
  rw [compatibleSeq_component_zero, sub_zero]
  obtain ⟨k, hk⟩ := exists_prime_pow_nsmul_mem_filtration h1 C hl.out hll hρ _ (x.1 n).2
  have hlk : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
  obtain ⟨q, hq⟩ := Padic.rat_dense l c (norm_pos_iff.2 hlk)
  obtain ⟨d, hd1, hc⟩ : ∃ d : ℚ_[l], ‖d‖ ≤ 1 ∧ c = (q : ℚ_[l]) + (l : ℚ_[l]) ^ k * d := by
    refine ⟨(c - q) * ((l : ℚ_[l]) ^ k)⁻¹, ?_, ?_⟩
    · rw [norm_mul, norm_inv]
      exact (div_le_one (norm_pos_iff.2 hlk)).2 hq.le
    · field_simp; ring
  have hsm : ∀ {M : Type} [AddCommGroup M] [Module ℚ_[l] M] (w : M), ((l : ℚ_[l]) ^ k) • w = (l ^ k) • w := by
    intro M _ _ w
    rw [show (l : ℚ_[l]) ^ k = ((l ^ k : ℕ) : ℚ_[l]) by push_cast; rfl, Nat.cast_smul_eq_nsmul]
  have a1 : c • x = (q : ℚ_[l]) • x + l ^ k • (d • x) := by rw [hc, add_smul, mul_smul, hsm]
  have a2 : c • φ x = (q : ℚ_[l]) • φ x + l ^ k • (d • φ x) := by rw [hc, add_smul, mul_smul, hsm]
  have a3 : φ ((q : ℚ_[l]) • x) = (q : ℚ_[l]) • φ x := map_ratCast_smul φ ℚ_[l] ℚ_[l] q x
  have e : φ (c • x) - c • φ x = φ (d • (l ^ k • x)) - d • φ (l ^ k • x) := by
    rw [a1, a2, smul_comm d (l ^ k) x]
    simp only [map_add, map_nsmul, a3, smul_comm d (l ^ k) (φ x)]
    abel
  rw [e, compatibleSeq_component_sub]
  have g0 : C.at (l ^ k • x) n ∈ C.G ρ := by rw [compatibleSeq_component_nsmul]; exact hk
  refine class_filtration_mono C' (le_max_left ρ' 0) (sub_mem (hφ _ n (hm d _ n ρ hd1 g0)) (hm' d _ n ρ' hd1 (hφ _ n g0)))

theorem compatibleSeqPadicLinearity_holds (h1 : N1) (h2 : N2) : N4 := by
  intro l _ K _ C hll
  refine ⟨⟨CompatibleSeqPadicModule C h1 h2 hll, compatibleSeqPadicModule_spec C h1 h2 hll⟩, fun K' _ C' hll' =>
    ⟨fun φ hφ => exists_induced_classMap_filtered C C' φ hφ, ?_⟩⟩
  intro _ _ φ hm hm' hct c x
  exact compatibleSeq_map_padic_smul h1 h2 C C' hll hll' φ hm hm' hct c x
