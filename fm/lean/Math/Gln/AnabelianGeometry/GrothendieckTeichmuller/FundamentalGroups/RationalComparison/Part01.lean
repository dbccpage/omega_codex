import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace PadicSections.GrothendieckTeichmullerTheory.R

private lemma openNormalSubgroup_inv_mul_mem_nhds {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (U : OpenNormalSubgroup A) (a : A) : {b : A | a⁻¹ * b ∈ U} ∈ nhds a := by
  have ho : IsOpen {b : A | a⁻¹ * b ∈ U} :=
    U.isOpen.preimage (continuous_const.mul continuous_id)
  exact ho.mem_nhds (by simp)

private lemma exists_inv_mul_mem_of_inv_mul_mem {A : Type} [Group A] (U : Subgroup A) (N : Set A) (a b : A)
    (hab : a⁻¹ * b ∈ U) : (∃ y ∈ N, y⁻¹ * a ∈ U) → ∃ y ∈ N, y⁻¹ * b ∈ U := by
  rintro ⟨y, hy, h⟩
  refine ⟨y, hy, ?_⟩
  have := U.mul_mem h hab
  simpa [mul_assoc] using this

private lemma isClosed_setOf_exists_inv_mul_mem {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (U : OpenNormalSubgroup A) (N : Set A) : IsClosed {a : A | ∃ y ∈ N, y⁻¹ * a ∈ U} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  filter_upwards [openNormalSubgroup_inv_mul_mem_nhds U a] with b hb hbT
  apply ha
  have hba : b⁻¹ * a ∈ (U : Subgroup A) := by
    have := (U : Subgroup A).inv_mem hb
    simpa using this
  exact exists_inv_mul_mem_of_inv_mul_mem (U : Subgroup A) N b a hba hbT

private lemma exists_openNormalSubgroup_le_of_finset {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (u : Finset (OpenNormalSubgroup A)) : ∃ U0 : OpenNormalSubgroup A, ∀ U ∈ u, U0 ≤ U := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    exact ⟨{ toSubgroup := ⊤, isOpen' := isOpen_univ, isNormal' := inferInstance }, by simp⟩
  | insert V u _ ih =>
    obtain ⟨U0, h0⟩ := ih
    refine ⟨U0 ⊓ V, ?_⟩
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact inf_le_right
    · exact inf_le_left.trans (h0 U hU)

theorem profiniteCompactness_holds : ProfiniteCompactness := by
  intro A C Q _ _ _ _ S F N hS hF hN hU
  classical
  let T : OpenNormalSubgroup A → Set C := fun U => ⋂ q, F q ⁻¹' {a : A | ∃ y ∈ N, y⁻¹ * a ∈ U}
  have hT : ∀ U, IsClosed (T U) := fun U =>
    isClosed_iInter fun q => (isClosed_setOf_exists_inv_mul_mem U N).preimage (hF q)
  have hfin : ∀ u : Finset (OpenNormalSubgroup A), (S ∩ ⋂ U ∈ u, T U).Nonempty := by
    intro u
    obtain ⟨U0, h0⟩ := exists_openNormalSubgroup_le_of_finset u
    obtain ⟨c, hc, hcq⟩ := hU U0
    refine ⟨c, hc, Set.mem_iInter₂.mpr fun U hU => Set.mem_iInter.mpr fun q => ?_⟩
    obtain ⟨y, hy, h⟩ := hcq q
    exact ⟨y, hy, h0 U hU h⟩
  obtain ⟨c, hc, hcT⟩ := hS.inter_iInter_nonempty T hT hfin
  refine ⟨c, hc, fun q => ?_⟩
  by_contra ha
  have hopen : IsOpen {w : A | F q c * w ∈ Nᶜ} :=
    hN.isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨U, hUsub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen
    (by simpa using ha)
  have hcU : c ∈ T U := Set.mem_iInter.mp hcT U
  obtain ⟨y, hy, h⟩ := Set.mem_iInter.mp hcU q
  have hinv : (F q c)⁻¹ * y ∈ (U : Set A) := by
    have := (U : Subgroup A).inv_mem h
    rw [mul_inv_rev, inv_inv] at this
    exact this
  have := hUsub hinv
  simp at this
  exact this hy

end PadicSections.GrothendieckTeichmullerTheory.R
