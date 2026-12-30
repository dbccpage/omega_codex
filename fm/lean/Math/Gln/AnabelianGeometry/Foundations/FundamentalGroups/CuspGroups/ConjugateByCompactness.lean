import Mathlib

noncomputable section

namespace PadicSections
namespace G

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem le_of_forall_sup_openNormal_eq (Z P : Subgroup G) [CompactSpace G] [TotallyDisconnectedSpace G]
    (hP : IsClosed (P : Set G))
    (h : ∀ H : Subgroup G, IsOpen (H : Set G) → H.Normal → Z ⊔ H = P ⊔ H) : Z ≤ P := by
  intro z hz
  by_contra hzP
  have hU : IsOpen ((fun g => z * g) ⁻¹' (P : Set G)ᶜ) :=
    hP.isOpen_compl.preimage (continuous_const_mul z)
  have h1 : (1 : G) ∈ (fun g => z * g) ⁻¹' (P : Set G)ᶜ := by simpa using hzP
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  have hz' : z ∈ P ⊔ H.toSubgroup := by
    rw [← h H.toSubgroup H.isOpen' H.isNormal']
    exact Subgroup.mem_sup_left hz
  haveI : H.toSubgroup.Normal := H.isNormal'
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hz'
  obtain ⟨p, hp, x, hx, hpx⟩ := hz'
  have hxi : x⁻¹ ∈ (H : Set G) := H.toSubgroup.inv_mem hx
  have := hH hxi
  simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe] at this
  apply this
  rw [← hpx, mul_inv_cancel_right]
  exact hp

theorem eq_of_forall_sup_openNormal_eq (Z P : Subgroup G) [CompactSpace G] [TotallyDisconnectedSpace G]
    (hZ : IsClosed (Z : Set G)) (hP : IsClosed (P : Set G))
    (h : ∀ H : Subgroup G, IsOpen (H : Set G) → H.Normal → Z ⊔ H = P ⊔ H) : Z = P :=
  le_antisymm (le_of_forall_sup_openNormal_eq Z P hP h)
    (le_of_forall_sup_openNormal_eq P Z hZ fun H hH hN => (h H hH hN).symm)

theorem comap_conj_sup_eq_of_mem (Z H : Subgroup G) [H.Normal] {x : G} (hx : x ∈ H) :
    Z.comap (MulAut.conj x).toMonoidHom ⊔ H = Z ⊔ H := by
  apply le_antisymm
  · refine sup_le (fun y hy => ?_) le_sup_right
    have hy' : x * y * x⁻¹ ∈ Z := hy
    have e : y = x⁻¹ * (x * y * x⁻¹) * x := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_right (H.inv_mem hx))
      (Subgroup.mem_sup_left hy')) (Subgroup.mem_sup_right hx)
  · refine sup_le (fun y hy => ?_) le_sup_right
    have hm : x⁻¹ * y * x ∈ Z.comap (MulAut.conj x).toMonoidHom := by
      show x * (x⁻¹ * y * x) * x⁻¹ ∈ Z
      have e : x * (x⁻¹ * y * x) * x⁻¹ = y := by group
      rw [e]; exact hy
    have e : y = x * (x⁻¹ * y * x) * x⁻¹ := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_right hx)
      (Subgroup.mem_sup_left hm)) (Subgroup.mem_sup_right (H.inv_mem hx))

theorem exists_comap_conj_eq_of_forall_openNormal [CompactSpace G] [TotallyDisconnectedSpace G] (Y P : Subgroup G)
    (hY : IsClosed (Y : Set G)) (hP : IsClosed (P : Set G))
    (h : ∀ H : Subgroup G, IsOpen (H : Set G) → H.Normal →
      ∃ σ : G, Y.comap (MulAut.conj σ).toMonoidHom ⊔ H = P ⊔ H) :
    ∃ σ : G, Y.comap (MulAut.conj σ).toMonoidHom = P := by
  let ι := {H : Subgroup G // IsOpen (H : Set G) ∧ H.Normal}
  let C : ι → Set G := fun H => {σ | Y.comap (MulAut.conj σ).toMonoidHom ⊔ H.1 = P ⊔ H.1}
  have hinv : ∀ (H : ι) (σ x : G), σ ∈ C H → x ∈ H.1 → σ * x ∈ C H := by
    intro H σ x hσ hx
    haveI := H.2.2
    show _ = _
    have e : Y.comap (MulAut.conj (σ * x)).toMonoidHom =
        (Y.comap (MulAut.conj σ).toMonoidHom).comap (MulAut.conj x).toMonoidHom := by
      ext y
      simp [Subgroup.mem_comap, MulAut.conj_apply, mul_assoc]
    rw [e, comap_conj_sup_eq_of_mem _ _ hx]
    exact hσ
  have hcl : ∀ H : ι, IsClosed (C H) := by
    intro H
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro σ hσ
    refine ⟨(fun y => σ⁻¹ * y) ⁻¹' (H.1 : Set G), ?_, ?_, ?_⟩
    · intro y hy hyC
      apply hσ
      have hm : y⁻¹ * σ ∈ H.1 := by
        have := H.1.inv_mem (show σ⁻¹ * y ∈ H.1 from hy)
        simpa [mul_inv_rev] using this
      have := hinv H y (y⁻¹ * σ) hyC hm
      simpa using this
    · exact H.2.1.preimage (continuous_const_mul σ⁻¹)
    · show σ⁻¹ * σ ∈ H.1
      rw [inv_mul_cancel]
      exact H.1.one_mem
  have hdir : Directed (· ⊇ ·) C := by
    intro H1 H2
    haveI := H1.2.2
    haveI := H2.2.2
    refine ⟨⟨H1.1 ⊓ H2.1, H1.2.1.inter H2.2.1, Subgroup.normal_inf_normal _ _⟩, ?_, ?_⟩
    · intro σ hσ
      have hσ' : Y.comap (MulAut.conj σ).toMonoidHom ⊔ (H1.1 ⊓ H2.1) = P ⊔ (H1.1 ⊓ H2.1) := hσ
      show _ = _
      calc Y.comap (MulAut.conj σ).toMonoidHom ⊔ H1.1
          = Y.comap (MulAut.conj σ).toMonoidHom ⊔ (H1.1 ⊓ H2.1) ⊔ H1.1 := by
            rw [sup_assoc, sup_eq_right.mpr (inf_le_left : H1.1 ⊓ H2.1 ≤ H1.1)]
        _ = P ⊔ (H1.1 ⊓ H2.1) ⊔ H1.1 := by rw [hσ']
        _ = P ⊔ H1.1 := by rw [sup_assoc, sup_eq_right.mpr (inf_le_left : H1.1 ⊓ H2.1 ≤ H1.1)]
    · intro σ hσ
      have hσ' : Y.comap (MulAut.conj σ).toMonoidHom ⊔ (H1.1 ⊓ H2.1) = P ⊔ (H1.1 ⊓ H2.1) := hσ
      show _ = _
      calc Y.comap (MulAut.conj σ).toMonoidHom ⊔ H2.1
          = Y.comap (MulAut.conj σ).toMonoidHom ⊔ (H1.1 ⊓ H2.1) ⊔ H2.1 := by
            rw [sup_assoc, sup_eq_right.mpr (inf_le_right : H1.1 ⊓ H2.1 ≤ H2.1)]
        _ = P ⊔ (H1.1 ⊓ H2.1) ⊔ H2.1 := by rw [hσ']
        _ = P ⊔ H2.1 := by rw [sup_assoc, sup_eq_right.mpr (inf_le_right : H1.1 ⊓ H2.1 ≤ H2.1)]
  have hne : ∀ H : ι, (C H).Nonempty := fun H => h H.1 H.2.1 H.2.2
  haveI : Nonempty ι := ⟨⟨⊤, by simp, inferInstance⟩⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun H => (hcl H).isCompact) hcl
  refine ⟨σ, eq_of_forall_sup_openNormal_eq _ _ ?_ hP ?_⟩
  · rw [Subgroup.coe_comap]
    have hc : Continuous (fun a : G => σ * a * σ⁻¹) := by fun_prop
    exact hY.preimage (hc.congr fun a => (MulAut.conj_apply σ a).symm)
  · intro H hH hN
    exact Set.mem_iInter.mp hσ ⟨H, hH, hN⟩

end G
end PadicSections
