import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.FieldStatement

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

def datumTrivialCentre : Prop :=
  ∀ l : ℕ, l.Prime → ∀ D : SdDatum l, cntAx D → ∀ w : D.E, (∀ x, w * x = x * w) → w = 1

theorem exists_open_normal_le_of_isOpen₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ H := by
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨H.normalCore, inferInstance, ?_, Subgroup.normalCore_le H⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H.normalCore_isClosed (Subgroup.isClosed_of_isOpen H hH))

theorem isOpen_map_subgroup_of_surjective₂ {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    (f : G →* K) (hf : Continuous f) (hs : Function.Surjective f) (W : Subgroup G)
    (hW : IsOpen (W : Set G)) : IsOpen ((W.map f : Subgroup K) : Set K) := by
  have : Finite (G ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (W.map f).FiniteIndex := by
    constructor
    intro h0
    have hd := Subgroup.index_map_dvd (H := W) hs
    rw [h0, zero_dvd_iff] at hd
    exact Subgroup.FiniteIndex.index_ne_zero hd
  apply Subgroup.isOpen_of_isClosed_of_finiteIndex
  have hc : IsCompact (W : Set G) := (Subgroup.isClosed_of_isOpen W hW).isCompact
  rw [Subgroup.coe_map]
  exact (hc.image hf).isClosed

theorem exists_open_normal_eq_zero_of_commutator_mem (D : SdDatum l) (ctr : ∀ w : D.E, (∀ x, w * x = x * w) → w = 1)
    {n : ℕ} (ep : D.E → ZMod n) (hep : IsLocallyConstant ep) (h1 : ep 1 = 0) :
    ∃ U0 : Subgroup D.E, U0.Normal ∧ IsOpen (U0 : Set D.E) ∧
      ∀ z : D.E, (∀ y, z * y * z⁻¹ * y⁻¹ ∈ U0) → ep z = 0 := by
  let ι := {U : Subgroup D.E // U.Normal ∧ IsOpen (U : Set D.E)}
  have : Nonempty ι := ⟨⟨⊤, inferInstance, by simp⟩⟩
  let t : ι → Set D.E := fun U => {z | ∀ y, z * y * z⁻¹ * y⁻¹ ∈ U.1}
  have hO : IsOpen {x : D.E | ep x = 0} := hep.isOpen_fiber 0
  have hs : IsCompact ({x : D.E | ep x = 0}ᶜ) := hO.isClosed_compl.isCompact
  have htc : ∀ i, IsClosed (t i) := by
    intro i
    have : t i = ⋂ y : D.E, (fun z => z * y * z⁻¹ * y⁻¹) ⁻¹' (i.1 : Set D.E) := by
      ext z; simp [t]
    rw [this]
    refine isClosed_iInter fun y => ?_
    exact (Subgroup.isClosed_of_isOpen i.1 i.2.2).preimage (by fun_prop)
  have hst : ({x : D.E | ep x = 0}ᶜ ∩ ⋂ i, t i) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hall
    apply hz
    show ep z = 0
    have hc : ∀ y, z * y * z⁻¹ * y⁻¹ = 1 := by
      intro y
      by_contra hne
      obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (isOpen_compl_singleton (x := z * y * z⁻¹ * y⁻¹)) (by simpa [eq_comm] using hne)
      have hm : ∀ y, z * y * z⁻¹ * y⁻¹ ∈ H.toSubgroup := hall ⟨H.toSubgroup, inferInstance, H.isOpen⟩
      exact hH (hm y) rfl
    have hz1 : z = 1 := ctr z fun x => by
      have := hc x
      calc z * x = (z * x * z⁻¹ * x⁻¹) * x * z := by group
        _ = x * z := by rw [this]; group
    rw [hz1, h1]
  have hdt : Directed (· ⊇ ·) t := by
    intro i j
    have := i.2.1
    have := j.2.1
    refine ⟨⟨i.1 ⊓ j.1, inferInstance, i.2.2.inter j.2.2⟩, ?_, ?_⟩
    · intro z hz y; exact (hz y).1
    · intro z hz y; exact (hz y).2
  obtain ⟨i, hi⟩ := hs.elim_directed_family_closed t htc (Set.disjoint_iff_inter_eq_empty.2 hst) hdt
  refine ⟨i.1, i.2.1, i.2.2, fun z hz => ?_⟩
  by_contra hne
  have : z ∈ ({x : D.E | ep x = 0}ᶜ ∩ t i) := ⟨hne, hz⟩
  rw [hi.inter_eq] at this
  exact this

theorem map_one_eq_zero_of_isInvariantAdditiveResidue (D : SdDatum l) {n : ℕ} (ep : D.E → ZMod n) (hep : isInvariantAdditiveResidue D ep) :
    ep 1 = 0 := by
  have h := hep.2.1 1 (one_mem _) 1 (one_mem _)
  simp only [mul_one] at h
  have : ep 1 + 0 = ep 1 + ep 1 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

theorem invariantResidue_aut_eq (D : SdDatum l) {n : ℕ} (ep : D.E → ZMod n) (hep : isInvariantAdditiveResidue D ep)
    (φ : D.E →* D.E) (hφ : Continuous φ) (hd : ∃ w : D.E, φ D.de = w * D.de * w⁻¹) :
    ∀ x ∈ sdJ D, φ x ∈ sdJ D ∧ ep (φ x) = ep x := by
  have h1 := map_one_eq_zero_of_isInvariantAdditiveResidue D ep hep
  have hinv : ∀ x ∈ sdJ D, ep x⁻¹ = - ep x := by
    intro x hx
    have h := hep.2.1 x hx x⁻¹ (inv_mem hx)
    rw [mul_inv_cancel, h1] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  let T : Subgroup D.E :=
    { carrier := {x | x ∈ sdJ D ∧ φ x ∈ sdJ D ∧ ep (φ x) = ep x}
      mul_mem' := by
        rintro a b ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩
        refine ⟨mul_mem ha hb, by rw [map_mul]; exact mul_mem ha' hb', ?_⟩
        rw [map_mul, hep.2.1 _ ha' _ hb', hep.2.1 _ ha _ hb, ha'', hb'']
      one_mem' := by simp [one_mem]
      inv_mem' := by
        rintro a ⟨ha, ha', ha''⟩
        refine ⟨inv_mem ha, by rw [map_inv]; exact inv_mem ha', ?_⟩
        rw [map_inv, hinv _ ha', hinv _ ha, ha''] }
  have hTn : T.Normal := by
    constructor
    rintro a ⟨ha, ha', ha''⟩ g
    refine ⟨(sdJ_normal D).conj_mem a ha g, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv]; exact (sdJ_normal D).conj_mem _ ha' _
    · rw [map_mul, map_mul, map_inv, hep.2.2.1 _ _ ha', hep.2.2.1 _ _ ha, ha'']
  have hde : D.de ∈ T := by
    have hJ : D.de ∈ sdJ D :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
    obtain ⟨w, hw⟩ := hd
    refine ⟨hJ, ?_, ?_⟩
    · rw [hw]; exact (sdJ_normal D).conj_mem _ hJ _
    · rw [hw, hep.2.2.1 _ _ hJ]
  have hTc : IsClosed (T : Set D.E) := by
    have hJc : IsClosed (sdJ D : Set D.E) := Subgroup.isClosed_topologicalClosure _
    have hlc : IsLocallyConstant fun x => decide (ep (φ x) = ep x) :=
      IsLocallyConstant.comp₂ (hep.1.comp_continuous hφ) hep.1 (fun a b => decide (a = b))
    have : (T : Set D.E) = (sdJ D : Set D.E) ∩ (φ ⁻¹' (sdJ D : Set D.E) ∩
        (fun x => decide (ep (φ x) = ep x)) ⁻¹' {true}) := by
      ext x; simp [T]
    rw [this]
    exact hJc.inter ((hJc.preimage hφ).inter (hlc.isClosed_fiber true))
  have hle : sdJ D ≤ T :=
    Subgroup.topologicalClosure_minimal _
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hde)) hTc
  intro x hx
  exact (hle hx).2

end G
end PadicSections

end
