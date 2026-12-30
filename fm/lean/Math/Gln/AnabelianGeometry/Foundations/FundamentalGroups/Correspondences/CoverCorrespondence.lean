import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Correspondences.OpenPreimage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Correspondences.GraphOverCover

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

theorem correspondence_graphOverCover [Fact p.Prime] [CharP K p] {X Y Y' X' : Cv K} {C : Subgroup (HE.GK K × HE.GK K)}
    (hC : Cor p l X Y C) (hY' : FiniteDimensional K Y'.F) (hNn : GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y')
    {H : Subgroup (HE.GK K)} (hHo : IsOpen (H : Set (HE.GK K)))
    (hG1 : ∀ g, g ∈ H ↔ ∃ a ∈ Y'.G, (g, a) ∈ C) (hA : ∀ g a, g ∈ H → (g, a) ∈ C → a ∈ Y'.G)
    (hXG : X'.G = H)
    (hS : ∀ w, Gd X'.F X'.S w → ∀ i ∈ X'.G, HE.InertAt i w → (i, (1 : HE.GK K)) ∈ GraphOverCover p l C H Y' hA) :
    Cor p l X' Y' (GraphOverCover p l C H Y' hA) := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  set C' := GraphOverCover p l C H Y' hA with hC'
  refine ⟨?_, ?_, ?_, ?_, ?_, hS⟩
  · have e : (C' : Set (HE.GK K × HE.GK K)) = (fun x : (HE.GK K × HE.GK K) × HE.GK K => (x.1.1, x.1.2 * x.2)) ''
        (((C : Set (HE.GK K × HE.GK K)) ∩ Prod.fst ⁻¹' (H : Set (HE.GK K))) ×ˢ GeometricProLKernelSet p l Y') := by
      ext q
      constructor
      · rintro ⟨hq1, a, ha, hn⟩
        exact ⟨((q.1, a), a⁻¹ * q.2), ⟨⟨ha, hq1⟩, hn⟩, Prod.ext rfl (mul_inv_cancel_left a q.2)⟩
      · rintro ⟨⟨⟨g, a⟩, n⟩, ⟨⟨ha, hg⟩, hn⟩, rfl⟩
        refine ⟨hg, a, ha, ?_⟩
        change a⁻¹ * (a * n) ∈ GeometricProLKernelSet p l Y'
        rw [inv_mul_cancel_left]; exact hn
    rw [e]
    have hHc : IsClosed (H : Set (HE.GK K)) := Subgroup.isClosed_of_isOpen H hHo
    refine (((hC.1.inter (hHc.preimage continuous_fst)).isCompact.prod
      (isClosed_geometricProLKernelSet p l Y').isCompact).image ?_).isClosed
    exact (continuous_fst.fst).prodMk (continuous_fst.snd.mul continuous_snd)
  · intro g
    rw [hXG]
    constructor
    · intro hg
      obtain ⟨a, _, ha⟩ := (hG1 g).1 hg
      refine ⟨a, hg, a, ha, ?_⟩
      change a⁻¹ * a ∈ GeometricProLKernelSet p l Y'
      rw [inv_mul_cancel]; exact one_mem_geometricProLKernelSet p l Y'
    · rintro ⟨g', hg', _⟩; exact hg'
  · rintro q ⟨hq1, a, ha, hn⟩
    have e : q.2 = a * (a⁻¹ * q.2) := (mul_inv_cancel_left a q.2).symm
    have haY := hA _ _ hq1 ha
    refine ⟨?_, fun c hc => ?_⟩
    · rw [e]; exact Y'.G.mul_mem haY (mem_group_of_mem_geometricProLKernelSet p l hY' hn)
    · rw [(hC.2.2.1 _ ha).2 c hc, e, AlgEquiv.mul_apply, fixes_constants_of_mem_geometricProLKernelSet p l hY' hn c hc]
  · have hT1 : IsOpen (((C ⊓ H.prod (⊤ : Subgroup (HE.GK K))).map (MonoidHom.snd (HE.GK K) (HE.GK K)) :
        Subgroup (HE.GK K)) : Set (HE.GK K)) := by
      apply isOpen_map_inf_of_isOpen C _ _ continuous_snd hC.1 _ (isOpen_map_snd_correspondence p l hC)
      rw [Subgroup.coe_prod]; exact hHo.prod isOpen_univ
    have hle : (C ⊓ H.prod (⊤ : Subgroup (HE.GK K))).map (MonoidHom.snd (HE.GK K) (HE.GK K)) ≤
        C'.map (MonoidHom.snd (HE.GK K) (HE.GK K)) := by
      rintro y ⟨q, ⟨hq, hqH, -⟩, rfl⟩
      refine ⟨q, ⟨hqH, q.2, hq, ?_⟩, rfl⟩
      rw [inv_mul_cancel]; exact one_mem_geometricProLKernelSet p l Y'
    have e : {g' | ∃ g, (g, g') ∈ C'} = ((C'.map (MonoidHom.snd (HE.GK K) (HE.GK K)) :
        Subgroup (HE.GK K)) : Set (HE.GK K)) := by
      ext g'
      simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe, MonoidHom.coe_snd]
      constructor
      · rintro ⟨g, hg⟩; exact ⟨(g, g'), hg, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨q.1, hq⟩
    rw [e]
    exact Subgroup.isOpen_mono hle hT1
  · intro g'
    constructor
    · rintro ⟨-, a, ha, hn⟩
      have ha' : a ∈ GeometricProLKernelSet p l Y' := hNn ((hC.2.2.2.2.1 a).1 ha)
      have e : g' = a * (a⁻¹ * g') := (mul_inv_cancel_left a g').symm
      rw [e]; exact mul_mem_geometricProLKernelSet p l ha' hn
    · intro hg'
      refine ⟨H.one_mem, 1, C.one_mem, ?_⟩
      change (1 : HE.GK K)⁻¹ * g' ∈ GeometricProLKernelSet p l Y'
      rw [inv_one, one_mul]; exact hg'

end AffineCurveCorrespondences
end G
end PadicSections
