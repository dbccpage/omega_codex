import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelGraphLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.MarkedExtensionTwoLevels.ConjugateSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.CharacterLifting

namespace AbsoluteGrothendieck.VertexKernelTriviality.Bd
open AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem bd_op_mono {N2 N1 : Subgroup F} (h : N2 ≤ N1) : LevelTreeComparison.Op p N2 ≤ LevelTreeComparison.Op p N1 := by
  intro y hy
  obtain ⟨hy2, hV⟩ := mem_memProPResidual_iff.1 hy
  refine mem_memProPResidual_iff.2 ⟨h hy2, fun V h1 h2 ⟨a, h3⟩ => ?_⟩
  have hc : Continuous (Subgroup.inclusion h) := Continuous.subtype_mk continuous_subtype_val _
  refine hV (V.comap (Subgroup.inclusion h)) (h1.comap _) (h2.preimage hc) ?_
  rw [Subgroup.index_comap]
  have hd := Subgroup.relIndex_dvd_index_of_normal V (Subgroup.inclusion h).range
  rw [h3] at hd
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hd
  exact ⟨b, hb⟩

omit [Fact p.Prime] in
theorem bd_op_of {N : Subgroup F} {y : F} (hy : y ∈ LevelTreeComparison.Op p N) : VertexKernelTriviality.MemProPResidual p N y := by
  intro U h1 h2 h3 h4
  obtain ⟨hyN, hV⟩ := mem_memProPResidual_iff.1 hy
  have hn : (U.subgroupOf N).Normal := ⟨fun u hu g => by
    rw [Subgroup.mem_subgroupOf] at hu ⊢
    exact conj_mem_of_mem_normaliser₃ (h3 g.2) hu⟩
  exact hV (U.subgroupOf N) hn (h1.preimage continuous_subtype_val) h4

omit [Fact p.Prime] in
theorem bd_op_to {N : Subgroup F} (hN : IsOpen (N : Set F)) {y : F} (hy : VertexKernelTriviality.MemProPResidual p N y) : y ∈ LevelTreeComparison.Op p N := by
  have hyN : y ∈ N := hy N hN le_rfl (le_normaliser_self N) ⟨0, by simp⟩
  refine mem_memProPResidual_iff.2 ⟨hyN, fun V h1 h2 h3 => ?_⟩
  have e : (V.map N.subtype).subgroupOf N = V := Subgroup.comap_map_eq_self_of_injective N.subtype_injective V
  have : y ∈ V.map N.subtype := by
    refine hy _ (hN.isOpenMap_subtype_val _ h2) (Subgroup.map_subtype_le V) (le_normaliser_of_conj_mem₂ ?_) (by
      unfold Subgroup.relIndex
      rwa [e])
    rintro g hg _ ⟨u, hu, rfl⟩
    exact ⟨_, h1.conj_mem u hu ⟨g, hg⟩, rfl⟩
  rw [← e]
  exact this

theorem bd_op_eq [CompactSpace F] [TotallyDisconnectedSpace F] {U N : OpenSubgroup F} (h : Nle U N) (hp : HasPrimePowerIndex p U N) :
    LevelTreeComparison.Op p (N : Subgroup F) = LevelTreeComparison.Op p (U : Subgroup F) := by
  refine le_antisymm (fun y hy => bd_op_to U.isOpen fun W h1 h2 h3 ⟨b, hb⟩ => ?_) (bd_op_mono h.1)
  obtain ⟨M, hM, hW⟩ := CharacterCentralisers.exists_primePow_index_subgroup_le_of_pow_mem (l := p) (N := N) (A := N) (M := U) ⟨le_rfl, le_normaliser_self _⟩ ⟨h, h.1, hp⟩ W h1 h2 b
    fun s hs => by rw [← hb]; exact pow_relIndex_mem_of_le_normaliser h3 hs
  exact hW (bd_op_of hy M M.isOpen hM.1.1 hM.1.2 hM.2.2)

theorem bd_im_im {T : SubgroupTreeData F} {n : ℕ} {x : Fin n → F} {g : ℕ} {N3 N2 N1 : Subgroup F} (a3 : T.Ax1 p x g N3)
    (b : T.Ax2 p x N3 N2) (h21 : N2 ≤ N1) (n2 : N1 ≤ SubgroupNormaliser N2) (n3 : N1 ≤ SubgroupNormaliser N3) {V : Subgroup F} (hV : V ∈ T.VertexSubgroups N3)
    (hI : Im p N2 V ∈ T.VertexSubgroups N2) : Im p N1 (Im p N2 V) = Im p N1 V := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rintro s ⟨hs, hs'⟩
    obtain ⟨o, ho, e⟩ := b.orb V hV (cj s V) (a3.eqV s (n3 hs) V hV) hI (by
      rw [MarkedExtensionTwoLevels.Im_cj_eq_cj_Im p (n2 hs), mem_Nm_iff_cj_eq.1 hs'])
    have h1 : o⁻¹ * s ∈ N1 ⊓ SubgroupNormaliser V := ⟨N1.mul_mem (N1.inv_mem (h21 (memProPResidual_le ho))) hs, mem_Nm_iff_cj_eq.2 (by
      rw [cj_mul_eq_cj_cj, e, cj_inv_cj_eq_self])⟩
    have h2 : o * (o⁻¹ * s) ∈ Im p N1 V :=
      (Im p N1 V).mul_mem (Subgroup.mem_sup_right (bd_op_mono h21 ho)) (Subgroup.mem_sup_left h1)
    simpa using h2
  · refine sup_le_sup_right ?_ _
    rintro s ⟨hs, hs'⟩
    exact ⟨hs, mem_Nm_iff_cj_eq.2 (by rw [← MarkedExtensionTwoLevels.Im_cj_eq_cj_Im p (n2 hs), mem_Nm_iff_cj_eq.1 hs'])⟩

end
end AbsoluteGrothendieck.VertexKernelTriviality.Bd
