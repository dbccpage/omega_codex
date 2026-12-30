import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.LevelTreeComparison.Ba

theorem fd_mem_nz {F : Type} [Group F] {X : Subgroup F} {s : F} :
    s ∈ nz X ↔ (∀ a ∈ X, s * a * s⁻¹ ∈ X) ∧ ∀ a ∈ X, s⁻¹ * a * s⁻¹⁻¹ ∈ X :=
  ⟨fun h => ⟨fun _ ha => conj_mem_of_mem_normaliser₂ h ha, fun _ ha => conj_mem_of_mem_normaliser₂ (inv_mem h) ha⟩, fun h =>
    Subgroup.mem_normalizer_iff.2 fun a => ⟨h.1 a, fun ha => by simpa [mul_assoc] using h.2 _ ha⟩⟩

theorem fd_nz_closed {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {X : Subgroup F}
    (hX : IsClosed (X : Set F)) : IsClosed (nz X : Set F) := by
  have e : (nz X : Set F) = (⋂ a ∈ X, (fun s : F => s * a * s⁻¹) ⁻¹' X) ∩ ⋂ a ∈ X, (fun s : F => s⁻¹ * a * s⁻¹⁻¹) ⁻¹' X :=
    Set.ext fun s => by simp only [SetLike.mem_coe, fd_mem_nz, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
  rw [e]
  exact (isClosed_biInter fun a _ => hX.preimage (by fun_prop)).inter
    (isClosed_biInter fun a _ => hX.preimage (by fun_prop))

variable {p : ℕ} [Fact p.Prime]

theorem centraliserModProPResidual_le_normaliser {F : Type} [Group F] [TopologicalSpace F] {N V Y : Subgroup F}
    (h : ∀ s : F, s ∈ CentraliserModProPResidual₂ p N V ↔ CentralisesModProPResidual p N V s) (h1 : Op p N ≤ Y) (h2 : Y ≤ V) : CentraliserModProPResidual₂ p N V ≤ nz Y := by
  have key : ∀ s ∈ CentraliserModProPResidual₂ p N V, ∀ a ∈ Y, s * a * s⁻¹ ∈ Y := fun s hs a ha => by
    simpa using mul_mem (h1 (((h s).1 hs).2 a (h2 ha))) ha
  exact fun s hs => fd_mem_nz.2 ⟨key s hs, key _ (inv_mem hs)⟩

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N : Subgroup π.ker}

theorem conj_mem_levelEdges_of_mem {C : Subgroup π.ker} (h : C ∈ LevelEdges π x N) {u : π.ker} (hu : u ∈ N) : cj u C ∈ LevelEdges π x N := by
  obtain ⟨L, hL, e, f, rfl⟩ := h
  exact ⟨L, hL, e, L.q ⟨u, hu⟩ * f, by rw [cj_mul_left, pre_cj_q_eq_cj_pre]⟩
theorem conj_mem_levelCusps_of_mem {C : Subgroup π.ker} (h : C ∈ LevelCusps π x N) {u : π.ker} (hu : u ∈ N) : cj u C ∈ LevelCusps π x N := by
  obtain ⟨L, hL, e, f, rfl⟩ := h
  exact ⟨L, hL, e, L.q ⟨u, hu⟩ * f, by rw [cj_mul_left, pre_cj_q_eq_cj_pre]⟩

theorem fd_flag [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (h1 : OneCaseStatement p) (hp : p ≠ 2) {g : ℕ}
    {α β : Fin g → π.ker} (H : IsMarkedProfiniteSurfaceExtension p π α β x) (hN : IsOpen (N : Set π.ker)) {V : Subgroup π.ker}
    (hV : V ∈ LevelVertices π x N) : ∃ Y ∈ LevelFlags π x N, Y ≤ V := by
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, o11, -⟩ := h1 hp Γ E π g n α β x H N hN
  by_contra hn
  have key : ∀ Y ∈ LevelFlags π x N, ∀ W : Subgroup π.ker, Y ≤ W → ¬ ∃ u ∈ N, W = cj u V := by
    rintro Y hY _ hW ⟨u, hu, rfl⟩
    refine hn ⟨cj u⁻¹ Y, hY.imp (fun h => conj_mem_levelEdges_of_mem h (inv_mem hu)) fun h => conj_mem_levelCusps_of_mem h (inv_mem hu), ?_⟩
    rw [← cj_inv_cj₂ u V]; exact cj_le_cj_iff.2 hW
  have hC := (o7 ⟨0, H.2.2.2.1⟩ 1).1
  obtain ⟨W, hW, hCW, -⟩ := o6 _ hC
  refine key _ (Or.inr hC) W hCW ((o11 N (fun W => ∃ u ∈ N, W = cj u V) hN le_rfl (fun W _ u hu => ⟨?_, ?_⟩)
    (fun C hC V1 _ V2 _ c1 c2 => iff_of_false (key C (Or.inl hC) _ c1) (key C (Or.inl hC) _ c2)) V hV W hW).1
    ⟨1, one_mem _, (cj_one_left V).symm⟩)
  · rintro ⟨t, ht, h⟩
    exact ⟨u⁻¹ * t, mul_mem (inv_mem hu) ht, by rw [cj_mul_left, ← h, cj_inv_cj₂]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨u * t, mul_mem hu ht, by rw [cj_mul_left, h]⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
