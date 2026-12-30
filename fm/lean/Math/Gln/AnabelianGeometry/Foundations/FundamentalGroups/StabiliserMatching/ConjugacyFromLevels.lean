import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ConjugacyFromLevels

variable {G : Type} [Group G]

theorem closed_of_sat [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G) (hK : IsOpen (K : Set G)) (C : Set G)
    (hC : ∀ g ∈ C, ∀ k ∈ K, g * k ∈ C) : IsClosed C := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (K : Set G), ?_, ?_, ?_⟩
  · intro y hy hyC
    apply hx
    have h1 : (x⁻¹ * y)⁻¹ ∈ K := K.inv_mem hy
    have h2 := hC y hyC _ h1
    simpa [mul_inv_rev] using h2
  · exact hK.preimage (continuous_const.mul continuous_id)
  · simp [K.one_mem]

theorem map_conj_map {Q : Type} [Group Q] (f : G →* Q) (H : Subgroup G) (g : G) :
    (H.map (MulAut.conj g).toMonoidHom).map f = (H.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem map_eq_of_ker_le {Q Q' : Type} [Group Q] [Group Q'] (f : G →* Q) (f' : G →* Q')
    (hk : f'.ker ≤ f.ker) (X Y : Subgroup G) (h : X.map f' = Y.map f') : X.map f = Y.map f := by
  have side : ∀ X Y : Subgroup G, X.map f' = Y.map f' → X.map f ≤ Y.map f := by
    intro X Y h
    rintro _ ⟨x, hx, rfl⟩
    have : f' x ∈ Y.map f' := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := this
    have hker : y * x⁻¹ ∈ f'.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, mul_inv_cancel]
    have := hk hker
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
    exact ⟨y, hy, this⟩
  exact le_antisymm (side X Y h) (side Y X h.symm)

theorem le_of_cosets [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {Q : ℕ → Type} [∀ N, Group (Q N)] (f : ∀ N, G →* Q N)
    (hanti : ∀ N, (f (N + 1)).ker ≤ (f N).ker) (hcl : ∀ N, IsClosed ((f N).ker : Set G))
    (hbot : ∀ x, (∀ N, f N x = 1) → x = 1) (H1 H2 : Subgroup G) (h2 : IsClosed (H2 : Set G))
    (N0 : ℕ) (h : ∀ N, N0 ≤ N → H1.map (f N) = H2.map (f N)) : H1 ≤ H2 := by
  have hA : Antitone fun N => (f N).ker := antitone_nat_of_succ_le hanti
  intro a ha
  let t : ℕ → Set G := fun i => {x | x ∈ H2 ∧ a⁻¹ * x ∈ (f (N0 + i)).ker}
  have htd : ∀ i, t (i + 1) ⊆ t i := fun i x hx => ⟨hx.1, hanti (N0 + i) hx.2⟩
  have htn : ∀ i, (t i).Nonempty := by
    intro i
    have hm : f (N0 + i) a ∈ H2.map (f (N0 + i)) := (h (N0 + i) (Nat.le_add_right _ _)) ▸ ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hya⟩ := hm
    refine ⟨y, hy, ?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hya, inv_mul_cancel]
  have htcl : ∀ i, IsClosed (t i) := fun i =>
    h2.inter ((hcl (N0 + i)).preimage (continuous_const.mul continuous_id))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htcl 0).isCompact htcl
  rw [Set.mem_iInter] at hx
  have h1 : a⁻¹ * x = 1 := hbot _ fun N => by
    have := hA (Nat.le_add_left N N0) (hx N).2
    exact MonoidHom.mem_ker.1 this
  rw [inv_mul_eq_one] at h1
  exact h1 ▸ (hx 0).1

theorem conj_closed [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) (hH : IsClosed (H : Set G)) (g : G) :
    IsClosed ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
  have he : ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (fun x => g⁻¹ * x * g) ⁻¹' (H : Set G) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage]
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  rw [he]
  exact hH.preimage ((continuous_const.mul continuous_id).mul continuous_const)

theorem conj_of_levels [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {Q : ℕ → Type} [∀ N, Group (Q N)] (f : ∀ N, G →* Q N)
    (hanti : ∀ N, (f (N + 1)).ker ≤ (f N).ker) (hop : ∀ N, IsOpen ((f N).ker : Set G))
    (hbot : ∀ x, (∀ N, f N x = 1) → x = 1) (H H0 : Subgroup G) (hH : IsClosed (H : Set G))
    (hH0 : IsClosed (H0 : Set G)) (N0 : ℕ)
    (hlev : ∀ N, N0 ≤ N → ∃ g : G, H.map (f N) = (H0.map (MulAut.conj g).toMonoidHom).map (f N)) :
    ∃ g : G, H = H0.map (MulAut.conj g).toMonoidHom := by
  have hA : Antitone fun N => (f N).ker := antitone_nat_of_succ_le hanti
  let C : ℕ → Set G := fun N => {g | H.map (f N) = (H0.map (MulAut.conj g).toMonoidHom).map (f N)}
  let t : ℕ → Set G := fun i => C (N0 + i)
  have htd : ∀ i, t (i + 1) ⊆ t i := fun i g hg =>
    map_eq_of_ker_le (f (N0 + i)) (f (N0 + i + 1)) (hanti _) _ _ hg
  have htn : ∀ i, (t i).Nonempty := fun i => hlev (N0 + i) (Nat.le_add_right _ _)
  have htcl : ∀ i, IsClosed (t i) := by
    intro i
    refine closed_of_sat _ (hop (N0 + i)) _ ?_
    intro g hg k hk
    show H.map (f (N0 + i)) = (H0.map (MulAut.conj (g * k)).toMonoidHom).map (f (N0 + i))
    rw [map_conj_map, map_mul, MonoidHom.mem_ker.1 hk, mul_one, ← map_conj_map]
    exact hg
  have hcl : ∀ N, IsClosed ((f N).ker : Set G) := fun N =>
    Subgroup.isClosed_of_isOpen _ (hop N)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htcl 0).isCompact htcl
  rw [Set.mem_iInter] at hg
  have hall : ∀ N, N0 ≤ N → H.map (f N) = (H0.map (MulAut.conj g).toMonoidHom).map (f N) := by
    intro N hN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact hg j
  refine ⟨g, le_antisymm ?_ ?_⟩
  · exact le_of_cosets f hanti hcl hbot _ _ (conj_closed H0 hH0 g) N0 hall
  · exact le_of_cosets f hanti hcl hbot _ _ hH N0 fun N hN => (hall N hN).symm

end ConjugacyFromLevels
end G
end PadicSections
