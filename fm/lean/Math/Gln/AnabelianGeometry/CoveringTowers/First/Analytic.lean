import Gln.AnabelianGeometry.CoveringTowers.First.ScalarLevel
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Large

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.First

open PowerSeries ScalarLevel

namespace ScalarLevel

variable {F l : Type*} [Field F] [Fintype l] [DecidableEq l] [Nonempty l]

theorem isNonscalar_level_one {G : Type*} [Group G] (σ : G →* Matrix l l F⟦X⟧) (e : G)
    (h₀ : ∃ c : F, reduce (σ e) = c • 1) (h₁ : ∀ c : F⟦X⟧, σ e ≠ c • 1) : IsNonscalar σ (level σ 1) := by
  obtain ⟨d, hd⟩ := h₀
  have he : e ∈ level σ (0 + 1) := mem_level_succ (c := 0) (by simp) hd
  refine ⟨inferInstance, le_rfl, not_forall.1 fun h => ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_one fun a => h a he
  exact h₁ c hc

theorem exists_isNonscalar_subset {p : ℕ} [Fact p.Prime] [CharP F p] (hp : 2 < p) {E : Type} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (σ : E →* Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧)
    (hl : (Fintype.card (l ⊕ l) : F) ≠ 0)
    (hfull : ∀ v a, ∃ (e : E) (c : F), reduce (σ e) = c • Symplectic.transvection v a)
    (hσ : ∀ a, IsOpen (level σ a : Set E)) (h : IsNonscalar σ (level σ 1)) {s : Set E}
    (hs : s ∈ large p E) : ∃ D, IsNonscalar σ D ∧ (D : Set E) ⊆ s := by
  obtain ⟨k, r, j, hj⟩ := Large.mem_iff.1 hs
  suffices ∃ D, IsNonscalar σ D ∧ D ≤ derived r.toMonoidHom.ker j from
    this.imp fun D hD => ⟨hD.1, fun g hg => hj (hD.2 hg)⟩
  clear hj
  induction j with
  | zero =>
    exact ⟨_, h.inf_ker hl hfull (Subgroup.isClosed_of_isOpen _ (hσ 1)) hσ hp (r := r.toMonoidHom)
      r.continuous, inf_le_right⟩
  | succ j ih =>
    obtain ⟨D, hD, hle⟩ := ih
    exact ⟨_, hD.commutator hl hfull,
      (Subgroup.commutator_mono hle hle).trans (Subgroup.le_topologicalClosure _)⟩

end ScalarLevel

theorem exists_pow_smul_mem_span {p : ℕ} [Fact p.Prime] {E : ProfiniteGrp.{0}} {H : Subgroup E}
    (hH : IsClosed (H : Set E)) {n : ℕ} (hp : 2 * n < p)
    (σ : H →* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)⟦X⟧)
    (hσ : ∀ m : ℕ, ∀ᶠ e in nhds (1 : H), ∀ i j, X ^ m ∣ (σ e - 1) i j)
    (hfull : ∀ v a, ∃ (e : H) (c : ZMod p), (σ e).map constantCoeff = c • Symplectic.transvection v a)
    {e₀ : H} (h₀ : ∃ c : ZMod p, (σ e₀).map constantCoeff = c • 1)
    (h₁ : ∀ c : (ZMod p)⟦X⟧, σ e₀ ≠ c • 1) {s : Set E} (hs : s ∈ large p E)
    (Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)⟦X⟧) :
    ∃ m : ℕ, (X ^ m : (ZMod p)⟦X⟧) • Y ∈ Submodule.span (ZMod p)⟦X⟧ (σ '' (Subtype.val ⁻¹' s)) := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact h₁ 0 (Matrix.ext fun i => isEmptyElim i)
  have : NeZero n := ⟨hn⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hl : (Fintype.card (Fin n ⊕ Fin n) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Fintype.card_sum, Fintype.card_fin]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hs' : Subtype.val ⁻¹' s ∈ large p H := Large.tendsto ⟨H.subtype, continuous_subtype_val⟩ hs
  obtain ⟨D, hD, hle⟩ := exists_isNonscalar_subset (F := ZMod p) (p := p) (by omega) σ hl hfull
    (fun a => isOpen_level (F := ZMod p) (σ := σ) (hσ a)) (isNonscalar_level_one (F := ZMod p) σ e₀ h₀ h₁) hs'
  obtain ⟨m, hm⟩ := IsNonscalar.exists_pow_smul_mem_span (F := ZMod p) (σ := σ) hl hfull hD Y
  exact ⟨m, Submodule.span_mono (Set.image_mono hle) hm⟩

end MainClauses.AnabelianReciprocity.Tower.First
