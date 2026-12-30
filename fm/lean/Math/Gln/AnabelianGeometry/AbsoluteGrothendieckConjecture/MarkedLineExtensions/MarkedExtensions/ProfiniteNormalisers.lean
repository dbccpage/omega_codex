import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.CharacterConjugation
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem nz_iff (H : Subgroup E) (g : E) : g ∈ Subgroup.normalizer (H : Set E) ↔
    (∀ h ∈ H, g * h * g⁻¹ ∈ H) ∧ ∀ h ∈ H, g⁻¹ * h * g ∈ H := by
  rw [Subgroup.mem_normalizer_iff]
  refine ⟨fun hg => ⟨fun h hh => (hg h).1 hh, fun h hh => (hg _).2 (by simpa [mul_assoc] using hh)⟩,
    fun hg h => ⟨hg.1 h, fun hh => by simpa [mul_assoc] using hg.2 _ hh⟩⟩

theorem nz_closed {H : Subgroup E} (hH : IsClosed (H : Set E)) :
    IsClosed ((Subgroup.normalizer (H : Set E) : Subgroup E) : Set E) := by
  have h : ((Subgroup.normalizer (H : Set E) : Subgroup E) : Set E) =
      (⋂ h ∈ H, (fun g : E => g * h * g⁻¹) ⁻¹' H) ∩ ⋂ h ∈ H, (fun g : E => g⁻¹ * h * g) ⁻¹' H := by
    ext g
    simp [nz_iff]
  rw [h]
  exact (isClosed_biInter fun h _ => hH.preimage (by fun_prop)).inter
    (isClosed_biInter fun h _ => hH.preimage (by fun_prop))

theorem isClosed_closedCyclic (y : E) : IsClosed (ClosedCyclicSubgroup₂ y : Set E) := Subgroup.isClosed_topologicalClosure _

theorem self_mem_closedCyclic (y : E) : y ∈ ClosedCyclicSubgroup₂ y := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)

theorem conj_mem_closedCyclic_of_conj_generator_mem {y g : E} (hg : g * y * g⁻¹ ∈ ClosedCyclicSubgroup₂ y) : ∀ h ∈ ClosedCyclicSubgroup₂ y, g * h * g⁻¹ ∈ ClosedCyclicSubgroup₂ y := by
  have hc : IsClosed (((ClosedCyclicSubgroup₂ y).comap (MulAut.conj g).toMonoidHom : Subgroup E) : Set E) :=
    (isClosed_closedCyclic y).preimage (f := fun h : E => g * h * g⁻¹) (by fun_prop)
  exact closedCyclic_le_of_isClosed hc (y := y) hg

variable [CompactSpace E] [TotallyDisconnectedSpace E]

theorem mem_of_mod {H : Subgroup E} (hH : IsClosed (H : Set E)) {y : E}
    (hy : ∀ N : Subgroup E, N.Normal → IsOpen (N : Set E) → ∃ h ∈ H, y * h⁻¹ ∈ N) : y ∈ H := by
  by_contra hn
  have hU : IsOpen ((fun u : E => u⁻¹ * y) ⁻¹' (H : Set E)ᶜ) := hH.isOpen_compl.preimage (by fun_prop)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU (by simpa using hn)
  obtain ⟨h, hh, h1⟩ := hy N.toSubgroup N.isNormal' N.isOpen
  have h2 := hN h1
  simp [mul_assoc, hh] at h2

theorem nz_of_conj {H : Subgroup E} (hH : IsClosed (H : Set E)) {g : E}
    (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) : g ∈ Subgroup.normalizer (H : Set E) := by
  refine (nz_iff H g).2 ⟨hg, fun h hh => mem_of_mod hH fun N hN hO => ?_⟩
  have hp : ∀ j : ℕ, g ^ j * h * (g ^ j)⁻¹ ∈ H := by
    intro j
    induction j with
    | zero => simpa using hh
    | succ j ih => simpa [pow_succ', mul_assoc] using hg _ ih
  have : Finite (E ⧸ N) := Subgroup.quotient_finite_of_isOpen N hO
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := N))
  have h1 : ((g : E ⧸ N)) ^ r = (g : E ⧸ N)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have := N.pow_index_mem g
    rwa [hr] at this
  refine ⟨_, hp r, ?_⟩
  rw [← QuotientGroup.eq_one_iff]
  simp [h1]

theorem exists_open_normal_character_eq_zero {F : Subgroup E} {M : ℕ+} {l : E → ZMod M} (hl : IsCharacterModOn F M l) :
    ∃ N : Subgroup E, N.Normal ∧ IsOpen (N : Set E) ∧ ∀ u ∈ F, u ∈ N → l u = 0 := by
  obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 (hl.1.isOpen_fiber 0)
  have h1 : ∀ u : F, (u : E) ∈ U ↔ l u = 0 := fun u => Set.ext_iff.1 hU' u
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    ((h1 1).2 (characterModOn_one hl))
  exact ⟨N.toSubgroup, N.isNormal', N.isOpen, fun u hu h => (h1 ⟨u, hu⟩).1 (hN h)⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
