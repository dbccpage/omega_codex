import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Mathlib.Topology.Algebra.ClopenNhdofOne

open Filter Topology Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique
namespace FullP
section
variable {G G' Γ : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] [Group Γ] [TopologicalSpace Γ]
open scoped Classical in
def extendByZero₈ {H : Subgroup G} (f : H → ℂ) (g : G) : ℂ := if h : g ∈ H then f ⟨g, h⟩ else 0
omit [TopologicalSpace G] in
theorem extendByZero_of_mem₆ {H : Subgroup G} (f : H → ℂ) {g : G} (h : g ∈ H) : extendByZero₈ f g = f ⟨g, h⟩ := dif_pos h
theorem chOn_ext0_of_isCh {H : Subgroup G} {f : H → ℂ} (h : IsUnitaryRepCharacter f) : IsCharacterOn₂ H (extendByZero₈ f) := by
  unfold IsCharacterOn₂; convert h using 2 with x; exact extendByZero_of_mem₆ f x.2
variable {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop}
theorem symm (h : Strong γ γ' S) : Strong γ' γ (flip S) := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
theorem one_one (h : OneSidedClosedCorrespondence γ γ' S) : S 1 1 := by
  obtain ⟨g', e⟩ := h.total 1
  simpa using h.pow _ _ 0 e
theorem twin_top (h : OneSidedClosedCorrespondence γ γ' S) {f} (c : IsUnitaryRepCharacter f) : ∃ f', IsUnitaryRepCharacter f' ∧ AgreeOnRelated S f f' := by
  obtain ⟨f', c', t⟩ := h.twin ⊤ isOpen_univ f (c.isCharacterOn_of_isUnitaryCharacter _)
  exact ⟨f', c'.isChar_of_forall_mem fun _ => trivial, fun g g' s => t g g' s trivial⟩
theorem twin_rep (h : OneSidedClosedCorrespondence γ γ' S) {d} (ρ : Rep G d) : ∃ ρ' : Rep G' d, AgreeOnRelated S (tr ρ) (tr ρ') ∧ ∀ g g', S g g' → (g ∈ componentMapKernel ρ ↔ g' ∈ componentMapKernel ρ') := by
  obtain ⟨f', c', t⟩ := twin_top h (isCh_tr_rep ρ)
  obtain ⟨ρ', rfl⟩ := c'.rep ((t _ _ (one_one h)).symm.trans (tr_one ρ))
  exact ⟨ρ', t, fun g g' s => by rw [mem_ker_iff_trace_eq_dim, mem_ker_iff_trace_eq_dim, t g g' s]⟩
theorem closed_pre [IsTopologicalGroup Γ] (γ : G →ₜ* Γ) {U : Subgroup Γ} (o : IsOpen (U : Set Γ)) : IsClosed (pre γ U : Set G) :=
  (U.isClosed_of_isOpen o).preimage γ.continuous
end

theorem eq_one {G G' Γ : Cpt} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop} (h : OneSidedClosedCorrespondence γ γ' S) {g} (s : S g 1) : g = 1 := by
  by_contra n
  obtain ⟨d, ρ, k⟩ := exists_small G (isOpen_compl_singleton.mem_nhds (Ne.symm n))
  obtain ⟨ρ', -, t⟩ := twin_rep h ρ
  exact k ((t _ _ s).2 (one_mem _)) rfl

theorem exists_conj_mem_ker_of_characters_eq (h1 : St_char) {G Γ : Cpt} [TotallyDisconnectedSpace Γ] (γ : G →ₜ* Γ) {g h : G} (e : γ g = γ h)
    (c : ∀ (U : Subgroup Γ) f, IsOpen (U : Set Γ) → γ g ∈ U → IsCharacterOn₂ (pre γ U) f → f g = f h) : ∃ y ∈ componentMapKernel γ, h = y * g * y⁻¹ := by
  let I := {U : Subgroup Γ // IsOpen (U : Set Γ) ∧ γ g ∈ U}
  let K : I → Set G := fun U => (pre γ U.1 : Set G) ∩ {y | y * g * y⁻¹ = h}
  have kc : ∀ U, IsClosed (K U) := fun U => (closed_pre γ U.2.1).inter (isClosed_eq (by fun_prop) continuous_const)
  have : Nonempty I := ⟨⟨⊤, isOpen_univ, trivial⟩⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun U V => ⟨⟨U.1 ⊓ V.1, U.2.1.inter V.2.1, U.2.2, V.2.2⟩, fun _ m => ⟨m.1.1, m.2⟩, fun _ m => ⟨m.1.2, m.2⟩⟩)
    (fun U => by
      have hh : h ∈ pre γ U.1 := by rw [mem_pre, ← e]; exact U.2.2
      obtain ⟨y, hy⟩ := isConj_iff.1 ((h1 (G.sub _ (closed_pre γ U.2.1))).2.2.1 ⟨g, U.2.2⟩ ⟨h, hh⟩ fun f cf => by
        have := c U.1 _ U.2.1 U.2.2 (chOn_ext0_of_isCh cf)
        rwa [extendByZero_of_mem₆ (H := pre γ U.1) f U.2.2, extendByZero_of_mem₆ f hh] at this)
      exact ⟨y.1, y.2, congrArg Subtype.val hy⟩) (fun U => (kc U).isCompact) kc
  rw [Set.mem_iInter] at hy
  let Z : ClosedSubgroup Γ := ⟨(Subgroup.centralizer {g}).map γ.toMonoidHom, ((Set.isClosed_centralizer _).isCompact.image γ.continuous).isClosed⟩
  have m : γ y ∈ (Z : Subgroup Γ) := by
    rw [ProfiniteGrp.closedSubgroup_eq_sInf_open Z, Subgroup.mem_sInf]
    exact fun U hU => (hy ⟨U, hU.1, hU.2 ⟨g, Subgroup.mem_centralizer_singleton_iff.2 rfl, rfl⟩⟩).1
  obtain ⟨z, hz, ez⟩ := m
  have hz : z * g = g * z := Subgroup.mem_centralizer_singleton_iff.1 hz
  have ez : γ z = γ y := ez
  refine ⟨y * z⁻¹, by rw [mem_continuousHomKer_iff, map_mul, map_inv, ez, mul_inv_cancel], ?_⟩
  have := (hy ⟨⊤, isOpen_univ, trivial⟩).2
  rw [← show y * g * y⁻¹ = h from this, mul_inv_rev, inv_inv]
  calc y * g * y⁻¹ = y * z⁻¹ * (z * g) * y⁻¹ := by group
    _ = _ := by rw [hz]; group
end FullP
open FullP

theorem s_full (h1 : St_char) : St_full := by
  intro G G' Γ _ γ γ' S ⟨_, _, a, b⟩
  refine ⟨fun g g' s => ⟨?_, ?_⟩, fun g g' h' s t => ?_, fun g g' e c => ?_⟩
  · rintro rfl; exact eq_one b s
  · rintro rfl; exact eq_one a s
  · have e := (a.same _ _ s).symm.trans (a.same _ _ t)
    refine exists_conj_mem_ker_of_characters_eq h1 γ' e fun U f' o m c => ?_
    obtain ⟨f, -, w⟩ := b.twin U o f' c
    exact (w _ _ s m).trans (w _ _ t (e ▸ m)).symm
  · obtain ⟨h', s⟩ := a.total g
    have e' := a.same _ _ s
    obtain ⟨y, hy, rfl⟩ := exists_conj_mem_ker_of_characters_eq h1 γ' (e'.symm.trans e) fun U f' o m c' => by
      obtain ⟨f, cf, w⟩ := b.twin U o f' c'
      exact (w _ _ s m).trans (c U f f' o (e' ▸ m) cf c' fun h k u n => (w _ _ u (a.same _ _ u ▸ n)).symm)
    simpa using a.conj _ _ 1 y s (by rw [map_one, mem_continuousHomKer_iff.1 hy])

end GeneralLinearForms.Unique
