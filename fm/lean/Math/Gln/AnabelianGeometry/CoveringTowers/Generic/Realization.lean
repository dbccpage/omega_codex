import Gln.AnabelianGeometry.CoveringTowers.Crowell.Realization
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transition
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Main
import Gln.AnabelianGeometry.CoveringTowers.First.Main
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Member
import Gln.AnabelianGeometry.CoveringTowers.Surface.Main
import Gln.AnabelianGeometry.CoveringTowers.Traces.Congruence

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Generic

open Filter

variable {p : ℕ} [Fact p.Prime]

theorem nonempty_realization_of_forall {E T : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CommGroup T] [TopologicalSpace T] {τ : E → Iwasawa p T} {s t : Set E}
    (hs : s ∈ large p E) (ht : t ∈ large p E) (hτ : ContinuousOn τ t)
    (h : ∀ C : Subgroup E, (C : Set E) ∈ large p E → (C : Set E) ⊆ s →
      ∃ (K : Crowell p T) (r : C →* Module.End (Iwasawa p T) K.module),
        (∀ n, HasTrace (r n) (τ n)) ∧ K.IsGood (Set.range r)) : Nonempty (Realization τ) := by
  obtain ⟨C, hnormal, hclosed, hC, hCst⟩ := Large.exists_subgroup (inter_mem hs ht)
  obtain ⟨K, r, htrace, hgood⟩ := h C hC fun _ hn => (hCst hn).1
  have hr (n : C) : K.trace (r n) = τ n := K.hasTrace_iff.1 (htrace n)
  refine ⟨K, C, hnormal, hclosed, hC, r, hgood.continuous_of_trace ?_, htrace, fun u hu => ?_⟩
  · simp only [hr]
    exact hτ.comp_continuous continuous_subtype_val fun n => (hCst n.2).2
  obtain ⟨D, -, -, hD, hDCu⟩ := Large.exists_subgroup (inter_mem hC hu)
  have hDC : D ≤ C := fun _ hn => (hDCu hn).1
  obtain ⟨K', r', htrace', hgood'⟩ := h D hD fun _ hn => (hCst (hDC hn)).1
  obtain ⟨e, he⟩ := hgood'.exists_linearEquiv (r.comp (Subgroup.inclusion hDC)) fun n =>
    (hr _).trans (K'.hasTrace_iff.1 (htrace' n)).symm
  refine hgood'.of_linearEquiv e ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨Subgroup.inclusion hDC n, (hDCu n.2).2, rfl⟩, he n⟩

variable {g k : ℕ} {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {X : Level p g k G}
  {V : Family p X.group} (h : Standing ρ X) (hV : IsIntegralFamily ρ X V)

include h hV

theorem nonempty_realization_kernel (hk : 2 ≤ k) : Nonempty (Realization (V.interpolant X.kernel)) := by
  obtain ⟨K, A, -, hA⟩ := exists_action_kernel h hk
  obtain ⟨b, hb⟩ := X.exists_layerEquiv h.liesOver
  have hlarge := layerCentralizer_mem_large h (.top X)
  refine nonempty_realization_of_forall hlarge hlarge (hV.continuousOn_interpolant h (.top X))
    fun C hC hle => ?_
  choose f hf htrace using fun n : C => (hA V hV).2 n fun x =>
    DFunLike.congr_fun (mem_layerCentralizer.1 (hle n.2)).2 (Layer.mk X.kernel x)
  refine ⟨K, ⟨⟨f, LinearMap.ext fun v => by simp [hf]⟩, fun a b => LinearMap.ext fun v => by simp [hf]⟩,
    htrace, ?_⟩
  refine (firstLayerStep p g X.group (ρ.comap X.proj X.proj_surjective) _ b _ K A h.genus h.prime
    (fun e => hb e _) C hC).mono ?_
  rintro f' ⟨n, hn, hf'⟩
  exact ⟨⟨n, hn⟩, LinearMap.ext fun v => (hf _ v).trans (hf' v).symm⟩

theorem exists_representation_of_relIndex_eq {U U₀ : Cover X} (hle : U.subgroup ≤ U₀.subgroup)
    (hp : U.subgroup.relIndex U₀.subgroup = p) (R₀ : Realization (V.interpolant U₀.subgroup)) :
    ∃ s ∈ large p X.group, ∀ C : Subgroup X.group, (C : Set X.group) ∈ large p X.group →
      (C : Set X.group) ⊆ s → ∃ (K : Crowell p (Layer U.subgroup))
        (r : C →* Module.End (Iwasawa p (Layer U.subgroup)) K.module)
        (f : K.Transition R₀.complex (Layer.inclusion hle)),
        (∀ n, HasTrace (r n) (V.interpolant U.subgroup n)) ∧ K.IsGood (Set.range r) ∧
          ∀ (n : C) (hn : n.1 ∈ R₀.domain) v, f.hom (r n v) = R₀.rep ⟨n, hn⟩ (f.hom v) := by
  obtain ⟨ξ, hξ, c, hc⟩ := (layerStep h).2 U U₀ hle hp
  refine ⟨_, inter_mem (inter_mem R₀.mem_large (layerCentralizer_mem_large h U))
    (hV.eventually_congruence h U U₀ hle hp ξ hξ (c.notMem_of_down_eq hc)), fun C hC hCs => ?_⟩
  have hC₀ : C ≤ R₀.domain := fun _ hn => (hCs hn).1.1
  have hg := h.genus
  have hgp := h.prime
  have hτ := hV.isPseudocharacter_interpolant h U (C := C) fun _ hn => (hCs hn).1.2
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle U₀.le_kernel, hp, mul_left_comm] at hτ
  have hgood : R₀.complex.IsGood (Set.range (R₀.rep.comp (Subgroup.inclusion hC₀))) :=
    (R₀.good C hC).mono <| Set.image_subset_iff.2 fun n hn => ⟨⟨n, hn⟩, rfl⟩
  obtain ⟨K, r, f, htrace, hr, hf⟩ := cyclicStep p _ _ _ _ _ c C R₀.complex _ _ (by omega)
    (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero U₀.relIndex_ne_zero)))
    hgood hτ fun n => by
      obtain ⟨a, ha₀, ha⟩ := (hCs n.2).2
      refine ⟨a, ?_, ha⟩
      rw [hc, ← ha₀]
      exact R₀.hasTrace (Subgroup.inclusion hC₀ n)
  exact ⟨K, r, f, htrace, hr, fun n _ => hf n⟩

theorem nonempty_realization (hk : 2 ≤ k) (U : Cover X) :
    Nonempty (Realization (V.interpolant U.subgroup)) := by
  induction U using Cover.induction with
  | base => exact nonempty_realization_kernel h hV hk
  | step U U₀ hle hp ih =>
    obtain ⟨s, hs, hrep⟩ := exists_representation_of_relIndex_eq h hV hle hp ih.some
    refine nonempty_realization_of_forall hs (layerCentralizer_mem_large h U)
      (hV.continuousOn_interpolant h U) fun C hC hCs => ?_
    obtain ⟨K, r, -, htrace, hgood, -⟩ := hrep C hC hCs
    exact ⟨K, r, htrace, hgood⟩

theorem exists_transition (U U₀ : Cover X) (hle : U.subgroup ≤ U₀.subgroup)
    (R : Realization (V.interpolant U.subgroup)) (R₀ : Realization (V.interpolant U₀.subgroup))
    (hp : U.subgroup.relIndex U₀.subgroup = p) :
    ∃ f : R.complex.Transition R₀.complex (Layer.inclusion hle), ∀ᶠ n in large p X.group,
      ∀ (hn : n ∈ R.domain) (hn₀ : n ∈ R₀.domain) v,
        f.hom (R.rep ⟨n, hn⟩ v) = R₀.rep ⟨n, hn₀⟩ (f.hom v) := by
  obtain ⟨s, hs, hrep⟩ := exists_representation_of_relIndex_eq h hV hle hp R₀
  obtain ⟨C, -, -, hC, hCs⟩ := Large.exists_subgroup (inter_mem R.mem_large hs)
  obtain ⟨K, r, f, htrace, hgood, hf⟩ := hrep C hC fun _ hn => (hCs hn).2
  have hCR : C ≤ R.domain := fun _ hn => (hCs hn).1
  obtain ⟨e, he⟩ := hgood.exists_linearEquiv (R.rep.comp (Subgroup.inclusion hCR)) fun n =>
    (R.trace_rep _).trans (K.hasTrace_iff.1 (htrace n)).symm
  refine ⟨f.congr e.symm (.refl _ _), ?_⟩
  filter_upwards [hC] with n hnC hn hn₀ v
  obtain ⟨w, rfl⟩ := e.surjective v
  have hw : R.rep ⟨n, hn⟩ (e w) = e (r ⟨n, hnC⟩ w) := (he ⟨n, hnC⟩ w).symm
  simpa only [Crowell.Transition.congr_hom, hw, e.symm_apply_apply, LinearEquiv.refl_apply]
    using hf ⟨n, hnC⟩ hn₀ w

end MainClauses.AnabelianReciprocity.Tower.Generic
