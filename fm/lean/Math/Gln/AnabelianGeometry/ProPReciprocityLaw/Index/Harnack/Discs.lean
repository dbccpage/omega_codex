import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Metric Filter Topology Set

theorem IsAlmostSuperharmonic.continuousAt {L δ R : ℝ} {u : ℂ → ℝ} {z : ℂ}
    (h : IsAlmostSuperharmonic L δ u z R) (hR : 0 < R) (hu : ∀ᶠ w in 𝓝 z, 0 < u w) :
    ContinuousAt u z := by
  have hlog : ContinuousAt (fun w => Real.log (u w)) z := by
    refine continuousAt_of_locally_lipschitz (half_pos hR) (L / R) fun w hw => ?_
    rw [Real.dist_eq, dist_eq_norm, div_mul_eq_mul_div]
    exact h.abs_log_sub_le w hw.le
  exact hlog.rexp.congr (hu.mono fun w hw => Real.exp_log hw)

namespace Covering
variable {D D' : ℕ} {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (W : Covering D Γ X) {z z' w : ℂ} {R R' : ℝ} {s s' : ℂ → X}

theorem continuous_proj_val : Continuous fun x => (W.proj x).val :=
  continuous_subtype_val.comp W.isCoveringMap.continuous

theorem exists_isDisc (h : ∀ w ∈ ball z R, w ∉ W.punctures) (x : X)
    (hx : (W.proj x).val ∈ ball z R) : ∃ s, W.IsDisc z R s ∧ s (W.proj x).val = x := by
  classical
  have : ContractibleSpace (ball z R) := (convex_ball z R).contractibleSpace ⟨_, hx⟩
  have : LocallyPathConnectedSpace (ball z R) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF, hlift⟩, -⟩ := W.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨fun w : ball z R => ⟨w, h w w.2⟩, by fun_prop⟩) ⟨_, hx⟩ x rfl
  refine ⟨fun w => if hw : w ∈ ball z R then F ⟨w, hw⟩ else x,
    ⟨pos_of_mem_ball hx, ?_, fun w hw => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun w => (dite_eq_left w.2 (t := fun hw => F ⟨w, hw⟩)).symm
  · simp only [hw, ↓reduceDIte]
    exact congrArg Subtype.val (congrFun hlift ⟨w, hw⟩)
  · simp only [hx, ↓reduceDIte, hF]

theorem exists_isDisc_at (x : X) :
    ∃ R s, W.IsDisc (W.proj x).val R s ∧ s (W.proj x).val = x := by
  obtain ⟨R, hR, h⟩ := Metric.isOpen_iff.1 W.punctures.finite_toSet.isClosed.isOpen_compl _
    (W.proj x).2
  exact ⟨R, W.exists_isDisc (fun w hw => h hw) x (mem_ball_self hR)⟩

namespace IsDisc
variable {W}

theorem notMem_punctures (h : W.IsDisc z R s) (hw : w ∈ ball z R) : w ∉ W.punctures :=
  h.2.2 w hw ▸ (W.proj (s w)).2

theorem mono (h : W.IsDisc z R s) (hR : 0 < R') (hsub : ball z' R' ⊆ ball z R) :
    W.IsDisc z' R' s :=
  ⟨hR, h.2.1.mono hsub, fun w hw => h.2.2 w (hsub hw)⟩

theorem smul (h : W.IsDisc z R s) (γ : Γ) : W.IsDisc z R fun w => γ • s w :=
  ⟨h.1, (W.continuous_smul γ).comp_continuousOn h.2.1, fun w hw => by
    rw [W.proj_smul, h.2.2 w hw]⟩

theorem eqOn (h : W.IsDisc z R s) (h' : W.IsDisc z R s') (hw : w ∈ ball z R) (he : s w = s' w) :
    EqOn s s' (ball z R) :=
  W.isCoveringMap.eqOn_of_comp_eqOn (convex_ball z R).isPreconnected h.2.1 h'.2.1
    (fun v hv => Subtype.ext ((h.2.2 v hv).trans (h'.2.2 v hv).symm)) hw he

theorem map_nhds (h : W.IsDisc z R s) (hw : w ∈ ball z R) : map s (𝓝 w) = 𝓝 (s w) := by
  have hball := isOpen_ball.mem_nhds hw
  have hs := h.2.1.continuousAt hball
  refine le_antisymm hs fun A hA => ?_
  obtain ⟨U, hU, hwU, hinj⟩ := W.isCoveringMap.isLocalHomeomorph.isLocallyInjective (s w)
  have hp := W.continuous_proj_val.tendsto' (s w) w (h.2.2 w hw)
  filter_upwards [hU.mem_nhds hwU, hp hball, hp (hs (hU.mem_nhds hwU)), hp hA] with x h₁ h₂ h₃ h₄
  have : s (W.proj x).val = x := hinj h₃ h₁ (Subtype.ext (h.2.2 _ h₂))
  exact this ▸ h₄

theorem image_mem_nhds (h : W.IsDisc z R s) {A : Set ℂ} (hA : A ∈ 𝓝 z) : s '' A ∈ 𝓝 (s z) :=
  h.map_nhds (mem_ball_self h.1) ▸ image_mem_map hA

end IsDisc

theorem continuous_of_discs {Y : Type*} [TopologicalSpace Y] {u : X → Y}
    (h : ∀ z R s, W.IsDisc z R s → ContinuousAt (u ∘ s) z) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨R, s, hs, hx⟩ := W.exists_isDisc_at x
  rw [← hx, ContinuousAt, ← hs.map_nhds (mem_ball_self hs.1)]
  exact h _ _ _ hs

theorem continuous_of_isAlmostSuperharmonic {L δ : ℝ} {u : X → ℝ} (hu : ∀ x, 0 < u x)
    (h : ∀ z R s, W.IsDisc z R s → IsAlmostSuperharmonic L δ (u ∘ s) z R) : Continuous u :=
  W.continuous_of_discs fun z R s hs => (h z R s hs).continuousAt hs.1 (.of_forall fun _ => hu _)

@[simp]
theorem smul_mem_thick (γ : Γ) (x : X) : γ • x ∈ W.thick ↔ x ∈ W.thick := by
  simp only [thick, mem_ofPred_eq, W.proj_smul]

def enlarge (h : D ≤ D') : Covering D' Γ X :=
  { W with
    card_le := W.card_le.trans h
    norm_le := fun a ha => (W.norm_le a ha).trans (pow_le_pow_right₀ one_le_two h)
    le_norm_sub := fun a ha b hb hab =>
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)).trans
        (W.le_norm_sub a ha b hb hab)
    exists_finset := fun z => (W.exists_finset z).imp fun _ hF => ⟨hF.1.trans h, hF.2⟩ }

@[simp]
theorem isDisc_enlarge (h : D ≤ D') : (W.enlarge h).IsDisc z R s ↔ W.IsDisc z R s := Iff.rfl

theorem eventually_mem_thick (x : X) : ∀ᶠ D' in atTop, ∀ h : D ≤ D', x ∈ (W.enlarge h).thick := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 2)
  have hsmall : ∀ a ∈ W.punctures, ∀ᶠ n : ℕ in atTop, (2 ^ (n + 2) : ℝ)⁻¹ ≤ ‖(W.proj x).val - a‖ :=
    fun a ha => ht.inv_tendsto_atTop.eventually_le_const
      (norm_pos_iff.2 (sub_ne_zero.2 fun e => (W.proj x).2 (e ▸ ha)))
  filter_upwards [ht.eventually_ge_atTop ‖(W.proj x).val‖, (eventually_all_finset _).2 hsmall]
    with n h₁ h₂ _ using ⟨h₁, h₂⟩

end Covering
end MainClauses.AnabelianReciprocity.ProP.Index
