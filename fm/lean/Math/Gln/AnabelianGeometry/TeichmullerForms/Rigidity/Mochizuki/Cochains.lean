import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.HodgeTateDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology

theorem norm_add_le_of_le {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {δ : ℝ}
    (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x + y‖ ≤ δ :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_of_le {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {δ : ℝ}
    (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x - y‖ ≤ δ :=
  sub_eq_add_neg x y ▸ norm_add_le_of_le hx (by rwa [norm_neg])

theorem eq_zero_of_norm_le_mul {E : Type} [NormedAddCommGroup E] {x : E} (K : ℝ)
    (h : ∀ δ > 0, ‖x‖ ≤ K * δ) : x = 0 := by
  by_contra hx
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_mul_lt (norm_pos_iff.2 hx) K
  exact (h δ hδ).not_gt hlt

theorem tendsto_zero_of_norm_le_mul {ι E : Type} [NormedAddCommGroup E] {l : Filter ι} {x : ι → E} (K : ℝ)
    (h : ∀ δ > 0, ∀ᶠ i in l, ‖x i‖ ≤ K * δ) : Tendsto x l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_mul_lt hε K
  exact (h δ hδ).mono fun i hi => by simpa using hi.trans_lt hlt

theorem exists_linear_selection {C V V' : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup V']
    [Module C V'] (R : Submodule C (V × V')) : ∃ θ : V →ₗ[C] V', ∀ x y, (x, y) ∈ R → (x, θ x) ∈ R := by
  let f := LinearMap.fst C V V' ∘ₗ R.subtype
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨θ, rfl⟩ := s.exists_extend
  refine ⟨LinearMap.snd C V V' ∘ₗ R.subtype ∘ₗ θ, fun x y h => ?_⟩
  have : (θ x).1.1 = x := congrArg Subtype.val (LinearMap.congr_fun hs ⟨x, ⟨_, h⟩, rfl⟩)
  convert (θ x).2 using 1
  exact Prod.ext this.symm rfl

variable {C G B : Type} [NormedField C] [Group G] {M N : Subgroup G}

namespace IsCharacter
variable [TopologicalSpace G] {A : Type} [NormedCommRing A] {β β' : G → A}

theorem zero : IsCharacter M (0 : G → A) := ⟨continuousOn_const, by simp⟩

theorem add (h : IsCharacter M β) (h' : IsCharacter M β') : IsCharacter M (β + β') :=
  ⟨h.1.add h'.1, fun γ hγ δ hδ => by simp [h.2 γ hγ δ hδ, h'.2 γ hγ δ hδ, add_add_add_comm]⟩

theorem smul (h : IsCharacter M β) (c : A) : IsCharacter M (c • β) :=
  ⟨continuousOn_const.mul h.1, fun γ hγ δ hδ => by simp [h.2 γ hγ δ hδ, mul_add]⟩

theorem sum {ι : Type} [Fintype ι] {β : ι → G → A} (h : ∀ i, IsCharacter M (β i)) (c : ι → A) :
    IsCharacter M (∑ i, c i • β i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => (h i).smul _

theorem mono (h : IsCharacter M β) (hN : N ≤ M) : IsCharacter N β :=
  ⟨h.1.mono hN, fun γ hγ δ hδ => h.2 γ (hN hγ) δ (hN hδ)⟩

theorem map_one (h : IsCharacter M β) : β 1 = 0 := by simpa using h.2 1 M.one_mem 1 M.one_mem

theorem map_inv (h : IsCharacter M β) {γ : G} (hγ : γ ∈ M) : β γ⁻¹ = -β γ :=
  eq_neg_of_add_eq_zero_left (by rw [← h.2 _ (M.inv_mem hγ) _ hγ, inv_mul_cancel, h.map_one])

theorem map_conj (h : IsCharacter ⊤ β) (g γ : G) : β (g⁻¹ * γ * g) = β γ := by
  rw [h.2 _ trivial _ trivial, h.2 _ trivial _ trivial, h.map_inv trivial]
  ring

theorem exists_bound [CompactSpace G] (h : IsCharacter ⊤ β) : ∃ K > 0, ∀ γ, ‖β γ‖ ≤ K := by
  simpa using (isCompact_univ.image_of_continuousOn h.1).isBounded.exists_pos_norm_le

end IsCharacter

namespace IsDualBasis
variable [TopologicalSpace G] {ι A : Type} [DecidableEq ι] [NormedCommRing A] {e : ι → G} {β : ι → G → A}

theorem mem (h : IsDualBasis M e β) (i : ι) : e i ∈ M :=
  h.closure_eq.le (subset_closure (Subgroup.subset_closure ⟨i, rfl⟩))

theorem sum_apply [Fintype ι] (h : IsDualBasis M e β) (c : ι → A) (j : ι) :
    (∑ i, c i • β i) (e j) = c j := by
  simp [h.apply_eq]

theorem norm_le (h : IsDualBasis M e β) {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] {f : G → E}
    (hf : ContinuousOn f M) {δ : ℝ} (act : G → E → E) (hact : ∀ γ x, ‖act γ x‖ = ‖x‖)
    (hmul : ∀ γ ∈ M, ∀ γ' ∈ M, ‖f (γ * γ') - f γ - act γ (f γ')‖ ≤ δ) (he : ∀ i, ‖f (e i)‖ ≤ δ) :
    ∀ γ ∈ M, ‖f γ‖ ≤ δ := by
  have one : ‖f 1‖ ≤ δ := by simpa [hact] using hmul 1 M.one_mem 1 M.one_mem
  have mem {γ} (hγ : γ ∈ Subgroup.closure (Set.range e)) : γ ∈ M := h.closure_eq.le (subset_closure hγ)
  refine fun γ hγ => le_on_closure (f := (‖f ·‖)) (fun γ hγ => ?_) (h.closure_eq ▸ hf.norm) continuousOn_const
    (h.closure_eq.ge hγ)
  induction hγ using Subgroup.closure_induction with
  | mem _ hγ => obtain ⟨i, rfl⟩ := hγ; exact he i
  | one => exact one
  | mul a b ha hb h₁ h₂ =>
    simpa using norm_add_le_of_le (norm_add_le_of_le (hmul a (mem ha) b (mem hb)) ((hact a _).trans_le h₂)) h₁
  | inv a ha h₁ =>
    simpa [hact] using norm_sub_le_of_le (norm_sub_le_of_le one h₁) (hmul a (mem ha) _ (M.inv_mem (mem ha)))

theorem eq_sum [Fintype ι] [IsUltrametricDist A] (h : IsDualBasis M e β) {b : G → A} (hb : IsCharacter M b) :
    ∀ γ ∈ M, (∑ i, b (e i) • β i) γ = b γ := by
  have hs := IsCharacter.sum h.isCharacter fun i => b (e i)
  refine fun γ hγ => sub_eq_zero.1 <| norm_le_zero_iff.1 <|
    h.norm_le (hs.1.sub hb.1) (fun _ => id) (fun _ _ => rfl) (fun γ hγ γ' hγ' => ?_) (fun i => ?_) γ hγ
  · simp only [Pi.sub_apply, hs.2 γ hγ γ' hγ', hb.2 γ hγ γ' hγ', id, norm_le_zero_iff]
    ring
  · simp [h.apply_eq]

end IsDualBasis

section algebra
variable [CommRing B] [Algebra C B] [MulSemiringAction G B] {U : Subalgebra C B} {c c' : G → B}

namespace IsCoboundary

theorem congr (h : IsCoboundary M U c) (hc : ∀ γ ∈ M, c γ = c' γ) : IsCoboundary M U c' :=
  h.imp fun _ hx => ⟨hx.1, fun γ hγ => (hx.2 γ hγ).trans (hc γ hγ)⟩

theorem mono (h : IsCoboundary M U c) (hN : N ≤ M) : IsCoboundary N U c :=
  h.imp fun _ hx => ⟨hx.1, fun γ hγ => hx.2 γ (hN hγ)⟩

theorem add (h : IsCoboundary M U c) (h' : IsCoboundary M U c') : IsCoboundary M U fun γ => c γ + c' γ := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨y, hy, h'⟩ := h'
  exact ⟨x + y, U.add_mem hx hy, fun γ hγ => by rw [smul_add]; linear_combination h γ hγ + h' γ hγ⟩

theorem mul (h : IsCoboundary M U c) {w : B} (hU : w ∈ U) (hw : ∀ γ ∈ M, γ • w = w) :
    IsCoboundary M U fun γ => w * c γ := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨w * x, U.mul_mem hU hx, fun γ hγ => by rw [smul_mul', hw γ hγ, ← mul_sub, h γ hγ]⟩

end IsCoboundary

namespace HasRatio
variable [TopologicalSpace G] {α β β' : G → C} {w w' : B}

theorem self (h : IsCharacter M α) : HasRatio α M α (1 : B) := ⟨h, by simp, 0, trivial, by simp⟩

theorem zero : HasRatio α M 0 (0 : B) := ⟨.zero, by simp, 0, trivial, by simp⟩

theorem mono (h : HasRatio α M β w) (hN : N ≤ M) : HasRatio α N β w :=
  ⟨h.1.mono hN, fun γ hγ => h.2 γ (hN hγ), h.3.mono hN⟩

theorem congr (h : HasRatio α M β w) (hβ : ∀ γ ∈ M, β γ = β' γ) : HasRatio α M β' w :=
  ⟨⟨h.1.1.congr fun γ hγ => (hβ γ hγ).symm, fun a ha b hb => by
    rw [← hβ a ha, ← hβ b hb, ← hβ _ (M.mul_mem ha hb), h.1.2 a ha b hb]⟩, h.2,
    h.3.congr fun γ hγ => by rw [hβ γ hγ]⟩

theorem add (h : HasRatio α M β w) (h' : HasRatio α M β' w') : HasRatio α M (β + β') (w + w') :=
  ⟨h.1.add h'.1, fun γ hγ => by rw [smul_add, h.2 γ hγ, h'.2 γ hγ],
    (h.3.add h'.3).congr fun γ _ => by simp only [Pi.add_apply]; module⟩

theorem trans (h : HasRatio α M β w) (h' : HasRatio β M β' w') : HasRatio α M β' (w * w') :=
  ⟨h'.1, fun γ hγ => by rw [smul_mul', h.2 γ hγ, h'.2 γ hγ],
    (h'.3.add (h.3.mul trivial h'.2)).congr fun γ _ => by simp only [Algebra.smul_def]; ring⟩

theorem symm (h : HasRatio α M β w) (hα : IsCharacter M α) (hw : w * w' = 1) : HasRatio β M α w' := by
  have (γ) (hγ : γ ∈ M) : γ • w' = w' := by
    have := congrArg (γ • ·) hw
    simp only [smul_mul', h.2 γ hγ, smul_one] at this
    linear_combination w' * this - γ • w' * hw
  refine ⟨hα, this, (h.3.mul (w := -w') trivial (by simpa using this)).congr fun γ _ => ?_⟩
  simp only [Algebra.smul_def]
  linear_combination algebraMap C B (α γ) * hw

variable [SMulCommClass G C B]

theorem smul (h : HasRatio α M β w) (c : C) : HasRatio α M (c • β) (c • w) :=
  ⟨h.1.smul c, fun γ hγ => by rw [smul_comm, h.2 γ hγ],
    (h.3.mul (w := algebraMap C B c) trivial fun γ _ => smul_algebraMap γ c).congr fun γ _ => by
      simp only [← Algebra.smul_def, Pi.smul_apply, smul_eq_mul]; module⟩

theorem sub (h : HasRatio α M β w) (h' : HasRatio α M β' w') : HasRatio α M (β - β') (w - w') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem sum {ι : Type} (s : Finset ι) {β : ι → G → C} {w : ι → B} (h : ∀ i, HasRatio α M (β i) (w i))
    (c : ι → C) : HasRatio α M (∑ i ∈ s, c i • β i) (∑ i ∈ s, c i • w i) :=
  Finset.sum_hom_rel zero fun i _ _ => ((h i).smul _).add

theorem conj [IsTopologicalGroup G] [hM : M.Normal] (h : HasRatio α M β w) (hα : IsCharacter ⊤ α) (g : G) :
    HasRatio α M (fun γ => β (g⁻¹ * γ * g)) (g • w) := by
  have mem {γ} (hγ : γ ∈ M) := hM.conj_mem' γ hγ g
  obtain ⟨x, -, hx⟩ := h.3
  refine ⟨⟨h.1.1.comp (by fun_prop) fun _ => mem, fun a ha b hb => ?_⟩, fun γ hγ => ?_, g • x, trivial,
    fun γ hγ => ?_⟩
  · rw [← h.1.2 _ (mem ha) _ (mem hb)]
    group
  · simpa [mul_smul] using congrArg (g • ·) (h.2 _ (mem hγ))
  · simpa [mul_smul, smul_sub, smul_comm g (_ : C), hα.map_conj] using congrArg (g • ·) (hx _ (mem hγ))

end HasRatio
end algebra

section norm
variable [NormedCommRing B] [MulSemiringAction G B] [IsIsometricSMul G B]

@[simp] theorem norm_conj (γ : G) (x : B) : ‖γ • x‖ = ‖x‖ := by simpa using dist_smul γ x 0

theorem norm_conj_sub_le [IsUltrametricDist B] (γ : G) (x : B) : ‖γ • x - x‖ ≤ ‖x‖ :=
  norm_sub_le_of_le (norm_conj γ x).le le_rfl

end norm

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
