import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Cochains

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology

theorem nonempty_openNormalSubgroup (P : Type) [Group P] [TopologicalSpace P] :
    Nonempty (OpenNormalSubgroup P) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup P).Normal⟩⟩

variable {C P B : Type} [NormedField C] [Group P] [TopologicalSpace P] [NormedCommRing B]
  [NormedAlgebra C B] [MulSemiringAction P B] {M : OpenNormalSubgroup P} {β : P → C}
  {w w' : B}

theorem IsCoboundary.of_mem_span [SMulCommClass P C B] {U : Subalgebra C B} {s : Set (P → C)}
    (hβ : β ∈ Submodule.span C s) (h : ∀ β ∈ s, IsCoboundary M.toSubgroup U (β · • 1)) :
    IsCoboundary M.toSubgroup U (β · • 1) := by
  induction hβ using Submodule.span_induction with
  | mem β hβ => exact h β hβ
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => simpa [add_smul] using a.add b
  | smul c _ _ a => simpa [Algebra.smul_def] using a.mul (U.algebraMap_mem c) fun γ _ => smul_algebraMap γ c

theorem HasRatio.unique [SMulCommClass P C B] {α : P → C} (h : HasRatio α M.toSubgroup β w)
    (tate : ∃ K > 0, ∀ w x : B, ∀ δ > 0, (∀ γ ∈ M, γ • w = w) → (∀ γ ∈ M, ‖γ • x - x - α γ • w‖ ≤ δ) → ‖w‖ ≤ K * δ)
    (h' : HasRatio α M.toSubgroup β w') : w = w' := by
  obtain ⟨K, -, hK⟩ := tate
  obtain ⟨x, -, hx⟩ := (h'.sub h).3
  exact sub_eq_zero.1 <| eq_zero_of_norm_le_mul K fun δ hδ => hK _ x δ hδ (h.sub h').2 fun γ hγ => by
    simpa [hx γ hγ, smul_sub] using hδ.le

namespace Tower
variable (T : Tower C P B)

theorem exists_constant {x : B} (hU : x ∈ T.U) (hV : x ∈ T.V) : ∃ c : C, x = c • 1 := by
  obtain ⟨K, -, h⟩ := T.connected
  simpa [sub_eq_zero] using h x hU x hV

theorem hasRatio_inv : HasRatio T.α₁ ⊤ T.α₀ (↑T.t⁻¹ : B) := T.hasRatio.symm T.isCharacter T.t.mul_inv

theorem smul_inv (γ : P) : γ • (↑T.t⁻¹ : B) = ↑T.t⁻¹ := T.hasRatio_inv.2 γ trivial

variable [SMulCommClass P C B]

theorem ratio_mem (h : HasRatio T.α₀ M.toSubgroup β w) : w ∈ T.U ∧ ↑T.t⁻¹ * w ∈ T.V := by
  obtain ⟨w', hU, hV, h'⟩ := T.exists_ratio M β h.1
  exact h'.unique (T.tate M) h ▸ ⟨hU, hV⟩

theorem inv_mem : ↑T.t⁻¹ ∈ T.V := by
  obtain ⟨M⟩ := nonempty_openNormalSubgroup P
  simpa using (T.ratio_mem (M := M) (.self (T.isCharacter.mono le_top))).2

section
variable [NormOneClass B]

theorem exists_character {x : B} (hU : ∀ γ ∈ M, γ • x - x ∈ T.U) (hV : ∀ γ ∈ M, γ • x - x ∈ T.V) :
    ∃ β, HasRatio T.α₀ M.toSubgroup β (0 : B) ∧ ∀ γ ∈ M, γ • x - x = β γ • 1 := by
  choose! β hβ using fun γ hγ => T.exists_constant (hU γ hγ) (hV γ hγ)
  have iso := algebraMap_isometry C B
  refine ⟨β, ⟨⟨?_, fun a ha b hb => iso.injective ?_⟩, by simp, x, trivial, fun γ hγ => by simpa using hβ γ hγ⟩, hβ⟩
  all_goals simp only [← Algebra.algebraMap_eq_smul_one] at hβ
  · exact iso.comp_continuousOn_iff.1 <|
      ((T.continuous_smul x).sub continuous_const).continuousOn.congr fun γ hγ => (hβ γ hγ).symm
  · rw [map_add, ← smul_algebraMap a (β b), ← hβ a ha, ← hβ b hb, ← hβ _ (M.mul_mem ha hb), mul_smul, smul_sub]
    ring

theorem isCoboundary_U (h : HasRatio T.α₀ M.toSubgroup β w) :
    IsCoboundary M.toSubgroup T.U fun γ => β γ • 1 - T.α₀ γ • w := by
  obtain ⟨x, -, hx⟩ := h.3
  obtain ⟨u, hu, hv⟩ := T.split x
  obtain ⟨b, hb, e⟩ := T.exists_character (M := M) (x := u - x) (fun γ hγ => by
    rw [smul_sub, sub_sub_sub_comm, hx γ hγ]
    exact sub_mem (sub_mem (T.smul_mem_U γ u hu) hu)
      (sub_mem (T.U.smul_mem (one_mem _) _) (T.U.smul_mem (T.ratio_mem h).1 _)))
    fun γ _ => sub_mem (T.smul_mem_V γ _ hv) hv
  obtain ⟨y, hy, e'⟩ := (T.kernel M b hb).1
  refine ⟨u - y, sub_mem hu hy, fun γ hγ => ?_⟩
  simp only [smul_sub] at e e' hx ⊢
  linear_combination e γ hγ - e' γ hγ + hx γ hγ

theorem isCoboundary_V (h : HasRatio T.α₀ M.toSubgroup β w) :
    IsCoboundary M.toSubgroup T.V fun γ => β γ • 1 - T.α₁ γ • (↑T.t⁻¹ * w) := by
  obtain ⟨x, -, hx⟩ := ((T.hasRatio_inv.mono le_top).trans h).3
  obtain ⟨u, hu, hv⟩ := T.split x
  obtain ⟨b, hb, e⟩ := T.exists_character (M := M) (x := u)
    (fun γ _ => sub_mem (T.smul_mem_U γ _ hu) hu) fun γ hγ => by
      have := sub_mem (T.smul_mem_V γ _ hv) hv
      rw [smul_sub, sub_sub_sub_comm, hx γ hγ] at this
      exact (T.V.toSubmodule.sub_mem_iff_left
        (T.V.sub_mem (T.V.smul_mem (one_mem _) _) (T.V.smul_mem (T.ratio_mem h).2 _))).1 this
  obtain ⟨y, hy, e'⟩ := (T.kernel M b hb).2
  refine ⟨y - (u - x), sub_mem hy hv, fun γ hγ => ?_⟩
  simp only [smul_sub] at e e' hx ⊢
  linear_combination e' γ hγ - e γ hγ + hx γ hγ

theorem exists_kernel_near [IsUltrametricDist B] [IsIsometricSMul P B] :
    ∃ K, ∀ (M : OpenNormalSubgroup P) (β : P → C), ∀ u ∈ T.U, ∀ v ∈ T.V, ∀ δ > 0,
      (∀ γ ∈ M, ‖γ • u - u - β γ • 1‖ ≤ δ) → (∀ γ ∈ M, ‖γ • v - v - β γ • 1‖ ≤ δ) →
      ∃ b, HasRatio T.α₀ M.toSubgroup b (0 : B) ∧ ∀ γ ∈ M, ‖β γ - b γ‖ ≤ K * δ := by
  obtain ⟨K, -, ax⟩ := T.ax
  obtain ⟨K', hK', conn⟩ := T.connected
  refine ⟨K' * K + 1, fun M β u hu v hv δ hδ h₁ h₂ => ?_⟩
  obtain ⟨y, hy, near⟩ := ax M.toSubgroup (u - v) δ hδ fun γ hγ => by
    convert norm_sub_le_of_le (h₁ γ hγ) (h₂ γ hγ) using 2
    rw [smul_sub]; ring
  obtain ⟨u', hu', hv'⟩ := T.split y
  obtain ⟨b, hb, e⟩ := T.exists_character (M := M) (fun γ _ => sub_mem (T.smul_mem_U γ _ hu') hu')
    fun γ hγ => by simpa [smul_sub, hy γ hγ] using sub_mem (T.smul_mem_V γ _ hv') hv'
  obtain ⟨c, hc⟩ := conn _ (sub_mem hu hu') _ (sub_mem hv hv')
  rw [show u - u' - (v - (u' - y)) = u - v - y by ring] at hc
  refine ⟨b, hb, fun γ hγ => ?_⟩
  calc ‖β γ - b γ‖ = ‖(β γ - b γ) • (1 : B)‖ := by simp [norm_smul]
    _ = ‖γ • (u - u' - c • 1) - (u - u' - c • 1) - (γ • u - u - β γ • 1)‖ := by
      simp only [smul_sub, smul_comm γ c, smul_one, sub_smul, ← e γ hγ]
      ring_nf
    _ ≤ K' * (K * δ) + δ := by grw [norm_sub_le, norm_conj_sub_le, hc, near, h₁ γ hγ]
    _ = _ := by ring

end

theorem tendsto_zero [CompactSpace P] [IsUltrametricDist B] [IsIsometricSMul P B] {n : ℕ} {e : Fin n → P}
    {b : Fin n → P → C} (he : IsDualBasis M.toSubgroup e b) {ι : Type} {l : Filter ι} {m x : ι → B}
    (hm : ∀ γ ∈ M, Tendsto (γ • m - m) l (𝓝 0))
    (hx : ∀ γ ∈ M, Tendsto (γ • x - x - T.α₀ γ • m) l (𝓝 0)) : Tendsto m l (𝓝 0) := by
  obtain ⟨K, hK, ax⟩ := T.ax
  obtain ⟨K', -, tate⟩ := T.tate M
  obtain ⟨A, hA, bound⟩ := T.isCharacter.exists_bound
  refine tendsto_zero_of_norm_le_mul (K + K' * (1 + A * K)) fun δ hδ => ?_
  have small {f : ι → B} (h : Tendsto f l (𝓝 0)) := h.norm.eventually_le_const (u := δ) (by simpa)
  filter_upwards [eventually_all.2 fun j => small (hm _ (he.mem j)),
    eventually_all.2 fun j => small (hx _ (he.mem j))] with i h₁ h₂
  have cont (x : B) : ContinuousOn (fun γ : P => γ • x - x) M.toSubgroup :=
    ((T.continuous_smul x).sub continuous_const).continuousOn
  obtain ⟨y, hy, near⟩ := ax M.toSubgroup (m i) δ hδ <|
    he.norm_le (cont _) (· • ·) norm_conj (by simp [mul_smul, smul_sub, hδ.le]) h₁
  have := tate y (x i) (δ + A * (K * δ)) (by positivity) hy <|
    he.norm_le (f := fun γ => γ • x i - x i - T.α₀ γ • y)
      ((cont _).sub ((T.isCharacter.mono le_top).1.smul continuousOn_const)) (· • ·) norm_conj
      (fun γ hγ γ' _ => (norm_le_zero_iff.2 (by
        simp only [mul_smul, smul_sub, smul_comm γ (_ : C), hy γ hγ, T.isCharacter.2 γ trivial γ' trivial, add_smul]
        ring)).trans (by positivity))
      fun j => by
        rw [show e j • x i - x i - T.α₀ (e j) • y = (e j • x - x - T.α₀ (e j) • m) i + T.α₀ (e j) • (m i - y) by
          simp [smul_sub]]
        grw [norm_add_le, h₂, norm_smul, bound, near]
  linarith [norm_le_norm_add_norm_sub' (m i) y]

end Tower

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
