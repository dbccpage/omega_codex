import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Towers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Filter Topology Forms.Rigidity.MochizukiProPIsomorphism
open scoped commutatorElement

variable {C P B B' : Type} [NormedField C] [Group P] [TopologicalSpace P] [NormedCommRing B]
  [NormedAlgebra C B] [MulSemiringAction P B] [NormedCommRing B'] [NormedAlgebra C B'] [MulSemiringAction P B']

section
variable [SMulCommClass P C B]

variable (C P B) in
def abelianPart : Subalgebra C B where
  carrier := {x | (∀ᶠ γ : P in 𝓝 1, γ • x = x) ∧ ∀ a b : P, a • b • x = b • a • x}
  mul_mem' hx hy := ⟨(hx.1.and hy.1).mono fun γ h => by rw [smul_mul', h.1, h.2],
    fun a b => by simp only [smul_mul', hx.2 a b, hy.2 a b]⟩
  add_mem' hx hy := ⟨(hx.1.and hy.1).mono fun γ h => by rw [smul_add, h.1, h.2],
    fun a b => by simp only [smul_add, hx.2 a b, hy.2 a b]⟩
  algebraMap_mem' c := by simp

theorem mem_abelianPart_of_fixed {x : B} (h : ∀ γ : P, γ • x = x) : x ∈ abelianPart C P B :=
  ⟨.of_forall h, by simp [h]⟩

theorem smul_mem_abelianPart {x : B} (h : x ∈ abelianPart C P B) (g : P) : g • x ∈ abelianPart C P B :=
  ⟨h.1.mono fun γ hγ => by rw [h.2, hγ], fun a b => by
    rw [smul_smul a, h.2, smul_smul b, h.2 _ g, mul_smul, mul_smul, h.2]⟩

theorem exists_stabilizer [IsTopologicalGroup P] {x : B} (h : x ∈ abelianPart C P B) :
    ∃ M : OpenNormalSubgroup P, ∀ γ, γ ∈ M ↔ γ • x = x :=
  ⟨⟨⟨MulAction.stabilizer P x, Subgroup.isOpen_of_mem_nhds _ h.1⟩, ⟨fun γ (hγ : γ • x = x) g =>
    show (g * γ * g⁻¹) • x = x by rw [mul_smul, mul_smul, h.2, hγ, smul_inv_smul]⟩⟩, fun _ => .rfl⟩

theorem mem_abelianPart {M : Subgroup P} (hM : (M : Set P) ∈ 𝓝 1) (comm : ∀ a b, (a * b)⁻¹ * (b * a) ∈ M) {x : B}
    (h : ∀ γ ∈ M, γ • x = x) : x ∈ abelianPart C P B :=
  ⟨eventually_of_mem hM h, fun a b => by rw [smul_smul, smul_smul, ← inv_smul_eq_iff, smul_smul, h _ (comm b a)]⟩

theorem exists_abelian_primitive [IsUltrametricDist C] [IsUltrametricDist B] [IsIsometricSMul P B] (T : Tower C P B)
    {α β : P → C} {x : B} (hα : IsCharacter ⊤ α) (h : HasRatio α ⊤ β x) : ∃ K > 0, ∀ δ > 0, ∃ z ∈ abelianPart C P B,
      (∀ γ, ‖α γ‖ ≤ δ → ‖β γ‖ ≤ δ → γ • z = z) ∧ ∀ γ, ‖γ • z - z - (β γ • 1 - α γ • x)‖ ≤ K * δ := by
  obtain ⟨K, hK, ax⟩ := T.ax
  obtain ⟨hβ, -, z, -, hz⟩ := h
  replace hz (γ : P) : γ • z - z = β γ • 1 - α γ • x := hz γ trivial
  refine ⟨K * (‖(1 : B)‖ + ‖x‖ + 1), by positivity, fun δ hδ => ?_⟩
  let ball {a : P → C} (ha : IsCharacter ⊤ a) : Subgroup P :=
    { carrier := {γ | ‖a γ‖ ≤ δ}
      one_mem' := by simpa [ha.map_one] using hδ.le
      mul_mem' h h' := (congrArg norm (ha.2 _ trivial _ trivial)).trans_le (norm_add_le_of_le h h')
      inv_mem' {γ} h := by simpa [ha.map_inv (γ := γ) trivial] using h }
  have nhds {a : P → C} (ha : IsCharacter ⊤ a) : (ball ha : Set P) ∈ 𝓝 1 :=
    ((continuousOn_univ.1 ha.1).norm.tendsto 1).eventually_le_const (by simpa [ha.map_one])
  have comm {a : P → C} (ha : IsCharacter ⊤ a) (g g' : P) : (g * g')⁻¹ * (g' * g) ∈ ball ha := by
    change ‖a _‖ ≤ δ
    rw [ha.2 _ trivial _ trivial, ha.map_inv trivial, ha.2 _ trivial _ trivial, ha.2 _ trivial _ trivial,
      add_comm (a g), neg_add_cancel, norm_zero]
    exact hδ.le
  obtain ⟨y, fix, near⟩ := ax (ball hα ⊓ ball hβ) z ((‖(1 : B)‖ + ‖x‖ + 1) * δ) (by positivity) fun γ hγ => by
    grw [hz, norm_sub_le, norm_smul, norm_smul, show ‖α γ‖ ≤ δ from hγ.1, show ‖β γ‖ ≤ δ from hγ.2]
    linarith
  refine ⟨y, mem_abelianPart (M := ball hα ⊓ ball hβ) (inter_mem (nhds hα) (nhds hβ))
    (fun _ _ => ⟨comm hα _ _, comm hβ _ _⟩) fix, fun γ a b => fix γ ⟨a, b⟩, fun γ => ?_⟩
  rw [← hz, sub_sub_sub_comm, ← smul_sub, mul_assoc]
  exact (norm_conj_sub_le ..).trans (by rwa [norm_sub_rev])

end

variable [SMulCommClass P C B] (T : Tower C P B) (T' : Tower C P B')

def HasClass (M : Subgroup P) (φ : B) (β : P → C) : Prop :=
  ∃ u ∈ T.U, u - φ ∈ T.V ∧ ∀ γ ∈ M, γ • u - u = β γ • 1

section
variable {T} [NormOneClass B] {M : Subgroup P} {φ φ' : B} {β β' : P → C}

omit [SMulCommClass P C B] [NormOneClass B] in
theorem HasClass.mono (h : HasClass T M φ β) {N : Subgroup P} (hN : N ≤ M) : HasClass T N φ β :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun γ hγ => h.2.2 γ (hN hγ)⟩

omit [SMulCommClass P C B] [NormOneClass B] in
theorem HasClass.add (h : HasClass T M φ β) (h' : HasClass T M φ' β') : HasClass T M (φ + φ') (β + β') := by
  obtain ⟨u, hu, hv, e⟩ := h
  obtain ⟨u', hu', hv', e'⟩ := h'
  exact ⟨u + u', add_mem hu hu', add_sub_add_comm u u' φ φ' ▸ add_mem hv hv', fun γ hγ => by
    rw [smul_add, add_sub_add_comm, e γ hγ, e' γ hγ, Pi.add_apply, add_smul]⟩

omit [NormOneClass B] in
theorem HasClass.smul (h : HasClass T M φ β) (c : C) : HasClass T M (c • φ) (c • β) := by
  obtain ⟨u, hu, hv, e⟩ := h
  exact ⟨c • u, T.U.smul_mem hu c, smul_sub c u φ ▸ T.V.smul_mem hv c, fun γ hγ => by
    rw [smul_comm, ← smul_sub, e γ hγ, Pi.smul_apply, smul_assoc]⟩

omit [NormOneClass B] in
theorem HasClass.conj [hM : M.Normal] (h : HasClass T M φ β) (g : P) :
    HasClass T M (g • φ) fun γ => β (g⁻¹ * γ * g) := by
  obtain ⟨u, hu, hv, e⟩ := h
  exact ⟨g • u, T.smul_mem_U g u hu, smul_sub g u φ ▸ T.smul_mem_V g _ hv, fun γ hγ => by
    simpa [mul_smul, smul_sub, smul_comm g (_ : C)] using congrArg (g • ·) (e _ (hM.conj_mem' γ hγ g))⟩

variable (T) in
theorem exists_hasClass {M : OpenNormalSubgroup P} (h : ∀ γ ∈ M, γ • φ = φ) :
    ∃ β, HasRatio T.α₀ M.toSubgroup β (0 : B) ∧ HasClass T M.toSubgroup φ β := by
  obtain ⟨u, hu, hv⟩ := T.split φ
  exact (T.exists_character (M := M) (x := u) (fun γ _ => sub_mem (T.smul_mem_U γ u hu) hu) fun γ hγ => by
    simpa [smul_sub, h γ hγ] using sub_mem (T.smul_mem_V γ _ hv) hv).imp fun _ e => ⟨e.1, u, hu, hv, e.2⟩

variable [IsUltrametricDist B] [IsIsometricSMul P B]

variable (T) in
theorem exists_norm_class_le : ∃ K > 0, ∀ {M φ β}, HasClass T M φ β → ∀ γ ∈ M, ‖β γ‖ ≤ K * ‖φ‖ := by
  obtain ⟨K, hK, conn⟩ := T.connected
  refine ⟨K, hK, fun ⟨u, hu, hv, e⟩ γ hγ => ?_⟩
  obtain ⟨c, hc⟩ := conn u hu _ hv
  simpa [smul_sub, smul_comm γ c, e γ hγ, norm_smul] using (norm_conj_sub_le γ _).trans hc

theorem HasClass.unique (h : HasClass T M φ β) (h' : HasClass T M φ β') {γ : P} (hγ : γ ∈ M) : β γ = β' γ := by
  obtain ⟨K, -, bound⟩ := exists_norm_class_le T
  simpa [add_neg_eq_zero] using bound (h.add (h'.smul (-1))) γ hγ

end

structure IsDefect (D : B →ₗ[C] B') : Prop where
  ratio : ∃ K > 0, ∀ (M : OpenNormalSubgroup P) (φ : B), (∀ γ ∈ M, γ • φ = φ) →
    ∃ β, HasRatio T'.α₀ M.toSubgroup β (D φ) ∧ ∀ γ ∈ M, ‖β γ‖ ≤ K * ‖φ‖
  map_smul (γ : P) : ∀ φ ∈ abelianPart C P B, D (γ • φ) = γ • D φ

variable [IsUltrametricDist B] [IsIsometricSMul P B]

variable {T'} in
theorem IsDefect.difference {D : B →ₗ[C] B'} (h : IsDefect T' D) (y : P) :
    IsDefect T' (D ∘ₗ (DistribSMul.toLinearMap C B y - .id)) := by
  obtain ⟨K, hK, ratio⟩ := h.1
  refine ⟨⟨K, hK, fun M φ hφ => (ratio M (y • φ - φ) fun γ hγ => ?_).imp fun β hβ =>
    ⟨hβ.1, fun γ hγ => by grw [hβ.2 γ hγ, norm_conj_sub_le]⟩⟩, fun γ φ hφ => ?_⟩
  · simpa [smul_sub, hφ γ hγ, mul_smul, inv_smul_eq_iff] using hφ _ (M.isNormal'.conj_mem' γ hγ y)
  · exact (congrArg D (by simp [smul_sub, hφ.2 y γ])).trans (h.2 γ _ (sub_mem (smul_mem_abelianPart hφ y) hφ))

variable [IsTopologicalGroup P]

theorem exists_defect [NormOneClass B] [SMulCommClass P C B'] : ∃ D : B →ₗ[C] B', IsDefect T' D ∧
    ∀ {M : OpenNormalSubgroup P} {φ β}, IsCharacter M.toSubgroup β → HasClass T M.toSubgroup φ β →
      HasRatio T'.α₀ M.toSubgroup β (D φ) := by
  let R : Submodule C (B × B') :=
    { carrier := {x | ∃ (M : OpenNormalSubgroup P) (β : P → C), HasClass T M.toSubgroup x.1 β ∧
        HasRatio T'.α₀ M.toSubgroup β x.2}
      zero_mem' := ⟨(nonempty_openNormalSubgroup P).some, 0, ⟨0, by simp⟩, .zero⟩
      add_mem' := fun ⟨M, _, a, b⟩ ⟨M', _, a', b'⟩ =>
        ⟨M ⊓ M', _, (a.mono inf_le_left).add (a'.mono inf_le_right), (b.mono inf_le_left).add (b'.mono inf_le_right)⟩
      smul_mem' := fun c _ ⟨M, _, a, b⟩ => ⟨M, _, a.smul c, b.smul c⟩ }
  obtain ⟨D, hD⟩ := exists_linear_selection R
  have key {M : OpenNormalSubgroup P} {φ β} (hβ : IsCharacter M.toSubgroup β) (h : HasClass T M.toSubgroup φ β) :
      HasRatio T'.α₀ M.toSubgroup β (D φ) := by
    obtain ⟨w, -, -, hw⟩ := T'.exists_ratio M β hβ
    obtain ⟨N, β', h', hw'⟩ := hD φ w ⟨M, β, h, hw⟩
    have : w = D φ := HasRatio.unique (M := M ⊓ N) ((hw.mono inf_le_left).congr fun γ hγ =>
      (h.mono inf_le_left).unique (h'.mono inf_le_right) hγ) (T'.tate _) (hw'.mono inf_le_right)
    exact this ▸ hw
  obtain ⟨K, hK, bound⟩ := exists_norm_class_le T
  refine ⟨D, ⟨⟨K, hK, fun M φ hφ => (exists_hasClass T hφ).imp fun β h => ⟨key h.1.1 h.2, bound h.2⟩⟩,
    fun γ φ hφ => ?_⟩, key⟩
  obtain ⟨M, hM⟩ := exists_stabilizer hφ
  obtain ⟨β, hβ, h⟩ := exists_hasClass T fun γ => (hM γ).1
  have := (key hβ.1 h).conj T'.isCharacter γ
  exact (key this.1 (h.conj γ)).unique (T'.tate M) this

namespace IsDefect
variable {T'} [IsUltrametricDist C] {D : B →ₗ[C] B'} (hD : IsDefect T' D) {y : P} {α β : P → C} {x : B}
  (hα : IsCharacter ⊤ α) (h : HasRatio α ⊤ β x) (αy : α y = 0)
include T hD hα h αy

theorem exists_bound (βy : β y = 1) (hy : ∀ φ ∈ abelianPart C P B, D (y • φ) = D φ) :
    ∃ K > 0, ∀ φ ∈ abelianPart C P B, y • φ = φ → ‖D φ‖ ≤ K * ‖φ‖ := by
  obtain ⟨K₁, _, primitive⟩ := exists_abelian_primitive T hα h
  obtain ⟨K₂, _, ratio⟩ := hD.1
  obtain ⟨K₃, _, growth⟩ := T'.growth α β hα h.1
  refine ⟨K₃ * (K₂ * K₁), by positivity, fun φ hφ fix => ?_⟩
  obtain ⟨N, hN⟩ := exists_stabilizer hφ
  obtain ⟨M, hM, ρ, hρ, small, growth⟩ := growth N
  obtain ⟨z, hz, fixz, near⟩ := primitive ρ hρ
  replace near : ‖1 - (y • z - z)‖ ≤ K₁ * ρ := by simpa [αy, βy, norm_sub_rev] using near y
  obtain ⟨b, hb, bound⟩ := ratio M (φ * (1 - (y • z - z))) fun γ hγ => by
    simp only [smul_mul', smul_sub, smul_one, hz.2 γ y, (hN γ).1 (hM hγ), fixz γ (small γ hγ).1 (small γ hγ).2]
  have := hy _ (mul_mem hφ hz)
  rw [smul_mul', fix] at this
  simp only [mul_sub, map_sub, this, sub_self, sub_zero, mul_one] at hb
  rw [mul_assoc]
  refine growth b _ _ hb fun γ hγ => ?_
  grw [bound γ hγ, norm_mul_le, near]
  exact le_of_eq (by ring)

theorem mul_eq (βy : β y = 0) (bounded : ∃ K > 0, ∀ φ ∈ abelianPart C P B, y • φ = φ → ‖D φ‖ ≤ K * ‖φ‖)
    {a b : B'} (ha : HasRatio T'.α₀ ⊤ α a) (hb : HasRatio T'.α₀ ⊤ β b) {φ : B} (hφ : φ ∈ abelianPart C P B)
    (fix : y • φ = φ) : b * D φ = a * D (x * φ) := by
  obtain ⟨N, hN⟩ := exists_stabilizer hφ
  obtain ⟨K₁, _, primitive⟩ := exists_abelian_primitive T hα h
  obtain ⟨K₂, _, bound⟩ := bounded
  obtain ⟨K₃, _, tate⟩ := T'.tate N
  obtain ⟨u, -, hu⟩ := ha.3
  obtain ⟨v, -, hv⟩ := hb.3
  have hx : x ∈ abelianPart C P B := mem_abelianPart_of_fixed fun γ => h.2 γ trivial
  have fix₁ {γ} (hγ : γ ∈ N) : γ • D φ = D φ := by rw [← hD.2 γ φ hφ, (hN γ).1 hγ]
  have fix₂ {γ} (hγ : γ ∈ N) : γ • D (x * φ) = D (x * φ) := by
    rw [← hD.2 γ _ (mul_mem hx hφ), smul_mul', (hN γ).1 hγ, h.2 γ trivial]
  refine sub_eq_zero.1 (eq_zero_of_norm_le_mul (K₃ * (K₂ * K₁ * (‖φ‖ + 1))) fun δ hδ => ?_)
  obtain ⟨z, hz, fixz, near⟩ := primitive δ hδ
  replace fixz := fixz y (by simpa [αy] using hδ.le) (by simpa [βy] using hδ.le)
  rw [mul_assoc]
  refine tate _ (D (z * φ) - v * D φ + u * D (x * φ)) _ (by positivity) (fun γ hγ => by
    rw [smul_sub, smul_mul', smul_mul', fix₁ hγ, fix₂ hγ, ha.2 γ trivial, hb.2 γ trivial]) fun γ hγ => ?_
  refine le_trans (le_of_eq (congrArg norm ?_)) <| (bound ((γ • z - z - (β γ • 1 - α γ • x)) * φ)
    (mul_mem (sub_mem (sub_mem (smul_mem_abelianPart hz γ) hz)
      (sub_mem (Subalgebra.smul_mem _ (one_mem _) _) (Subalgebra.smul_mem _ hx _))) hφ) ?_).trans ?_
  · simp only [smul_add, smul_sub, smul_mul', fix₁ hγ, fix₂ hγ, ← hD.2 γ _ (mul_mem hz hφ), (hN γ).1 hγ, sub_mul,
      smul_mul_assoc (_ : C), one_mul, map_sub, D.map_smul]
    simp only [Algebra.smul_def] at hu hv ⊢
    linear_combination D (x * φ) * hu γ trivial - D φ * hv γ trivial
  · simp only [smul_mul', smul_sub, hz.2 y γ, fixz, fix, smul_comm y (_ : C), smul_one, h.2 y trivial]
  · grw [norm_mul_le, near, ← le_add_of_nonneg_right zero_le_one]
    exact le_of_eq (by ring)

end IsDefect
end MainClauses.AnabelianReciprocity.ProP.Descent
