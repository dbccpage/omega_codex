import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.OrderSpan
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble

section Alg
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {O B : Type} [CommRing O] [CommRing B] [Algebra O B]
  [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]

theorem mem_beta_iff {β : B} {V : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)} : V ∈ (Ideal.span {β} • ⊤ : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) ↔ ∃ W : (Matrix (Fin (n + 1)) (Fin (n + 1)) B), V = β • W := by
  rw [Submodule.ideal_span_singleton_smul]
  constructor
  · intro h
    obtain ⟨W, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h
    exact ⟨W, rfl⟩
  · rintro ⟨W, rfl⟩
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨W, Submodule.mem_top, rfl⟩

theorem mul_mem_orderSubmodule (Γs : Subgroup (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (β : B) (hmul : ∀ g ∈ Γs, ∀ h ∈ Γs, ρ (g * h) = ρ g * ρ h) {a b : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)}
    (ha : a ∈ OrderSubmodule (Γs : Set (𝔾 p)) ρ β) (hb : b ∈ OrderSubmodule (Γs : Set (𝔾 p)) ρ β) :
    a * b ∈ OrderSubmodule (Γs : Set (𝔾 p)) ρ β := by
  set M := OrderSubmodule (Γs : Set (𝔾 p)) ρ β
  set S := Submodule.span B ((fun g => (ρ g).map (algebraMap O B)) '' (Γs : Set (𝔾 p)))
  have hβl : ∀ V ∈ (Ideal.span {β} • ⊤ : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B)), ∀ W : (Matrix (Fin (n + 1)) (Fin (n + 1)) B), V * W ∈ M := by
    intro V hV W
    obtain ⟨V', rfl⟩ := mem_beta_iff.1 hV
    rw [smul_mul_assoc]
    exact Submodule.mem_sup_right (mem_beta_iff.2 ⟨_, rfl⟩)
  have hβr : ∀ V ∈ (Ideal.span {β} • ⊤ : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B)), ∀ W : (Matrix (Fin (n + 1)) (Fin (n + 1)) B), W * V ∈ M := by
    intro V hV W
    obtain ⟨V', rfl⟩ := mem_beta_iff.1 hV
    rw [mul_smul_comm]
    exact Submodule.mem_sup_right (mem_beta_iff.2 ⟨_, rfl⟩)
  have hSS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ M := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨h, hh, rfl⟩ := hz
        rw [← Matrix.map_mul, ← hmul g hg h hh]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, Γs.mul_mem hg hh, rfl⟩)
      | zero => simp
      | add z z' _ _ hz hz' => rw [mul_add]; exact Submodule.add_mem _ hz hz'
      | smul r z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hz
    | zero => simp
    | add x x' _ _ hx hx' => rw [add_mul]; exact Submodule.add_mem _ hx hx'
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.1 hb
  rw [add_mul, mul_add, mul_add]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hSS _ ha₁ _ hb₁) (hβr _ hb₂ _))
    (Submodule.add_mem _ (hβl _ ha₂ _) (hβl _ ha₂ _))

theorem one_mem_orderSubmodule (Γs : Subgroup (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (β : B) (h1 : ρ 1 = 1) : (1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) ∈ OrderSubmodule (Γs : Set (𝔾 p)) ρ β := by
  refine Submodule.mem_sup_left (Submodule.subset_span ⟨1, Γs.one_mem, ?_⟩)
  simp [h1, Matrix.map_one]

def OrderSubalgebra (Γs : Subgroup (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (β : B) (hmul : ∀ g ∈ Γs, ∀ h ∈ Γs, ρ (g * h) = ρ g * ρ h) (h1 : ρ 1 = 1) : Subalgebra B (Matrix (Fin (n + 1)) (Fin (n + 1)) B) :=
  (OrderSubmodule (Γs : Set (𝔾 p)) ρ β).toSubalgebra (one_mem_orderSubmodule Γs ρ β h1) (fun _ _ => mul_mem_orderSubmodule Γs ρ β hmul)

theorem orderSubalgebra_toSubmodule (Γs : Subgroup (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (β : B) (hmul : ∀ g ∈ Γs, ∀ h ∈ Γs, ρ (g * h) = ρ g * ρ h) (h1 : ρ 1 = 1) :
    (OrderSubalgebra Γs ρ β hmul h1).toSubmodule = OrderSubmodule (Γs : Set (𝔾 p)) ρ β :=
  Submodule.toSubalgebra_toSubmodule _ _ _

end Alg

section Props
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {O B : Type} [CommRing O] [CommRing B] [Algebra O B]
  [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]

theorem matrix_map_algebraMap_add (x y : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) : (x + y).map (algebraMap O B) = x.map (algebraMap O B) + y.map (algebraMap O B) :=
  map_add (algebraMap O B).mapMatrix x y

theorem matrix_map_algebraMap_smul (a : O) (x : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) : (a • x).map (algebraMap O B) = algebraMap O B a • x.map (algebraMap O B) := by
  ext i k; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem matrix_map_algebraMap_single (a b : Fin (n + 1)) : (Matrix.single a b (1 : O)).map (algebraMap O B) = Matrix.single a b 1 := by
  rw [Matrix.map_single, map_one]

theorem map_algebraMap_mem_span_image_rep {Γs : Set (𝔾 p)} {ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} {Z : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} (hZ : Z ∈ Submodule.span O (ρ '' Γs)) :
    Z.map (algebraMap O B) ∈ Submodule.span B ((fun g => (ρ g).map (algebraMap O B)) '' Γs) := by
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact Submodule.subset_span ⟨g, hg, rfl⟩
  | zero => simpa using Submodule.zero_mem _
  | add x y _ _ hx hy => rw [matrix_map_algebraMap_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [matrix_map_algebraMap_smul]; exact Submodule.smul_mem _ _ hx

theorem span_single_eq (β : B) : Submodule.span B (Set.range fun ab : Fin (n + 1) × Fin (n + 1) =>
    β • (Matrix.single ab.1 ab.2 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B))) = (Ideal.span {β} • ⊤ : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨ab, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self β) Submodule.mem_top
  · intro v hv
    obtain ⟨W, rfl⟩ := mem_beta_iff.1 hv
    rw [Matrix.matrix_eq_sum_single W, Finset.smul_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [show Matrix.single a b (W a b) = W a b • (Matrix.single a b 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)

theorem map_algebraMap_mem_span_image {T : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} {Z : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} (hZ : Z ∈ Submodule.span O T) :
    Z.map (algebraMap O B) ∈ Submodule.span B ((fun Z => Z.map (algebraMap O B)) '' T) := by
  induction hZ using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simpa using Submodule.zero_mem _
  | add x y _ _ hx hy => rw [matrix_map_algebraMap_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [matrix_map_algebraMap_smul]; exact Submodule.smul_mem _ _ hx

theorem span_map_eq {S T : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} (h : Submodule.span O S = Submodule.span O T) :
    Submodule.span B ((fun Z => Z.map (algebraMap O B)) '' S) =
      Submodule.span B ((fun Z => Z.map (algebraMap O B)) '' T) := by
  have key : ∀ S T : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) O), S ⊆ Submodule.span O T →
      Submodule.span B ((fun Z => Z.map (algebraMap O B)) '' S) ≤
        Submodule.span B ((fun Z => Z.map (algebraMap O B)) '' T) := by
    intro S T hST
    rw [Submodule.span_le]
    rintro _ ⟨Z, hZ, rfl⟩
    exact map_algebraMap_mem_span_image (hST hZ)
  exact le_antisymm (key S T (h ▸ Submodule.subset_span)) (key T S (h.symm ▸ Submodule.subset_span))

theorem exists_span_eq_orderSubmodule [IsDomain O] [IsPrincipalIdealRing O] (Γs : Set (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (β : B) :
    ∃ s : Finset (Matrix (Fin (n + 1)) (Fin (n + 1)) B), s.card ≤ 2 * (n + 1) ^ 2 ∧ Submodule.span B (s : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) = OrderSubmodule Γs ρ β := by
  classical
  obtain ⟨s₁, hs₁, hspan⟩ := exists_small_gen (Submodule.span O (ρ '' Γs))
  refine ⟨s₁.image (fun Z => Z.map (algebraMap O B)) ∪
    Finset.univ.image (fun ab : Fin (n + 1) × Fin (n + 1) => β • (Matrix.single ab.1 ab.2 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B))), ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h2 : (Finset.univ.image (fun ab : Fin (n + 1) × Fin (n + 1) => β • (Matrix.single ab.1 ab.2 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)))).card
        ≤ (n + 1) ^ 2 := by
      refine Finset.card_image_le.trans ?_
      simp [pow_two]
    have h1 := (Finset.card_image_le (s := s₁) (f := fun Z => Z.map (algebraMap O B))).trans hs₁
    omega
  · rw [Finset.coe_union, Submodule.span_union, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      span_single_eq, OrderSubmodule]
    congr 1
    rw [show (fun g => (ρ g).map (algebraMap O B)) '' Γs = (fun Z => Z.map (algebraMap O B)) '' (ρ '' Γs) by
      rw [Set.image_image]]
    exact span_map_eq (S := (s₁ : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) O))) hspan

theorem transpose_mem_orderSubmodule (Γs : Set (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (β : B)
    (htr : ∀ g ∈ Γs, ∃ h ∈ Γs, (ρ g).transpose = ρ h) {a : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)} (ha : a ∈ OrderSubmodule Γs ρ β) :
    a.transpose ∈ OrderSubmodule Γs ρ β := by
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
  clear ha
  rw [Matrix.transpose_add]
  refine Submodule.add_mem _ ?_ ?_
  · induction ha₁ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      obtain ⟨h, hh, e⟩ := htr g hg
      rw [← Matrix.transpose_map, e]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨h, hh, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.transpose_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ _ hx
  · obtain ⟨W, rfl⟩ := mem_beta_iff.1 ha₂
    rw [Matrix.transpose_smul]
    exact Submodule.mem_sup_right (mem_beta_iff.2 ⟨_, rfl⟩)

theorem conj_mem_orderSubmodule (Γs : Set (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (β : B) (U V : (Matrix (Fin (n + 1)) (Fin (n + 1)) B))
    (hcon : ∀ h ∈ Γs, ∃ h' ∈ Γs, U * (ρ h).map (algebraMap O B) * V = (ρ h').map (algebraMap O B))
    {a : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)} (ha : a ∈ OrderSubmodule Γs ρ β) : U * a * V ∈ OrderSubmodule Γs ρ β := by
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
  clear ha
  rw [mul_add, add_mul]
  refine Submodule.add_mem _ ?_ ?_
  · induction ha₁ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      obtain ⟨h, hh, e⟩ := hcon g hg
      rw [e]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨h, hh, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  · obtain ⟨W, rfl⟩ := mem_beta_iff.1 ha₂
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.mem_sup_right (mem_beta_iff.2 ⟨_, rfl⟩)

theorem ent_mem_J (Γs : Set (𝔾 p)) (ρ : 𝔾 p → (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) {β e : B} {ϖ δ : O}
    (he : e * (β + algebraMap O B δ) = algebraMap O B ϖ * β)
    (hδ : ∀ Z : (Matrix (Fin (n + 1)) (Fin (n + 1)) O), δ • Z ∈ Submodule.span O (ρ '' Γs)) {M' : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)}
    (h : EntIn (Ideal.span {algebraMap O B ϖ * β}) M') :
    M' ∈ Ideal.span {e} • OrderSubmodule Γs ρ β := by
  choose m hm using fun i k => Ideal.mem_span_singleton'.1 (h i k)
  set W : (Matrix (Fin (n + 1)) (Fin (n + 1)) B) := Matrix.of m
  have e1 : M' = e • ((β + algebraMap O B δ) • W) := by
    ext i k
    simp only [Matrix.smul_apply, smul_eq_mul, W, Matrix.of_apply, ← hm i k]
    linear_combination (-(m i k)) * he
  rw [e1]
  refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self e) ?_
  rw [add_smul]
  refine Submodule.add_mem _ (Submodule.mem_sup_right (mem_beta_iff.2 ⟨W, rfl⟩)) ?_
  refine Submodule.mem_sup_left ?_
  rw [Matrix.matrix_eq_sum_single W, Finset.smul_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [show Matrix.single a b (W a b) = W a b • (Matrix.single a b 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [show algebraMap O B δ • (Matrix.single a b 1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)) = (δ • (Matrix.single a b (1 : O))).map (algebraMap O B) by
    rw [matrix_map_algebraMap_smul, matrix_map_algebraMap_single]]
  exact map_algebraMap_mem_span_image_rep (hδ _)

end Props
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
