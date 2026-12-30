import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem exists_orientation_sum_eq (Z : GenusWeightedGraph) : ∃ P : Z.H → Prop, (∀ θ, P (Z.ι θ) ↔ ¬ P θ) ∧
    ∀ (M : Type) [AddCommMonoid M] (f : Z.H → M), ∑ θ, f θ = ∑ θ : {θ // P θ}, (f θ + f (Z.ι θ)) := by
  let e := Fintype.equivFin Z.H
  have h1 : ∀ θ, e (Z.ι θ) < e (Z.ι (Z.ι θ)) ↔ ¬ e θ < e (Z.ι θ) := by
    intro θ
    have : e (Z.ι θ) ≠ e θ := fun h => (Z.inv θ).2 (e.injective h)
    rw [(Z.inv θ).1]; omega
  refine ⟨fun θ => e θ < e (Z.ι θ), h1, fun M _ f => ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ => e θ < e (Z.ι θ)),
    ← Finset.sum_subtype (Finset.univ.filter fun θ => e θ < e (Z.ι θ)) (by simp) (fun θ => f θ + f (Z.ι θ)), Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij' Z.ι Z.ι ?_ ?_ ?_ ?_ ?_
  · intro θ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact (h1 θ).2 h
  · intro θ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; rw [h1]; exact fun h' => h' h
  · intro θ _; exact (Z.inv θ).1
  · intro θ _; exact (Z.inv θ).1
  · intro θ _; rw [(Z.inv θ).1]

theorem graphShape_flow (hF : FlowExistence) {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (Z : GenusWeightedGraph) (y : Z.H → W)
    (h1 : ∀ θ, y (Z.ι θ) = -y θ) (h2 : ∀ w, ∑ θ with Z.s θ = w, y θ = 0) :
    Module.finrank K (Submodule.span K (Set.range y)) ≤ Module.finrank K (Submodule.span K {a : Z.H → K | Z.HalfEdgeWeightCondition a}) ∧
    (Module.finrank K (Submodule.span K {a : Z.H → K | Z.HalfEdgeWeightCondition a}) ≤ Module.finrank K (Submodule.span K (Set.range y)) → ∀ θ, Z.Br θ ↔ y θ = 0) := by
  let T : Module.Dual K W →ₗ[K] (Z.H → K) := LinearMap.pi fun θ => Module.Dual.eval K W (y θ)
  have hT : ∀ χ θ, T χ θ = χ (y θ) := fun _ _ => rfl
  have hf : ∀ χ, Z.HalfEdgeWeightCondition (T χ) := fun χ => ⟨fun θ => by simp [hT, h1], fun w => by simp only [hT]; rw [← map_sum, h2, map_zero]⟩
  have hle : LinearMap.range T ≤ Submodule.span K {a : Z.H → K | Z.HalfEdgeWeightCondition a} := by
    rintro _ ⟨χ, rfl⟩; exact Submodule.subset_span (hf χ)
  have hk : LinearMap.ker T ≤ (Submodule.span K (Set.range y)).dualAnnihilator := by
    intro χ h
    rw [Submodule.mem_dualAnnihilator]
    have : Submodule.span K (Set.range y) ≤ LinearMap.ker χ := by
      rw [Submodule.span_le]; rintro _ ⟨θ, rfl⟩; exact congrFun h θ
    exact this
  have e1 := LinearMap.finrank_range_add_finrank_ker T
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span K (Set.range y))
  have e3 := Submodule.finrank_mono hk
  have e4 := Submodule.finrank_mono hle
  rw [Subspace.dual_finrank_eq] at e1
  refine ⟨by omega, fun h θ => ?_⟩
  have he := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [(hF Z K).1]
  constructor
  · intro h
    exact (Module.forall_dual_apply_eq_zero_iff K (y θ)).1 fun χ => h _ (hf χ)
  · intro h a ha
    have : a ∈ LinearMap.range T := he ▸ Submodule.subset_span ha
    obtain ⟨χ, rfl⟩ := this
    rw [hT, h, map_zero]

theorem graphShape_core (hF : FlowExistence) {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (Z : GenusWeightedGraph) (hZ : Z.IsConnectedGraph) (x : Z.H → W)
    (h1 : ∀ θ, ∃ u : K, x (Z.ι θ) = u • x θ) (h2 : ∀ w, ∑ θ with Z.s θ = w, x θ = 0) :
    Module.finrank K (Submodule.span K (Set.range x)) ≤ Module.finrank K (Submodule.span K {a : Z.H → K | Z.HalfEdgeWeightCondition a}) ∧
    (Module.finrank K (Submodule.span K {a : Z.H → K | Z.HalfEdgeWeightCondition a}) ≤ Module.finrank K (Submodule.span K (Set.range x)) → ∀ θ, Z.Br θ ↔ x θ = 0) := by
  have h3 : ∀ θ, ∃ u : K, u ≠ 0 ∧ x (Z.ι θ) = u • x θ := by
    intro θ
    obtain ⟨u, hu⟩ := h1 θ
    by_cases h : u = 0
    · obtain ⟨u', hu'⟩ := h1 (Z.ι θ)
      rw [h, zero_smul] at hu
      rw [hu, smul_zero, (Z.inv θ).1] at hu'
      exact ⟨1, one_ne_zero, by rw [hu, hu', smul_zero]⟩
    · exact ⟨u, h, hu⟩
  choose u hu0 hu using h3
  obtain ⟨P, hP, hS⟩ := exists_orientation_sum_eq Z
  have hsum : ∀ (φ : Z.V → K) w, ∑ θ with Z.s θ = w, φ (Z.s θ) • x θ = 0 := by
    intro φ w
    rw [Finset.sum_congr rfl (g := fun θ => φ w • x θ) (fun θ h => by rw [(Finset.mem_filter.1 h).2]), ← Finset.smul_sum, h2, smul_zero]
  let δ : (Z.V → K) →ₗ[K] ({θ // P θ} → K) := LinearMap.pi fun θ => LinearMap.proj (Z.s θ) + u θ • LinearMap.proj (Z.s (Z.ι θ))
  have hδ : ∀ φ θ, δ φ θ = φ (Z.s θ) + u θ * φ (Z.s (Z.ι θ)) := fun _ _ => rfl
  by_cases hi : LinearMap.ker δ = ⊥
  · let X : ({θ // P θ} → K) →ₗ[K] W := Fintype.linearCombination K fun θ => x θ
    have hk : LinearMap.range δ ≤ LinearMap.ker X := by
      rintro _ ⟨φ, rfl⟩
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
      have := hS W fun θ => φ (Z.s θ) • x θ
      rw [← Finset.sum_fiberwise (g := Z.s), Finset.sum_eq_zero (fun w _ => hsum φ w)] at this
      rw [this]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [hδ, hu, add_smul, smul_smul, mul_comm]
    have hr : Submodule.span K (Set.range x) ≤ LinearMap.range X := by
      rw [Fintype.range_linearCombination, Submodule.span_le]
      rintro _ ⟨θ, rfl⟩
      by_cases h : P θ
      · exact Submodule.subset_span ⟨⟨θ, h⟩, rfl⟩
      · have := hu (Z.ι θ)
        rw [(Z.inv θ).1] at this
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, (hP θ).2 h⟩, rfl⟩)
    have e1 := LinearMap.finrank_range_add_finrank_ker X
    have e2 := LinearMap.finrank_range_add_finrank_ker δ
    have e3 := Submodule.finrank_mono hk
    have e4 := Submodule.finrank_mono hr
    have e5 := (hF Z K).2.2 hZ
    have e6 := hS ℕ fun _ => 1
    rw [hi, finrank_bot] at e2
    simp only [Module.finrank_fintype_fun_eq_card] at e1 e2
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at e6
    exact ⟨by omega, fun h => by omega⟩
  · obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    have hφ1 : ∀ θ, P θ → φ (Z.s θ) + u θ * φ (Z.s (Z.ι θ)) = 0 := fun θ h => congrFun hφ ⟨θ, h⟩
    have hne : ∀ w, φ w ≠ 0 := by
      intro w hw
      apply hφ0
      funext v
      refine hZ.2 (fun v => φ v = 0) (fun θ h0 => ?_) w v hw
      by_cases h : P θ
      · have := hφ1 θ h
        rw [h0, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_left (hu0 θ)
      · have := hφ1 _ ((hP θ).2 h)
        rwa [(Z.inv θ).1, h0, mul_zero, add_zero] at this
    have ha : ∀ θ, P θ → φ (Z.s (Z.ι θ)) • x (Z.ι θ) = -(φ (Z.s θ) • x θ) := by
      intro θ h
      rw [hu, smul_smul, ← neg_smul]; congr 1; linear_combination hφ1 θ h
    have hy := graphShape_flow (K := K) hF Z (fun θ => φ (Z.s θ) • x θ) (fun θ => by
      by_cases h : P θ
      · exact ha θ h
      · have := ha _ ((hP θ).2 h)
        rw [(Z.inv θ).1] at this
        simp only [this, neg_neg]) (hsum φ)
    have he : Submodule.span K (Set.range fun θ => φ (Z.s θ) • x θ) = Submodule.span K (Set.range x) := by
      apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨θ, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, rfl⟩)
      · exact (Submodule.smul_mem_iff _ (hne (Z.s θ))).1 (Submodule.subset_span ⟨θ, rfl⟩)
    rw [he] at hy
    refine ⟨hy.1, fun h θ => ?_⟩
    rw [hy.2 h, smul_eq_zero]; simp [hne]

theorem eu_eq_two_mul_sum_genus_sub_card (Z : GenusWeightedGraph) : Z.eu = 2 * ∑ v, (Z.g v : ℤ) - 2 * Fintype.card Z.V + Fintype.card Z.H := by
  have : ∀ v, ({η | Z.s η = v}.ncard : ℤ) = ∑ η with Z.s η = v, 1 := by
    intro v
    rw [Set.ncard_eq_toFinset_card']; simp
  simp only [GenusWeightedGraph.eu, GenusWeightedGraph.dg, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_fiberwise Finset.univ Z.s fun _ => (1 : ℤ)]
  simp [mul_comm]

theorem finrank_le_finrank_add_finrank_flowSpace (hF : FlowExistence) {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (h2 : (2 : K) ≠ 0) (Y Z : GenusWeightedGraph) (hY : Y.IsConnectedGraph)
    (q : Y.V → Z.V) (r : Y.H → Z.H) (hr : r.Surjective) (hs : ∀ η, Z.s (r η) = q (Y.s η) ∧ Z.ι (r η) = r (Y.ι η))
    (t : W → Y.V → Y.V) (ht : ∀ a v, q (t a v) = q v) (hη : ∀ η η', r η = r η' → ∃ a, Y.s η' = t a (Y.s η) ∧ Y.s (Y.ι η') = t a (Y.s (Y.ι η)))
    (D : Submodule K W) (g : Y.V → W) (hg : ∀ a v, g (t a v) - a - g v ∈ D) :
    Module.finrank K W ≤ Module.finrank K D + Module.finrank K (Submodule.span K {a : Z.H → K | Z.HalfEdgeWeightCondition a}) := by
  let σ := Function.surjInv hr
  let β : Z.H → W := fun θ => g (Y.s (σ θ)) - g (Y.s (Y.ι (σ θ)))
  let L := (Submodule.span K {a : Z.H → K | Z.HalfEdgeWeightCondition a}).map (Fintype.linearCombination K β)
  have htop : D ⊔ L = ⊤ := by
    by_contra h
    obtain ⟨χ, hχ0, hχ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hD : ∀ a v, χ (g (t a v)) = χ a + χ (g v) := by
      intro a v
      have := hχ (Submodule.mem_sup_left (hg a v))
      simp only [LinearMap.mem_ker, map_sub] at this
      linear_combination this
    have hβ : ∀ η, χ (β (r η)) = χ (g (Y.s η)) - χ (g (Y.s (Y.ι η))) := by
      intro η
      obtain ⟨a, h1, h2⟩ := hη η (σ (r η)) (Function.surjInv_eq hr _).symm
      simp only [β, map_sub, h1, h2, hD]; ring
    obtain ⟨φ, hφ⟩ := (hF Z K).2.1 (fun θ => χ (β θ)) (fun a ha => by
      have := hχ (Submodule.mem_sup_right (Submodule.mem_map_of_mem (Submodule.subset_span ha)))
      simpa [Fintype.linearCombination_apply] using this)
    apply hχ0
    ext a
    obtain ⟨v⟩ := hY.1
    have := hY.2 (fun w => 2 * χ (g w) - φ (q w) = 2 * χ (g v) - φ (q v)) (fun η h => by
      have := hφ (r η)
      rw [(hs η).2, hβ, hβ, (hs η).1, (hs _).1, (Y.inv η).1] at this
      linear_combination h - this) v (t a v) rfl
    rw [ht, hD] at this
    have h3 : 2 * χ a = 0 := by linear_combination this
    simpa [h2] using h3
  have e1 := Submodule.finrank_add_le_finrank_add_finrank D L
  have e2 : Module.finrank K L ≤ _ := Submodule.finrank_map_le _ _
  rw [htop, finrank_top] at e1
  omega

theorem finrank_sup_le_add_sum {K W J : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (I : Submodule K W) (D : J → Submodule K W) (n : J → ℕ)
    (h : ∀ j, Module.finrank K (D j) ≤ n j + Module.finrank K (D j ⊓ I : Submodule K W)) (s : Finset J) :
    Module.finrank K (I ⊔ s.sup D : Submodule K W) ≤ Module.finrank K I + ∑ j ∈ s, n j := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq]; simp
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj, sup_left_comm]
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq (D j) (I ⊔ s.sup D)
    have e2 : Module.finrank K (D j ⊓ I : Submodule K W) ≤ Module.finrank K (D j ⊓ (I ⊔ s.sup D) : Submodule K W) :=
      Submodule.finrank_mono (inf_le_inf_left _ le_sup_left)
    have := h j
    omega

theorem exists_zmod_module_of_elementaryAbelian (p : ℕ) [Fact p.Prime] {Γ : Type} [Group Γ] (G : Subgroup Γ) (h : IsElementaryAbelianQuotient p ⊥ G) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod p) W), Nonempty (Multiplicative W ≃* G) := by
  let _ : CommGroup G := { (inferInstance : Group G) with
    mul_comm := fun a b => by
      have := ((h a a.2).2 b b.2)
      rw [Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact Subtype.ext this }
  refine ⟨Additive G, inferInstance, AddCommGroup.zmodModule fun a => ?_, ⟨MulEquiv.refl _⟩⟩
  exact Subtype.ext (h _ (Additive.toMul a).2).1

end ProPGrothendieck.NodalCurveReduction
