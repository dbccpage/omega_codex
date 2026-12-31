import Gln.AnabelianGeometry.CoveringTowers.Cyclic.FirstOrder

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Submodule Matrix

variable {S M W : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup W] [Module S W]
  {σ : S ≃+* S} {p d : ℕ} {I J : Ideal S}

theorem prod_mem_smul_top_iff {w : S × W} :
    w ∈ J • (⊤ : Submodule S (S × W)) ↔ w.1 ∈ J ∧ w.2 ∈ J • (⊤ : Submodule S W) :=
  ⟨fun h => ⟨by simpa using map_mem_smul_top (.fst S S W) h, map_mem_smul_top (.snd S S W) h⟩,
    fun h => by
      simpa using add_mem (smul_mem_smul h.1 (mem_top (R := S) (x := ((1, 0) : S × W))))
        (map_mem_smul_top (.inr S S W) h.2)⟩

theorem span_sup_le_of_sub_mem {a b : Fin d → S} (h : ∀ i, a i - b i ∈ J) :
    Ideal.span (Set.range a) ⊔ J ≤ Ideal.span (Set.range b) ⊔ J :=
  sup_le (Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
    mem_sup.2 ⟨b i, Ideal.subset_span ⟨i, rfl⟩, _, h i, by ring⟩)) le_sup_right

namespace Coresolution

variable (F : Coresolution S M)

theorem dualMap_surjective : Function.Surjective F.ι.dualMap := fun l =>
  (F.dual.exists_dual l (by simp)).imp fun _ h => LinearMap.ext h

theorem ι_injective [Module.IsReflexive S M] : Function.Injective F.ι := fun m m' h =>
  (Module.evalEquiv S M).injective <| LinearMap.ext fun l => by
    obtain ⟨l, rfl⟩ := F.dualMap_surjective l
    simp [h]

theorem exists_ι_eq [Module.IsReflexive S M] {u} (hu : F.d₀ u = 0) : ∃ m, F.ι m = u := by
  obtain ⟨φ, hφ⟩ : Module.Dual.eval S _ u ∈ LinearMap.range F.ι.dualMap.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ F.dualMap_surjective,
      mem_dualAnnihilator]
    intro l hl
    obtain ⟨l', e⟩ := F.dual₀.exists_dual l fun m => LinearMap.congr_fun hl m
    simp [← e, hu]
  obtain ⟨m, rfl⟩ := (Module.evalEquiv S M).surjective φ
  exact ⟨m, funext fun i => LinearMap.congr_fun hφ (.proj i)⟩

structure Display (d : ℕ) (x : Fin F.n₁ → S) where
  a : Fin d → S
  b : Fin d → S
  v : (Fin d → S) →ₗ[S] Fin F.n₀ → S
  a_b : a ⬝ᵥ b = 0
  v_a : v a = 0
  d_v : ∀ c, F.d₀ (v c) = (c ⬝ᵥ b) • x
  exact₁ : ∀ c, c ⬝ᵥ b = 0 → v c = 0 → ∃ s : S, s • a = c
  exact₂ : ∀ (s : S) u, F.d₀ u = s • x → ∃ c, c ⬝ᵥ b = s ∧ v c = u

variable {F}

theorem Display.exists_surjective [Module.IsReflexive S M] {x} (H : F.Display d x) :
    ∃ π : LinearMap.ker (Fintype.linearCombination S H.b) →ₗ[S] M, Function.Surjective π ∧
      ∀ c, π c = 0 ↔ ∃ s : S, c.1 = s • H.a := by
  choose π hπ using fun c : LinearMap.ker (Fintype.linearCombination S H.b) =>
    F.exists_ι_eq (u := H.v c) (by rw [H.d_v, show c.1 ⬝ᵥ H.b = 0 from c.2, zero_smul])
  refine ⟨⟨⟨π, fun _ _ => F.ι_injective (by simp [hπ])⟩, fun _ _ => F.ι_injective (by simp [hπ])⟩,
    fun m => ?_, fun c => ⟨fun (h : π c = 0) => ?_, fun ⟨s, hs⟩ => F.ι_injective ?_⟩⟩
  · obtain ⟨c, hc, e⟩ := H.exact₂ 0 (F.ι m) (by simp [F.dual₀.comp])
    exact ⟨⟨c, hc⟩, F.ι_injective ((hπ _).trans e)⟩
  · exact (H.exact₁ c c.2 (by simp [← hπ, h])).imp fun _ => Eq.symm
  · simp [hπ, hs, H.v_a]

theorem Display.exists_matrix {x} (H : F.Display d x) (Φ : F.ChainMap σ) {α : S}
    (hα : Φ.one x - α • x ∈ LinearMap.range F.d₀) :
    ∃ (A : Matrix (Fin d) (Fin d) S) (s : S), A *ᵥ H.b = α • (σ ∘ H.b) ∧ s • H.a = (σ ∘ H.a) ᵥ* A := by
  obtain ⟨u, hu⟩ := hα
  choose A hA hv using fun i => H.exact₂ (α * σ (H.b i))
    (Φ.zero (H.v (Pi.single i 1)) - σ (H.b i) • u) (by
      rw [map_sub, ← Φ.one_d, H.d_v, map_smul F.d₀, hu, map_smulₛₗ, single_dotProduct, one_mul,
        RingHom.coe_coe]
      module)
  have e : Matrix.of A *ᵥ H.b = α • (σ ∘ H.b) := funext hA
  have h₀ : ∑ i, σ (H.a i) * σ (H.b i) = 0 := by simpa [dotProduct] using congrArg σ H.a_b
  refine ⟨.of A, (H.exact₁ _ ?_ ?_).imp fun _ hs => ⟨e, hs⟩⟩
  · rw [← dotProduct_mulVec, e, dotProduct_smul]
    exact smul_eq_zero_of_right _ h₀
  · have h₁ := congrArg Φ.zero H.v_a
    rw [pi_eq_sum_univ' H.a] at h₁
    simp only [map_sum, map_smulₛₗ, map_zero, RingHom.id_apply, RingHom.coe_coe] at h₁
    rw [show (σ ∘ H.a) ᵥ* Matrix.of A = ∑ i, σ (H.a i) • A i from vecMul_eq_sum _ _]
    simp [hv, smul_sub, h₁, smul_smul, ← Finset.sum_smul, h₀]

variable [IsLocalRing S] [IsNoetherianRing S]

theorem Cone.exists_display (K : F.Cone p I J d) (h : IsRegularIdeal J) (hx : F.d₁ K.x = 0) :
    ∃ H : F.Display d K.x, (∀ i, K.a i - H.a i ∈ J) ∧
      ∀ c, c ⬝ᵥ K.b - c ⬝ᵥ H.b ∈ J ∧ K.v c - H.v c ∈ J • (⊤ : Submodule S _) := by
  obtain ⟨g, hg⟩ : ∃ g : S × (Fin F.n₀ → S) →ₗ[S] Fin F.n₁ → S, ∀ w, g w = F.d₀ w.2 - w.1 • K.x :=
    ⟨F.d₀ ∘ₗ .snd _ _ _ - (LinearMap.fst _ _ _).smulRight K.x, fun _ => rfl⟩
  obtain ⟨-, l₂⟩ := h.exact_and_lift (f := g) (g := F.d₁) (by simp [hg, hx, F.dual₁.comp]) fun y hy => by
    obtain ⟨s, hs⟩ := K.exact₃ y hy
    obtain ⟨_, ⟨u, rfl⟩, z, hz, e⟩ := mem_sup.1 hs
    exact ⟨(-s, u), by convert hz using 1; rw [hg, eq_sub_of_add_eq' e]; module⟩
  choose w hw hw' using fun i => l₂ (K.b i, K.v (Pi.single i 1))
    (by simpa [hg] using K.d_v (Pi.single i 1))
  let f := Fintype.linearCombination S w
  have hf (c) : (f c).1 = c ⬝ᵥ fun i => (w i).1 := by
    simp [f, Fintype.linearCombination_apply, Prod.fst_sum, dotProduct]
  have hgf (c) : g (f c) = 0 := by simp [f, Fintype.linearCombination_apply, hw]
  have hc (c) : (c ⬝ᵥ K.b, K.v c) - f c ∈ J • (⊤ : Submodule S _) := by
    convert sum_mem fun i (_ : i ∈ Finset.univ) => smul_mem _ (c i) (hw' i) using 1
    simp only [smul_sub, Finset.sum_sub_distrib]
    refine congrArg (· - f c) (Prod.ext (by simp [Prod.fst_sum, dotProduct]) ?_)
    simpa [Prod.snd_sum] using congrArg K.v (pi_eq_sum_univ' c)
  obtain ⟨e₂, l₁⟩ := h.exact_and_lift hgf fun y hy => (K.exact₂ y.1 y.2 (hg y ▸ hy)).imp fun c e => by
    simpa using add_mem ((prod_mem_smul_top_iff (w := y - (c ⬝ᵥ K.b, K.v c))).2 e) (hc c)
  obtain ⟨a, ha, ha'⟩ := l₁ K.a
    ((sub_mem_iff_right _ (prod_mem_smul_top_iff.2 ⟨K.a_b, K.v_a⟩)).1 (hc K.a))
  obtain ⟨e₁, -⟩ := h.exact_and_lift (f := .toSpanSingleton S _ a) (g := f) (by simp [ha]) fun c e => by
    have := prod_mem_smul_top_iff.1 ((sub_mem_iff_left _ e).1 (hc c))
    exact (K.exact₁ c this.1 this.2).imp fun s hs => by
      simpa [smul_sub] using add_mem hs (smul_mem _ s ha')
  refine ⟨⟨a, fun i => (w i).1, .snd _ _ _ ∘ₗ f, by simp [← hf, ha], by simp [ha], fun c => ?_,
    fun c h₁ h₂ => e₁ c (Prod.ext ((hf c).trans h₁) h₂), fun s u e => ?_⟩, fun i => ?_, fun c => ?_⟩
  · rw [← sub_eq_zero, ← hf]
    exact (hg _).symm.trans (hgf c)
  · exact (e₂ (s, u) (by simp [hg, e])).imp fun c hc => by simp [← hf, hc]
  · simpa using map_mem_smul_top (.proj i) ha'
  · simpa [← hf] using prod_mem_smul_top_iff.1 (hc c)

theorem Cone.exists_monad [Module.IsReflexive S M] (K : F.Cone p I J d) (h : IsFixedLocus σ p I J)
    (φ : M ≃+ M) (hφ : ∀ (a : S) m, φ (a • m) = σ a • φ m)
    (hd : ∀ (b : Fin d → S) (A : Matrix (Fin d) (Fin d) S), Ideal.span (Set.range b) = I →
      Ideal.span (Set.range (A *ᵥ b)) = I → IsUnit A.det) :
    (∃ (x : _) (H : F.Display d x), Ideal.span (Set.range H.a) = I ∧ Ideal.span (Set.range H.b) = I) ∧
      ∀ s ∈ I, ∀ u, F.d₀ u ∈ J • (⊤ : Submodule S _) → ∃ m, F.ι m - s • u ∈ J • (⊤ : Submodule S _) := by
  obtain ⟨Φ, hΦ⟩ := F.exists_isOnto h.sub_mem φ hφ
  obtain ⟨K, hx⟩ := K.exists_cocycle h hΦ
  obtain ⟨H, ha, hv⟩ := K.exists_display h.toIsRegularIdeal hx
  have hI (s) (hs : s ∈ I) : s • K.x ∈ LinearMap.range F.d₀ :=
    K.mem_range h hΦ (K.smul_mem_iff.2 hs) (by simp [hx])
  have hb : Ideal.span (Set.range H.b) = I := Ideal.ext fun s => by
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨?_, fun hs => ?_⟩
    · rintro ⟨c, rfl⟩
      exact K.smul_mem_iff.1 (mem_sup_left ⟨_, H.d_v c⟩)
    · obtain ⟨u, hu⟩ := hI s hs
      exact (H.exact₂ s u hu).imp fun _ => And.left
  refine ⟨⟨_, H, h.nakayama _ ?_ (Eq.trans (le_antisymm
    (span_sup_le_of_sub_mem fun i => sub_mem_comm_iff.1 (ha i)) (span_sup_le_of_sub_mem ha)) K.span_a),
    hb⟩, fun s hs u hu => ?_⟩
  · obtain ⟨α, hu, hα⟩ := K.exists_eigenvalue h hΦ
    obtain ⟨A, s, e₁, e₂⟩ := H.exists_matrix Φ (K.mem_range h hΦ hα (by simp [← Φ.two_d, hx]))
    have hA : IsUnit A.det := hd _ _ hb <| by
      rw [e₁, Pi.smul_def, Set.range_smul, Ideal.span, span_smul_eq_of_isUnit _ _ hu, Set.range_comp,
        ← Ideal.span, ← Ideal.map_span, hb, ← Ideal.comap_symm]
      ext t
      have := K.le (h.sub_mem (σ.symm t))
      rw [σ.apply_symm_apply] at this
      exact ⟨fun ht => (I.sub_mem_iff_left ht).1 this, fun ht => (I.sub_mem_iff_right ht).1 this⟩
    have e : σ ∘ H.a = (s • H.a) ᵥ* A⁻¹ := by rw [e₂, vecMul_vecMul, mul_nonsing_inv _ hA, vecMul_one]
    refine (Ideal.span_le (I := (Ideal.span (Set.range H.a)).comap σ)).2
      (Set.range_subset_iff.2 fun i => ?_)
    change (σ ∘ H.a) i ∈ Ideal.span (Set.range H.a)
    simp only [e, vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ s (Ideal.subset_span (Set.mem_range_self (f := H.a) k)))
  · obtain ⟨c, h₁, h₂⟩ := K.exact₂ 0 u (by simpa using hu)
    obtain ⟨w, hw⟩ := hI s hs
    refine (F.exists_ι_eq (u := s • H.v c - (c ⬝ᵥ H.b) • w) ?_).imp fun m hm => ?_
    · rw [map_sub, map_smul, map_smul, hw, H.d_v]
      module
    · convert sub_mem (smul_mem_smul (add_mem h₁ (hv c).1) (mem_top (x := w)))
        (smul_mem _ s (add_mem h₂ (hv c).2)) using 1
      rw [hm]
      module

end Coresolution

end MainClauses.AnabelianReciprocity.Tower.Cyclic
