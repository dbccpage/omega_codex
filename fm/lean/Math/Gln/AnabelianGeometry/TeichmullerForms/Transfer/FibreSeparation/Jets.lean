import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Inequivalent

variable {F : Type} [Field F] [Algebra Qbar F] {t : Set F} {z z' : Point F} {f g : F} {d N : ℕ}

def maximalIdeal (t : Set F) (z : Point F) : Submodule Qbar F :=
  .span Qbar {f | f ∈ z.stalk ⊤ t ∧ z f = 0}

theorem maximalIdeal_congr (ht : IsLinearSystem ⊤ t) (h : Point.SameCentre ⊤ t z z') :
    maximalIdeal t z = maximalIdeal t z' := by
  refine congrArg (Submodule.span Qbar) (Set.ext fun f => ?_)
  rw [← h.stalk_eq ht]
  exact and_congr_right fun hf => by rw [h.value_eq ht hf]

theorem maximalIdeal_pow_mul_le (ht : IsLinearSystem ⊤ t) :
    maximalIdeal t z ^ (N + 1) * (z.localRing ht).toSubmodule ≤ maximalIdeal t z ^ (N + 1) := by
  rw [pow_succ, mul_assoc]
  gcongr
  rw [← Submodule.span_eq (z.localRing ht).toSubmodule, maximalIdeal, Submodule.span_mul_span]
  refine Submodule.span_mono (Set.mul_subset_iff.2 fun f hf g hg => ⟨(z.localRing ht).mul_mem hf.1 hg, ?_⟩)
  rw [z.value_mul (Point.mem_ring_of_mem_stalk hf.1) (Point.mem_ring_of_mem_stalk hg), hf.2, zero_mul]

theorem mul_mem_maximalIdeal_pow (ht : IsLinearSystem ⊤ t) (hf : f ∈ maximalIdeal t z ^ (N + 1))
    (hg : g ∈ z.stalk ⊤ t) : f * g ∈ maximalIdeal t z ^ (N + 1) :=
  maximalIdeal_pow_mul_le ht (Submodule.mul_mem_mul hf hg)

theorem map_mem_maximalIdeal (ht : t.Finite) {σ : F ≃+* F} (hσ : ∀ s ∈ t, σ s = s)
    (hf : f ∈ maximalIdeal t z) : σ f ∈ maximalIdeal t (z.map σ) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨s, hs, b, hb, hb₀, hbf⟩, hf₀⟩ := hf
    refine Submodule.subset_span ⟨⟨s, (Point.inChart_map hσ).2 hs, σ b,
      map_mem_chart ht hσ hs.1 hb trivial, by simpa using hb₀, ?_⟩, by simpa using hf₀⟩
    rw [← map_mul]
    exact map_mem_chart ht hσ hs.1 hbf trivial
  | zero => simp
  | add f g _ _ hf hg => simpa using add_mem hf hg
  | smul a f _ hf =>
    rw [Algebra.smul_def, map_mul, apply_algebraMap, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hf

theorem map_mem_maximalIdeal_pow (ht : t.Finite) {σ : F ≃+* F} (hσ : ∀ s ∈ t, σ s = s)
    (hf : f ∈ maximalIdeal t z ^ N) : σ f ∈ maximalIdeal t (z.map σ) ^ N := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap a =>
    rw [apply_algebraMap, pow_zero]
    exact Submodule.algebraMap_mem _
  | add f g _ _ _ hf hg => simpa using add_mem hf hg
  | mem_mul f hf n g _ hg =>
    rw [map_mul, pow_succ']
    exact Submodule.mul_mem_mul (map_mem_maximalIdeal ht hσ hf) hg

theorem exists_fg_jets {C : Coordinates F d} (hC : C.IsEtaleAt ⊤ t z) (ht : IsLinearSystem ⊤ t) (N : ℕ) :
    ∃ W : Submodule Qbar F, W.FG ∧ (z.localRing ht).toSubmodule ≤ W ⊔ maximalIdeal t z ^ (N + 1) := by
  set R := (z.localRing ht).toSubmodule
  set V := Submodule.span Qbar (Set.range fun i => C.x i - algebraMap Qbar F (z (C.x i)))
  have hsub : ∀ f ∈ z.stalk ⊤ t,
      f - algebraMap Qbar F (z f) ∈ z.stalk ⊤ t ∧ z (f - algebraMap Qbar F (z f)) = 0 := fun f hf =>
    ⟨(z.localRing ht).sub_mem hf (Subalgebra.algebraMap_mem _ _), by
      rw [z.value_sub (Point.mem_ring_of_mem_stalk hf) (z.algebraMap_mem _), z.value_algebraMap, sub_self]⟩
  have hV : V ≤ maximalIdeal t z :=
    Submodule.span_mono (Set.range_subset_iff.2 fun i => hsub _ (hC.x_mem i))
  have hR : R ≤ 1 ⊔ V * R := fun f hf => by
    obtain ⟨a, ha, h⟩ := hC.exists_eq_sum ht (hsub f hf).1 (hsub f hf).2
    rw [sub_eq_iff_eq_add'.1 h]
    exact Submodule.add_mem_sup (Submodule.algebraMap_mem _)
      (sum_mem fun i _ => Submodule.mul_mem_mul_rev (Submodule.subset_span ⟨i, rfl⟩) (ha i))
  have key (n : ℕ) : ∃ W : Submodule Qbar F, W.FG ∧ R ≤ W ⊔ V ^ n * R := by
    induction n with
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
    | succ n ih =>
      obtain ⟨W, hW, h⟩ := ih
      refine ⟨W ⊔ V ^ n, hW.sup ((Submodule.fg_span (Set.finite_range _)).pow n), h.trans ?_⟩
      calc W ⊔ V ^ n * R ≤ W ⊔ V ^ n * (1 ⊔ V * R) := by gcongr
        _ = _ := by rw [Submodule.mul_sup, mul_one, pow_succ, mul_assoc, sup_assoc]
  obtain ⟨W, hW, h⟩ := key (N + 1)
  exact ⟨W, hW, h.trans (sup_le_sup_left (le_trans (by gcongr) (maximalIdeal_pow_mul_le ht)) _)⟩

theorem exists_combination {C : Coordinates F d} (hC : C.IsEtaleAt ⊤ t z) (ht : IsLinearSystem ⊤ t) (N : ℕ) :
    ∃ J : ℕ, ∀ g : Fin J → F, (∀ i, g i ∈ z.stalk ⊤ t) →
      ∃ a : Fin J → Qbar, (∃ i, a i ≠ 0) ∧ ∑ i, a i • g i ∈ maximalIdeal t z ^ (N + 1) := by
  obtain ⟨W, hW, h⟩ := exists_fg_jets hC ht N
  have : Module.Finite Qbar W := Module.Finite.iff_fg.2 hW
  refine ⟨Module.finrank Qbar W + 1, fun g hg => ?_⟩
  choose w r hwr using fun i => Submodule.mem_sup'.1 (h (hg i))
  obtain ⟨a, ha, ha₀⟩ := (Fintype.not_linearIndependent_iff (R := Qbar) (v := w)).1 fun h => by
    simpa using h.fintype_card_le_finrank
  have ha : ∑ i, a i • (w i : F) = 0 := by simpa using congrArg Subtype.val ha
  refine ⟨a, ha₀, ?_⟩
  simp only [← hwr, smul_add, Finset.sum_add_distrib, ha, zero_add]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (r i).2

end MainClauses.AnabelianReciprocity.Forms.Transfer.Inequivalent
