import Mathlib

namespace AbsoluteGrothendieck.W80.Mult
open Submodule

section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

theorem commutingProductMultilinear_ext {n N : ℕ} (o : Fin n → E) (ho : LinearIndependent K o) (w : Fin N → E)
    (hw : LinearIndependent K w) (hsp : ∀ j, o j ∈ span K (Set.range w)) :
    ∃ (c : Fin N → E) (ι : Fin n ↪ Fin N), (∀ j, c (ι j) = o j) ∧ LinearIndependent K c ∧
      ∀ l, (∃ j, c l = o j) ∨ ∃ i, c l = w i := by
  classical
  let v : Fin n ⊕ Fin N → E := Sum.elim o w
  have hs : LinearIndepOn K v (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact ho
  obtain ⟨B, -, hsB, hspB, hliB⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  have hli : LinearIndependent K (fun x : B => v x) := hliB
  have hvB : ∀ x, v x ∈ span K (Set.range w) := by
    rintro (j | i)
    · exact hsp j
    · exact subset_span ⟨i, rfl⟩
  have hspan : span K (Set.range fun x : B => v x) = span K (Set.range w) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨x, rfl⟩
      exact hvB x
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      have h1 : v (Sum.inr i) ∈ span K (v '' B) := hspB ⟨Sum.inr i, Set.mem_univ _, rfl⟩
      rw [Set.image_eq_range] at h1
      exact h1
  have hcard : Fintype.card B = N := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hw
    rw [hspan] at h1
    rw [← h1, h2, Fintype.card_fin]
  let e : B ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let ι : Fin n ↪ Fin N := ⟨fun j => e ⟨Sum.inl j, hsB ⟨j, rfl⟩⟩, by
    intro a b hab
    have := congrArg Subtype.val (e.injective hab)
    exact Sum.inl_injective this⟩
  refine ⟨fun l => v (e.symm l), ι, fun j => ?_, hli.comp e.symm e.symm.injective, fun l => ?_⟩
  · show v (e.symm (e ⟨Sum.inl j, hsB ⟨j, rfl⟩⟩)) = o j
    rw [Equiv.symm_apply_apply]
    rfl
  · rcases h : (e.symm l : Fin n ⊕ Fin N) with j | i
    · exact Or.inl ⟨j, by simp [v, h]⟩
    · exact Or.inr ⟨i, by simp [v, h]⟩
end

section
variable {K G : Type} [Field K] [Group G] [MulSemiringAction G K]

theorem commutingProductMultilinear_sep {n : ℕ} (T : Submodule K (Fin n → K)) :
    span K (Set.range fun i : Fin n => (LinearMap.proj i : (Fin n → K) →ₗ[K] K).comp T.subtype) = ⊤ := by
  by_contra h
  obtain ⟨f, hf0, hfm⟩ := exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h) inferInstance
  apply hf0
  have ht : (Module.evalEquiv K T).symm f = 0 := by
    ext i
    have h1 : f ((LinearMap.proj i : (Fin n → K) →ₗ[K] K).comp T.subtype) = 0 := by
      have h2 : f ((LinearMap.proj i : (Fin n → K) →ₗ[K] K).comp T.subtype) ∈
          (span K (Set.range fun i : Fin n => (LinearMap.proj i : (Fin n → K) →ₗ[K] K).comp T.subtype)).map f :=
        mem_map_of_mem (subset_span ⟨i, rfl⟩)
      rw [hfm] at h2
      exact (mem_bot K).mp h2
    rw [← Module.apply_evalEquiv_symm_apply] at h1
    exact h1
  have := congrArg (Module.evalEquiv K T) ht
  simpa using this

theorem commutingProductMultilinear_fix {n : ℕ} (H : Subgroup G) (T : Submodule K (Fin n → K))
    (hT : ∀ g ∈ H, ∀ t ∈ T, (fun i => g • t i) ∈ T) :
    ∃ (r : ℕ) (b : Fin r → Fin n → K), LinearIndependent K b ∧
      span K (Set.range b) = T ∧ ∀ g ∈ H, ∀ k i, g • b k i = b k i := by
  classical
  let φ : Fin n → Module.Dual K T := fun i => (LinearMap.proj i : (Fin n → K) →ₗ[K] K).comp T.subtype
  have hφ : span K (Set.range φ) = ⊤ := commutingProductMultilinear_sep T
  obtain ⟨S, hS, hSs, hSl⟩ := exists_linearIndependent K (Set.range φ)
  rw [hφ] at hSs
  haveI : Finite S := ((Set.finite_range φ).subset hS).to_subtype
  letI : Fintype S := Fintype.ofFinite S
  let Bs : Module.Basis S K (Module.Dual K T) := Module.Basis.mk hSl (by rw [Subtype.range_coe, hSs])
  let BT : Module.Basis S K T := Bs.dualBasis.map (Module.evalEquiv K T).symm
  have hδ : ∀ s s' : S, (s' : Module.Dual K T) (BT s) = if s' = s then 1 else 0 := by
    intro s s'
    have e1 : (s' : Module.Dual K T) = Bs s' := (Module.Basis.mk_apply hSl _ s').symm
    rw [Module.Basis.map_apply, Module.apply_evalEquiv_symm_apply, e1, Module.Basis.dualBasis_apply_self]
  have hfix : ∀ g ∈ H, ∀ (s : S) i, g • (BT s : Fin n → K) i = (BT s : Fin n → K) i := by
    intro g hg s
    let t' : T := ⟨fun i => g • (BT s : Fin n → K) i, hT g hg _ (BT s).2⟩
    have h0 : t' - BT s = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff K]
      intro f
      have hf : f ∈ span K S := by rw [hSs]; trivial
      have hle : span K S ≤ LinearMap.ker (Module.Dual.eval K T (t' - BT s)) := by
        rw [span_le]
        intro f' hf'
        obtain ⟨i, hi⟩ := hS hf'
        have e2 := hδ s ⟨f', hf'⟩
        have e3 : f' t' = g • f' (BT s) := by rw [← hi]; rfl
        show f' (t' - BT s) = 0
        rw [map_sub, e3]
        change f' (BT s) = _ at e2
        rw [e2]
        split_ifs <;> simp
      exact hle hf
    intro i
    exact congrFun (congrArg Subtype.val (sub_eq_zero.mp h0)) i
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, fun k => (BT.reindex e k : Fin n → K),
    (BT.reindex e).linearIndependent.map' T.subtype T.ker_subtype, ?_, fun g hg k i => ?_⟩
  · have : (Set.range fun k => (BT.reindex e k : Fin n → K)) = T.subtype '' Set.range (BT.reindex e) := by
      rw [← Set.range_comp]; rfl
    rw [this, span_image, (BT.reindex e).span_eq, map_subtype_top]
  · simp only [Module.Basis.reindex_apply]
    exact hfix g hg _ i

end
end AbsoluteGrothendieck.W80.Mult
