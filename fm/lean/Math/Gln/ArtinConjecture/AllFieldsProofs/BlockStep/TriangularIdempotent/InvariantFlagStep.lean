import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Matrix
namespace ArtinAllFieldsProofs.IdempotentCompression

variable {k F : Type*} [Field k] [Ring F] [Algebra k F] {h : ℕ}
  (ρ : F →ₐ[k] Matrix (Fin h) (Fin h) k) (W W' : Submodule k (Fin h → k))

structure IsStep : Prop where
  le : W ≤ W'
  inv : ∀ x : F, ∀ u ∈ W, ρ x *ᵥ u ∈ W
  inv' : ∀ x : F, ∀ u ∈ W', ρ x *ᵥ u ∈ W'
  simple : ∀ N : Submodule k (Fin h → k), W ≤ N → N ≤ W' → (∀ x : F, ∀ u ∈ N, ρ x *ᵥ u ∈ N) → N = W ∨ N = W'

theorem scalar_of_forall_kill {ρ : F →ₐ[k] Matrix (Fin h) (Fin h) k} {W W' : Submodule k (Fin h → k)}
    (st : IsStep ρ W W') (χ : F →ₐ[k] k)
    (H : ∀ l : F, (∀ u ∈ W', ρ l *ᵥ u ∈ W) → χ l = 0) :
    ∀ x : F, ∀ u ∈ W', ρ x *ᵥ u - χ x • u ∈ W := by
  classical
  have key : ∀ s : Finset (Fin h → k), (∀ m ∈ s, m ∈ W') →
      (∀ l : F, (∀ m ∈ s, ρ l *ᵥ m ∈ W) → χ l = 0) → ∀ x : F, ∀ u ∈ W', ρ x *ᵥ u - χ x • u ∈ W := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _ h0
      have := h0 1 (by simp)
      simp at this
    | @insert m s hm ih =>
      intro hs hl
      by_cases h0 : ∀ l : F, (∀ m ∈ s, ρ l *ᵥ m ∈ W) → χ l = 0
      · exact ih (fun a ha => hs a (Finset.mem_insert_of_mem ha)) h0
      push Not at h0
      obtain ⟨l0, hl0, hl0χ⟩ := h0
      have hm' : m ∈ W' := hs m (Finset.mem_insert_self _ _)
      let K : Submodule k F :=
        { carrier := {l | (∀ a ∈ s, ρ l *ᵥ a ∈ W) ∧ χ l = 0}
          add_mem' := fun {a b} ha hb => ⟨fun c hc => by
            rw [map_add, Matrix.add_mulVec]; exact W.add_mem (ha.1 c hc) (hb.1 c hc), by simp [ha.2, hb.2]⟩
          zero_mem' := ⟨fun c _ => by simp, by simp⟩
          smul_mem' := fun r a ha => ⟨fun c hc => by
            rw [map_smul, Matrix.smul_mulVec]; exact W.smul_mem r (ha.1 c hc), by simp [ha.2]⟩ }
      let ev : F →ₗ[k] (Fin h → k) := (Matrix.mulVecBilin k k).flip m ∘ₗ ρ.toLinearMap
      have hev : ∀ l, ev l = ρ l *ᵥ m := fun l => rfl
      let N : Submodule k (Fin h → k) := W ⊔ K.map ev
      have hN1 : N ≤ W' := by
        refine sup_le st.le ?_
        rintro _ ⟨l, _, rfl⟩
        exact st.inv' l m hm'
      have hN2 : ∀ x : F, ∀ u ∈ N, ρ x *ᵥ u ∈ N := by
        intro x u hu
        obtain ⟨w, hw, _, ⟨l, hl', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
        rw [Matrix.mulVec_add, hev, Matrix.mulVec_mulVec, ← map_mul]
        refine Submodule.add_mem_sup (st.inv x w hw) ⟨x * l, ⟨fun a ha => ?_, by rw [map_mul, hl'.2, mul_zero]⟩, hev _⟩
        rw [map_mul, ← Matrix.mulVec_mulVec]
        exact st.inv x _ (hl'.1 a ha)
      rcases st.simple N le_sup_left hN1 hN2 with hN | hN
      · have hu0 : ρ l0 *ᵥ m ∈ W' := st.inv' l0 m hm'
        have hu1 : ρ l0 *ᵥ m ∉ W := by
          intro hc
          apply hl0χ
          apply hl l0
          intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact hc
          · exact hl0 a ha
        let U : Submodule k (Fin h → k) :=
          { carrier := {u | u ∈ W' ∧ ∀ x : F, ρ x *ᵥ u - χ x • u ∈ W}
            add_mem' := fun {a b} ha hb => ⟨W'.add_mem ha.1 hb.1, fun x => by
              rw [Matrix.mulVec_add, smul_add, add_sub_add_comm]; exact W.add_mem (ha.2 x) (hb.2 x)⟩
            zero_mem' := ⟨W'.zero_mem, fun x => by simp⟩
            smul_mem' := fun r a ha => ⟨W'.smul_mem r ha.1, fun x => by
              rw [Matrix.mulVec_smul, smul_comm, ← smul_sub]; exact W.smul_mem r (ha.2 x)⟩ }
        have hWU : W ≤ U := fun w hw => ⟨st.le hw, fun x => W.sub_mem (st.inv x w hw) (W.smul_mem _ hw)⟩
        have hU : ∀ x : F, ∀ u ∈ U, ρ x *ᵥ u ∈ U := by
          intro x u hu
          have := U.add_mem (hWU (hu.2 x)) (U.smul_mem (χ x) hu)
          rwa [sub_add_cancel] at this
        have hmem : ρ l0 *ᵥ m ∈ U := by
          refine ⟨hu0, fun x => ?_⟩
          have hK : x * l0 - χ x • l0 ∈ K := by
            refine ⟨fun a ha => ?_, by simp⟩
            rw [map_sub, map_smul, map_mul, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
            exact W.sub_mem (st.inv x _ (hl0 a ha)) (W.smul_mem _ (hl0 a ha))
          have : ev (x * l0 - χ x • l0) ∈ N := Submodule.mem_sup_right (Submodule.mem_map_of_mem hK)
          rw [hN, hev, map_sub, map_smul, map_mul, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at this
          exact this
        rcases st.simple U hWU (fun u hu => hu.1) hU with hUW | hUW
        · exact absurd (hUW ▸ hmem) hu1
        · intro x u hu
          exact ((hUW ▸ hu : u ∈ U)).2 x
      · exfalso
        have : ρ l0 *ᵥ m ∈ N := hN ▸ st.inv' l0 m hm'
        obtain ⟨w, hw, _, ⟨l, hl', rfl⟩, e⟩ := Submodule.mem_sup.1 this
        apply hl0χ
        have h2 : χ (l0 - l) = 0 := hl _ fun a ha => by
          rw [map_sub, Matrix.sub_mulVec]
          rcases Finset.mem_insert.1 ha with rfl | ha
          · rw [← e, hev, add_sub_cancel_right]; exact hw
          · exact W.sub_mem (hl0 a ha) (hl'.1 a ha)
        rwa [map_sub, hl'.2, sub_zero] at h2
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian W' : W'.FG)
  refine key s (fun a ha => hs ▸ Submodule.subset_span ha) fun l hl => H l fun u hu => ?_
  rw [← hs] at hu
  induction hu using Submodule.span_induction with
  | mem a ha => exact hl a ha
  | zero => simp
  | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact W.add_mem ha hb
  | smul r a _ ha => rw [Matrix.mulVec_smul]; exact W.smul_mem r ha

theorem exists_kill {U C : Type*} [Fintype U] [Fintype C] {W W' : Submodule k (Fin h → k)}
    (ρ : U → F →ₐ[k] Matrix (Fin h) (Fin h) k) (χ : C → F →ₐ[k] k)
    (st : ∀ u, IsStep (ρ u) W W')
    (H : ∀ u c, ¬ ∀ x : F, ∀ a ∈ W', ρ u x *ᵥ a - χ c x • a ∈ W) :
    ∃ Q : F, (∀ c, χ c Q = 1) ∧ ∀ u, ∀ a ∈ W', ρ u Q *ᵥ a ∈ W := by
  classical
  let I : U → Ideal F := fun u =>
    { carrier := {l | ∀ a ∈ W', ρ u l *ᵥ a ∈ W}
      add_mem' := fun {x y} hx hy a ha => by
        rw [map_add, Matrix.add_mulVec]; exact W.add_mem (hx a ha) (hy a ha)
      zero_mem' := fun a _ => by simp
      smul_mem' := fun r x hx a ha => by
        rw [smul_eq_mul, map_mul, ← Matrix.mulVec_mulVec]; exact (st u).inv r _ (hx a ha) }
  have right : ∀ u l r, l ∈ I u → l * r ∈ I u := fun u l r hl a ha => by
    rw [map_mul, ← Matrix.mulVec_mulVec]; exact hl _ ((st u).inv' r a ha)
  have one : ∀ c u, ∃ l ∈ I u, χ c l = 1 := by
    intro c u
    by_contra hc
    refine H u c (scalar_of_forall_kill (st u) (χ c) fun l hl => ?_)
    by_contra hne
    exact hc ⟨(χ c l)⁻¹ • l, fun a ha => by
      rw [map_smul, Matrix.smul_mulVec]; exact W.smul_mem _ (hl a ha), by simp [hne]⟩
  have all : ∀ c, ∀ s : Finset U, ∃ l, χ c l = 1 ∧ ∀ u ∈ s, l ∈ I u := by
    intro c s
    induction s using Finset.induction with
    | empty => exact ⟨1, by simp, by simp⟩
    | @insert u s _ ih =>
      obtain ⟨l, h1, h2⟩ := ih
      obtain ⟨l', h3, h4⟩ := one c u
      refine ⟨l' * l, by simp [h1, h4], fun v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact right _ _ _ h3
      · exact (I v).mul_mem_left _ (h2 v hv)
  have fin : ∀ s : Finset C, ∃ Q, (∀ c ∈ s, χ c Q = 1) ∧ ∀ u, Q ∈ I u := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp, fun u => (I u).zero_mem⟩
    | @insert c s _ ih =>
      obtain ⟨Q, h1, h2⟩ := ih
      obtain ⟨l, h3, h4⟩ := all c Finset.univ
      refine ⟨Q + l - l * Q, fun d hd => ?_, fun u => (I u).sub_mem ((I u).add_mem (h2 u) (h4 u (Finset.mem_univ u))) ((I u).mul_mem_left _ (h2 u))⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · simp [h3]
      · simp [h1 d hd]
  obtain ⟨Q, h1, h2⟩ := fin Finset.univ
  exact ⟨Q, fun c => h1 c (Finset.mem_univ c), h2⟩

end ArtinAllFieldsProofs.IdempotentCompression
