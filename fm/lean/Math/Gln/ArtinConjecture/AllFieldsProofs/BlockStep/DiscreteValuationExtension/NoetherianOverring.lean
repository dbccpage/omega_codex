import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.TraitExistence.IntermediateRingNoetherian

open Pointwise

theorem coheight_add_le_of_chain {α : Type*} [Preorder α] (E : ℕ → α) :
    ∀ n : ℕ, (∀ i < n, E i < E (i + 1)) → Order.coheight (E n) + n ≤ Order.coheight (E 0) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := Order.coheight_add_one_le (h n (by omega))
    calc Order.coheight (E (n + 1)) + ((n + 1 : ℕ) : ℕ∞)
        = (Order.coheight (E (n + 1)) + 1) + n := by push_cast; ring
      _ ≤ Order.coheight (E n) + n := by gcongr
      _ ≤ _ := h1

variable {D : Type} [CommRing D] [IsDomain D]
variable {K : Type} [Field K] [Algebra D K] [IsFractionRing D K]

def subOf (A : Subring K) (hA : ∀ r : D, algebraMap D K r ∈ A) (I : Ideal A) : Submodule D K where
  carrier := {x | ∃ y ∈ I, (y : K) = x}
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y + z, I.add_mem hy hz, by simp⟩
  zero_mem' := ⟨0, I.zero_mem, by simp⟩
  smul_mem' := by
    rintro r _ ⟨y, hy, rfl⟩
    exact ⟨⟨algebraMap D K r, hA r⟩ * y, I.mul_mem_left _ hy, by simp [Algebra.smul_def]⟩

omit [IsDomain D] [IsFractionRing D K] in
theorem subOf_mono (A : Subring K) (hA : ∀ r : D, algebraMap D K r ∈ A) {I I' : Ideal A} (h : I ≤ I') :
    subOf A hA I ≤ subOf A hA I' := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, h hy, rfl⟩

theorem chain_bound [IsNoetherianRing D] [Ring.DimensionLEOne D] (A : Subring K)
    (hA : ∀ r : D, algebraMap D K r ∈ A) {β : D} (hβ : β ≠ 0)
    (n : ℕ) (Jc : ℕ → Ideal A) (hmono : ∀ i < n, Jc i < Jc (i + 1))
    (h0 : (⟨algebraMap D K β, hA β⟩ : A) ∈ Jc 0) :
    (n : ℕ∞) ≤ Module.length D (D ⧸ Ideal.span {β}) := by
  classical
  have hle : ∀ i j, i ≤ j → j ≤ n → Jc i ≤ Jc j := by
    intro i j hij hjn
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hmono j (by omega)).le
  have hx : ∀ i : Fin n, ∃ x : A, x ∈ Jc (i + 1) ∧ x ∉ Jc i := fun i =>
    SetLike.exists_of_lt (hmono i i.2)
  choose x hx1 hx2 using hx
  obtain ⟨⟨d, hd⟩, hdi⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors D)
    (Finset.univ : Finset (Fin n)) (fun i => (x i : K))
  have hc : ∀ i : Fin n, ∃ c : D, algebraMap D K c = algebraMap D K d * (x i : K) := by
    intro i
    obtain ⟨c, hc⟩ := hdi i (Finset.mem_univ _)
    exact ⟨c, by rw [hc, Algebra.smul_def]⟩
  choose c hc using hc
  have hd0 : algebraMap D K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  set J : Ideal D := Ideal.span (insert d (Set.range c)) with hJ
  set ω : D →ₗ[D] K := LinearMap.mulLeft D (algebraMap D K d)⁻¹ ∘ₗ Algebra.linearMap D K with hωdef
  have hω : ∀ r, ω r = (algebraMap D K d)⁻¹ * algebraMap D K r := fun r => rfl
  have hωc : ∀ i, ω (c i) = (x i : K) := by
    intro i
    rw [hω, hc i, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  have hJA : ∀ j ∈ J, ω j ∈ A := by
    intro j hj
    induction hj using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨i, rfl⟩
      · rw [hω, inv_mul_cancel₀ hd0]; exact A.one_mem
      · rw [hωc]; exact (x i).2
    | zero => rw [map_zero]; exact A.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact A.add_mem hy hz
    | smul r y _ hy => rw [map_smul, Algebra.smul_def]; exact A.mul_mem (hA r) hy
  have hβJ : β • J ≤ J := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists z β J).1 hz
    exact J.smul_mem β hj
  let E : ℕ → Ideal D := fun i => (Submodule.comap ω (subOf A hA (Jc i)) ⊓ J) ⊔ β • J
  have hE : ∀ i < n, E i < E (i + 1) := by
    intro i hi
    refine lt_of_le_of_ne (sup_le_sup_right (inf_le_inf_right J
      (Submodule.comap_mono (subOf_mono A hA (hmono i hi).le))) _) ?_
    intro heq
    have hin : c ⟨i, hi⟩ ∈ E (i + 1) := by
      refine Submodule.mem_sup_left ⟨?_, ?_⟩
      · show ω (c ⟨i, hi⟩) ∈ subOf A hA (Jc (i + 1))
        rw [hωc]
        exact ⟨x ⟨i, hi⟩, hx1 ⟨i, hi⟩, rfl⟩
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨⟨i, hi⟩, rfl⟩)
    rw [← heq] at hin
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hin
    obtain ⟨y', hy', hy'e⟩ := hy.1
    obtain ⟨j, hj, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists z β J).1 hz
    apply hx2 ⟨i, hi⟩
    have hkey : x ⟨i, hi⟩ = y' + ⟨algebraMap D K β, hA β⟩ * ⟨ω j, hJA j hj⟩ := by
      apply Subtype.ext
      have h1 : ω (c ⟨i, hi⟩) = ω y + ω (β • j) := by rw [← hyz, map_add]
      rw [hωc, map_smul, Algebra.smul_def] at h1
      simp only [Subring.coe_add, Subring.coe_mul]
      rw [h1, hy'e]
    rw [hkey]
    exact (Jc i).add_mem hy' ((Jc i).mul_mem_right _ (hle 0 i (Nat.zero_le _) hi.le h0))
  have hchain := coheight_add_le_of_chain E n hE
  have hEn : E n ≤ J := sup_le inf_le_right hβJ
  have hE0 : β • J ≤ E 0 := le_sup_right
  have hcoh : Order.coheight J + n ≤ Order.coheight (β • J) :=
    calc Order.coheight J + n ≤ Order.coheight (E n) + n := by gcongr
      _ ≤ Order.coheight (E 0) := hchain
      _ ≤ Order.coheight (β • J) := Order.coheight_anti hE0
  have hβ' : β ∈ nonZeroDivisors D := mem_nonZeroDivisors_of_ne_zero hβ
  have hexact := Module.length_eq_add_of_exact (Ideal.mulQuot β J) (Ideal.quotOfMul β J)
    (Ideal.mulQuot_injective J hβ') (Ideal.quotOfMul_surjective J) (Ideal.exact_mulQuot_quotOfMul J)
  rw [Module.length_quotient, Module.length_quotient] at hexact
  have hdJ : Ideal.span {d} ≤ J := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hfin : Module.length D (D ⧸ J) ≠ ⊤ := by
    have h1 := Module.length_le_of_surjective (Submodule.factor hdJ) (Submodule.factor_surjective hdJ)
    have h2 : Ring.ord D d ≠ ⊤ := Ring.ord_ne_top hd
    exact ne_top_of_le_ne_top h2 h1
  rw [Module.length_quotient] at hfin
  rw [hexact] at hcoh
  exact (ENat.add_le_add_iff_left hfin).1 hcoh

theorem isNoetherianRing_of_between [IsNoetherianRing D] [Ring.DimensionLEOne D] (A : Subring K)
    (hA : ∀ r : D, algebraMap D K r ∈ A) : IsNoetherianRing A := by
  rw [isNoetherianRing_iff, isNoetherian_iff', WellFoundedGT,
    RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  have hs : ∀ i : ℕ, f i < f (i + 1) := fun i => (f.map_rel_iff).2 (Nat.lt_succ_self i)
  have h1 : f 1 ≠ ⊥ := ne_bot_of_gt (hs 0)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors D) (y : K)
  have hs0 : algebraMap D K (s : D) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hy0
    apply Subtype.ext
    simp only [map_zero] at has
    simpa [hs0] using has
  have hmem : (⟨algebraMap D K a, hA a⟩ : A) ∈ f 1 := by
    have : (⟨algebraMap D K a, hA a⟩ : A) = y * ⟨algebraMap D K s, hA s⟩ :=
      Subtype.ext (by simp [has])
    rw [this]
    exact Ideal.mul_mem_right _ (f 1) hy
  have hfin : Ring.ord D a ≠ ⊤ := Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha0)
  have hb := chain_bound A hA ha0 ((Ring.ord D a).toNat + 1) (fun i => f (i + 1))
    (fun i _ => hs (i + 1)) hmem
  have hb' : (((Ring.ord D a).toNat + 1 : ℕ) : ℕ∞) ≤ ((Ring.ord D a).toNat : ℕ∞) := by
    rw [ENat.natCast_toNat hfin]; exact hb
  exact absurd (Nat.cast_le.1 hb') (by omega)

end ArtinAllFieldsProofs.TraitExistence.IntermediateRingNoetherian
