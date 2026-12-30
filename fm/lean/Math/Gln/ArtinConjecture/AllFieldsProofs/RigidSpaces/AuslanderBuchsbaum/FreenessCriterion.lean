import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RRegular2
open IsLocalRing RingTheory.Sequence Submodule

variable {A : Type} [CommRing A] {N : Type} [AddCommGroup N] [Module A N]

theorem descend_step [IsNoetherianRing A] {I : Ideal A} {x : A}
    (hx : Ideal.span {x} ≤ (⊥ : Ideal A).jacobson)
    (hreg : IsSMulRegular (N ⧸ I • (⊤ : Submodule A N)) x)
    {ι : Type} [Fintype ι] (n : ι → N)
    (h : ∀ a : ι → A, ∑ i, a i • n i ∈ (I ⊔ Ideal.span {x}) • (⊤ : Submodule A N) →
      ∀ i, a i ∈ I ⊔ Ideal.span {x}) :
    ∀ a : ι → A, ∑ i, a i • n i ∈ I • (⊤ : Submodule A N) → ∀ i, a i ∈ I := by
  have key : ∀ t : ℕ, ∀ a : ι → A, ∑ i, a i • n i ∈ I • (⊤ : Submodule A N) →
      ∀ i, a i ∈ I ⊔ Ideal.span {x ^ t} := by
    intro t
    induction t with
    | zero =>
      intro a _ i
      simp
    | succ t ih =>
      intro a ha i
      have h1 : ∀ i, a i ∈ I ⊔ Ideal.span {x} :=
        h a (Submodule.smul_mono_left le_sup_left ha)
      have h2 : ∀ i, ∃ u ∈ I, ∃ c : A, u + c * x = a i := by
        intro i
        obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.mp (h1 i)
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        exact ⟨u, hu, c, e⟩
      choose u hu c hc using h2
      have hsum : ∑ i, a i • n i = ∑ i, u i • n i + x • ∑ i, c i • n i := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hc i, add_smul, smul_smul, mul_comm]
      have hU : ∑ i, u i • n i ∈ I • (⊤ : Submodule A N) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hu i) Submodule.mem_top
      have hX : x • ∑ i, c i • n i ∈ I • (⊤ : Submodule A N) := by
        have := Submodule.sub_mem _ ha hU
        rwa [hsum, add_sub_cancel_left] at this
      have hC : ∑ i, c i • n i ∈ I • (⊤ : Submodule A N) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        apply hreg
        simp only [smul_zero]
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact hX
      have hc' := ih c hC i
      obtain ⟨v, hv, z, hz, e⟩ := Submodule.mem_sup.mp hc'
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [← hc i, ← e]
      have : u i + (v + d * x ^ t) * x = (u i + v * x) + d * x ^ (t + 1) := by ring
      rw [this]
      exact Submodule.add_mem_sup (I.add_mem (hu i) (I.mul_mem_right _ hv))
        (Ideal.mem_span_singleton'.mpr ⟨d, rfl⟩)
  intro a ha i
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := A ⧸ I) (Ideal.span {x}) hx
  have hmem : (Ideal.Quotient.mk I (a i) : A ⧸ I) ∈
      ⨅ t : ℕ, (Ideal.span {x}) ^ t • (⊤ : Submodule A (A ⧸ I)) := by
    refine Submodule.mem_iInf _ |>.mpr fun t => ?_
    obtain ⟨v, hv, z, hz, e⟩ := Submodule.mem_sup.mp (key t a ha i)
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [← e, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hv, zero_add, Ideal.span_singleton_pow]
    have : (Ideal.Quotient.mk I (d * x ^ t) : A ⧸ I) = x ^ t • Ideal.Quotient.mk I d := by
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  rw [hK] at hmem
  exact (Ideal.Quotient.eq_zero_iff_mem).mp ((Submodule.mem_bot A).mp hmem)


theorem minimal_indep [IsLocalRing A] [Module.Finite A N] {s : Finset N}
    (hcard : s.card = (⊤ : Submodule A N).spanFinrank) (hspan : span A (s : Set N) = ⊤) :
    ∀ a : s → A, ∑ i, a i • (i : N) ∈ (maximalIdeal A) • (⊤ : Submodule A N) →
      ∀ i, a i ∈ maximalIdeal A := by
  classical
  intro a ha k
  by_contra hk
  have hu : IsUnit (a k) := IsLocalRing.notMem_maximalIdeal.mp hk
  set P := span A ((s.erase k.1 : Finset N) : Set N)
  have hrest : ∑ i ∈ Finset.univ.erase k, a i • (i : N) ∈ P := by
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (subset_span ?_)
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    refine ⟨i.2, fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)⟩
  have hsplit : ∑ i, a i • (i : N) = a k • (k : N) + ∑ i ∈ Finset.univ.erase k, a i • (i : N) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have hk_mem : (k : N) ∈ P ⊔ (maximalIdeal A) • (⊤ : Submodule A N) := by
    have e : (k : N) = (hu.unit⁻¹ : Aˣ) • (∑ i, a i • (i : N)) -
        (hu.unit⁻¹ : Aˣ) • ∑ i ∈ Finset.univ.erase k, a i • (i : N) := by
      rw [hsplit, smul_add, add_sub_cancel_right, Units.smul_def, smul_smul]
      simp
    rw [e, sub_eq_add_neg, add_comm]
    refine Submodule.add_mem_sup (P.neg_mem (P.smul_mem _ hrest)) ?_
    exact Submodule.smul_of_tower_mem _ _ ha
  have htop : (⊤ : Submodule A N) ≤ P := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top)
      (le_of_eq (jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm)
    rw [← hspan, span_le]
    intro y hy
    by_cases hyk : y = k.1
    · rw [hyk, hspan]; exact hk_mem
    · rw [hspan]
      exact Submodule.mem_sup_left (subset_span (by simp [hyk, hy]))
  have hle := Submodule.spanFinrank_span_le_ncard_of_finite (R := A)
    (s := ((s.erase k.1 : Finset N) : Set N)) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem k.2] at hle
  have hPtop : span A ((s.erase k.1 : Finset N) : Set N) = ⊤ := top_le_iff.mp htop
  rw [hPtop, ← hcard] at hle
  have : 0 < s.card := Finset.card_pos.mpr ⟨k.1, k.2⟩
  omega

theorem free_of_isWeaklyRegular [IsNoetherianRing A] [IsLocalRing A] [Module.Finite A N]
    (l : List A) (hl : Ideal.ofList l = maximalIdeal A) (hr : IsWeaklyRegular N l) :
    Module.Free A N := by
  obtain ⟨s, hcard, hspan⟩ :=
    (Module.Finite.fg_top (R := A) (M := N)).exists_span_finset_card_eq_spanFinrank
  let n : s → N := fun i => (i : N)
  have C : ∀ k, k ≤ l.length → ∀ a : s → A, ∑ i, a i • n i ∈
      Ideal.ofList (l.take (l.length - k)) • (⊤ : Submodule A N) →
      ∀ i, a i ∈ Ideal.ofList (l.take (l.length - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, List.take_length, hl]
      exact minimal_indep hcard hspan
    | succ k ih =>
      intro hk
      have hj : l.length - (k + 1) < l.length := by omega
      set j := l.length - (k + 1) with hjdef
      have hj1 : l.length - k = j + 1 := by omega
      have ih' := ih (by omega)
      rw [hj1, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
        Ideal.ofList_append, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at ih'
      have hxm : l[j] ∈ maximalIdeal A := by
        rw [← hl]; exact Ideal.subset_span (List.getElem_mem hj)
      refine descend_step ?_ (hr.regular_mod_prev j hj) n ih'
      rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_le, Set.singleton_subset_iff]
      exact hxm
  have C0 := C l.length le_rfl
  simp only [Nat.sub_self, List.take_zero, Ideal.ofList_nil, Submodule.bot_smul] at C0
  have hli : LinearIndependent A n := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    simpa using C0 a (by rw [ha]; exact Submodule.zero_mem _) i
  have hsp : (⊤ : Submodule A N) ≤ span A (Set.range n) := by
    rw [← hspan]
    apply span_mono
    intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩
  exact Module.Free.of_basis (Module.Basis.mk hli hsp)

end ArtinAllFieldsProofs.RRegular2
