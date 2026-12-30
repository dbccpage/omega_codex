import Mathlib

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities
open Module Submodule

theorem sh_rank {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V] [FiniteDimensional K V'] (S : Set V) (d : V) (d' : V') (hd : d' ≠ 0)
    (W : Submodule K V') (hdW : d' ∈ W) (f : S → V') (hf : ∀ s, f s ∈ W)
    (hrel : ∀ (ι : Type) (T : Finset ι) (s : ι → S) (c : ι → K),
      ∑ i ∈ T, c i • f (s i) ∈ span K {d'} → ∑ i ∈ T, c i • (s i : V) ∈ span K {d}) :
    finrank K (span K S) - 1 ≤ finrank K W - 1 := by
  let π := (span K {d}).mkQ
  let π' := (span K {d'}).mkQ
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' K (fun s : S => π s)
  haveI : Finite κ := hli.finite
  haveI : Fintype κ := Fintype.ofFinite κ
  have h1 : finrank K (span K S) ≤ Fintype.card κ + 1 := by
    have e1 : (span K S).map π = span K (Set.range ((fun s : S => π s) ∘ a)) := by
      rw [hsp, map_span]
      congr 1
      ext x; simp
    have e2 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (span K S))
    rw [LinearMap.range_domRestrict, e1, finrank_span_eq_card hli] at e2
    have e3 : finrank K (LinearMap.ker (π.domRestrict (span K S))) ≤ 1 := by
      rw [← finrank_map_subtype_eq]
      refine le_trans (finrank_mono (t := span K {d}) ?_) ((finrank_span_le_card _).trans (by simp))
      rintro x ⟨y, hy, rfl⟩
      exact (Quotient.mk_eq_zero _).1 hy
    omega
  have hli' : LinearIndependent K fun k : κ => (⟨π' (f (a k)), mem_map_of_mem (hf _)⟩ : W.map π') := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c ?_
    have e : π' (∑ k, c k • f (a k)) = 0 := by
      have := congrArg Subtype.val hc
      simpa using this
    have e' := (Quotient.mk_eq_zero _).2 (hrel κ Finset.univ a c ((Quotient.mk_eq_zero _).1 e))
    have e'' : π (∑ k, c k • (a k : V)) = 0 := e'
    simpa using e''
  have h2 := hli'.fintype_card_le_finrank
  have e2 := LinearMap.finrank_range_add_finrank_ker (π'.domRestrict W)
  rw [LinearMap.range_domRestrict] at e2
  have e3 : 1 ≤ finrank K (LinearMap.ker (π'.domRestrict W)) := by
    rw [← finrank_map_subtype_eq, ← finrank_span_singleton (K := K) hd]
    refine finrank_mono ?_
    rw [span_le, Set.singleton_subset_iff]
    exact ⟨⟨d', hdW⟩, (Quotient.mk_eq_zero _).2 (mem_span_singleton_self _), rfl⟩
  omega

end AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities
