import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.ArcExistence

theorem down_of_conductor {U B : Type} [CommRing U] [CommRing B] (s : U →+* B) (C : Ideal U) [hC : C.IsPrime]
    (hk : RingHom.ker s ≤ C) (g₀ : U) (hg : g₀ ∉ C) (cond : ∀ r : B, ∃ a : U, s g₀ * r = s a)
    (Q : Ideal B) [hQ : Q.IsPrime] (hCQ : C ≤ Q.comap s) (hgQ : g₀ ∉ Q.comap s) :
    ∃ 𝔯 : Ideal B, 𝔯.IsPrime ∧ 𝔯.comap s = C ∧ 𝔯 ≤ Q := by
  have same {x y : U} (e : s x = s y) (hy : y ∈ C) : x ∈ C := by
    have : x - y ∈ C := hk (by rw [RingHom.mem_ker, map_sub, e, sub_self])
    simpa using C.add_mem this hy
  let 𝔯 : Ideal B :=
    { carrier := {r | ∃ c ∈ C, s g₀ * r = s c}
      add_mem' := by
        rintro r₁ r₂ ⟨c₁, h₁, e₁⟩ ⟨c₂, h₂, e₂⟩
        exact ⟨c₁ + c₂, C.add_mem h₁ h₂, by rw [mul_add, e₁, e₂, map_add]⟩
      zero_mem' := ⟨0, C.zero_mem, by simp⟩
      smul_mem' := by
        rintro x r ⟨c, hc, e⟩
        obtain ⟨d, hd⟩ := cond x
        obtain ⟨f, hf⟩ := cond (x * r)
        refine ⟨f, ?_, by simpa [smul_eq_mul] using hf⟩
        have e' : s (g₀ * f) = s (d * c) := by
          rw [map_mul, map_mul, ← hf, ← hd, ← e]; ring
        exact (hC.mem_or_mem (same e' (C.mul_mem_left d hc))).resolve_left hg }
  have mem (r : B) : r ∈ 𝔯 ↔ ∃ c ∈ C, s g₀ * r = s c := Iff.rfl
  have comap : 𝔯.comap s = C := by
    ext x
    rw [Ideal.mem_comap, mem]
    constructor
    · rintro ⟨c, hc, e⟩
      have e' : s (g₀ * x) = s c := by rw [map_mul, e]
      exact (hC.mem_or_mem (same e' hc)).resolve_left hg
    · intro hx
      exact ⟨g₀ * x, C.mul_mem_left g₀ hx, by rw [map_mul]⟩
  refine ⟨𝔯, ⟨?_, ?_⟩, comap, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem]
    rintro ⟨c, hc, e⟩
    exact hg (same (by rw [e.symm, mul_one]) hc)
  · intro r₁ r₂ h
    obtain ⟨c, hc, e⟩ := (mem _).1 h
    obtain ⟨a₁, e₁⟩ := cond r₁
    obtain ⟨a₂, e₂⟩ := cond r₂
    have e' : s (g₀ * c) = s (a₁ * a₂) := by
      rw [map_mul, map_mul, ← e, ← e₁, ← e₂]; ring
    rcases hC.mem_or_mem (same e'.symm (C.mul_mem_left g₀ hc)) with h₁ | h₂
    · exact Or.inl ⟨a₁, h₁, e₁⟩
    · exact Or.inr ⟨a₂, h₂, e₂⟩
  · rintro r ⟨c, hc, e⟩
    have h1 : s g₀ * r ∈ Q := e ▸ hCQ hc
    exact (hQ.mem_or_mem h1).resolve_left hgQ

theorem exists_conductor {U B : Type} [CommRing U] [CommRing B] (s : U →+* B) (fin : s.Finite) (C : Ideal U) [hC : C.IsPrime]
    (den : ∀ β : B, ∃ a : U, ∃ b ∉ C, s b * β = s a) : ∃ g₀ ∉ C, ∀ r : B, ∃ a : U, s g₀ * r = s a := by
  classical
  let _ := s.toAlgebra
  obtain ⟨T, hT⟩ := (fin : Module.Finite U B).fg_top
  choose a b hb e using den
  refine ⟨∏ t ∈ T, b t, fun m => ?_, fun r => ?_⟩
  · obtain ⟨t, -, ht⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hC)).1 m
    exact hb t ht
  · have hr : r ∈ Submodule.span U (T : Set B) := hT ▸ Submodule.mem_top
    induction hr using Submodule.span_induction with
    | mem x hx =>
      refine ⟨(∏ t ∈ T.erase x, b t) * a x, ?_⟩
      rw [← Finset.mul_prod_erase T b hx, map_mul, map_mul, ← e]; ring
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [mul_add, hu, hv, map_add]⟩
    | smul c x _ hx =>
      obtain ⟨u, hu⟩ := hx
      refine ⟨c * u, ?_⟩
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, ← hu]; ring

end ArtinAllFieldsProofs.ArcExistence
