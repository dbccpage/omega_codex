import Mathlib
section

open Polynomial
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {a : ℕ}

theorem esymm_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Multiset R) (j : ℕ) :
    (s.map f).esymm j = f (s.esymm j) := by
  simp [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum,
    map_multiset_prod, Function.comp_def]

theorem esymm_big {R : Type} [CommRing R] (s : Multiset R) {j : ℕ} (h : s.card < j) : s.esymm j = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem multiset_eq_of_esymm_eq {R : Type} [CommRing R] [IsDomain R] (s s' : Multiset R) (hc : s.card = s'.card)
    (h : ∀ j, s.esymm j = s'.esymm j) : s = s' := by
  have e : (s.map fun t => X - C t).prod = (s'.map fun t => X - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hc]
    simp only [h]
  rw [← Polynomial.roots_multiset_prod_X_sub_C s, e, Polynomial.roots_multiset_prod_X_sub_C]

theorem eig_mod_prime (t : Fin a → B) (β : Multiset k) (hβ : β.card = a)
    (hE : ∀ j ≤ a, IsNilpotent (((Finset.univ.val.map t).esymm j) - algebraMap k B (β.esymm j)))
    (p : Ideal B) [hp : p.IsPrime] :
    ∃ l : Fin a → k, Finset.univ.val.map l = β ∧ ∀ i, t i - algebraMap k B (l i) ∈ p := by
  let q := Ideal.Quotient.mk p
  let f : k →+* B ⧸ p := q.comp (algebraMap k B)
  have hf : Function.Injective f := f.injective
  have e : (Finset.univ.val.map fun i => q (t i)) = β.map f := by
    refine multiset_eq_of_esymm_eq _ _ (by simp [hβ]) fun j => ?_
    rw [esymm_map' f]
    have : (Finset.univ.val.map fun i => q (t i)) = (Finset.univ.val.map t).map q := by
      rw [Multiset.map_map]; rfl
    rw [this, esymm_map' q]
    by_cases hj : j ≤ a
    · have := (hE j hj).map q
      rw [map_sub] at this
      exact sub_eq_zero.1 (IsNilpotent.eq_zero this)
    · push Not at hj
      rw [esymm_big _ (by simpa using hj), esymm_big _ (by simpa [hβ] using hj), map_zero, map_zero]
  have mem : ∀ i, ∃ l : k, f l = q (t i) := fun i => by
    have : q (t i) ∈ β.map f := by rw [← e]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    obtain ⟨l, -, hl⟩ := Multiset.mem_map.1 this
    exact ⟨l, hl⟩
  choose l hl using mem
  refine ⟨l, Multiset.map_injective hf ?_, fun i => ?_⟩
  · rw [Multiset.map_map, ← e]; exact Multiset.map_congr rfl fun i _ => hl i
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    change q (t i) - f (l i) = 0
    rw [hl, sub_self]
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open Polynomial
open scoped Classical
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {a : ℕ}

def ElementarySymmetricCombination (t : Fin a → B) (c : ℕ → k) (x : k) (n : ℕ) (L : Finset (Fin a)) : B :=
  ∑ j ∈ Finset.range (n + 1), algebraMap k B (c j) * (L.val.map t).esymm j - algebraMap k B x

section
variable (t : Fin a → B) (β : Multiset k) (hβ : β.card = a)
  (hE : ∀ j ≤ a, IsNilpotent (((Finset.univ.val.map t).esymm j) - algebraMap k B (β.esymm j)))
  (α : k) (n : ℕ) (hα : β.count α = n) (c : ℕ → k) (x : k)
  (hx : x = ∑ j ∈ Finset.range (n + 1), c j * (Multiset.replicate n α).esymm j)
  (hsep : ∀ γ ≤ β, γ.card = n → ∑ j ∈ Finset.range (n + 1), c j * γ.esymm j = x →
    γ = Multiset.replicate n α)
include hβ hE hα hx hsep

theorem key_prime (p : Ideal B) [p.IsPrime] : ∃ l : Fin a → k,
    (Finset.univ.filter fun i => l i = α).card = n ∧ (∀ i, t i - algebraMap k B (l i) ∈ p) ∧
    ∀ L : Finset (Fin a), L.card = n → (ElementarySymmetricCombination t c x n L ∈ p ↔ ∀ i ∈ L, l i = α) := by
  obtain ⟨l, hl, hlp⟩ := eig_mod_prime t β hβ hE p
  let q := Ideal.Quotient.mk p
  let f : k →+* B ⧸ p := q.comp (algebraMap k B)
  have hqf : ∀ i, q (t i) = f (l i) := fun i => by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (hlp i)
    rw [map_sub] at this; exact sub_eq_zero.1 this
  have hV : ∀ L : Finset (Fin a), q (ElementarySymmetricCombination t c x n L) =
      f (∑ j ∈ Finset.range (n + 1), c j * (L.val.map l).esymm j - x) := fun L => by
    simp only [ElementarySymmetricCombination, map_sub, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← esymm_map', ← esymm_map', Multiset.map_map, Multiset.map_map]
    exact congrArg (fun s => Multiset.esymm s j) (Multiset.map_congr rfl fun i _ => hqf i)
  refine ⟨l, ?_, hlp, fun L hL => ?_⟩
  · have := Multiset.count_map (f := l) (b := α) (s := Finset.univ.val)
    rw [hl, hα] at this
    rw [this, ← Finset.filter_val, Finset.card_val]
    congr 1; ext i; simp [eq_comm]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, hV, map_eq_zero_iff f f.injective, sub_eq_zero]
    constructor
    · intro h i hi
      have le : L.val.map l ≤ β := hl ▸ Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ L))
      have := hsep _ le (by simp [hL]) h
      exact Multiset.eq_of_mem_replicate (this ▸ Multiset.mem_map_of_mem l hi)
    · intro h
      have : L.val.map l = Multiset.replicate n α := by
        rw [Multiset.eq_replicate]; exact ⟨by simp [hL], fun b hb => by
          obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hb; exact h i hi⟩
      rw [this, hx]

theorem A1 (L : Finset (Fin a)) (hL : L.card = n) (i : Fin a) (hi : i ∈ L) :
    t i - algebraMap k B α ∈ (Ideal.span {ElementarySymmetricCombination t c x n L}).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hle, hp⟩
  obtain ⟨l, -, hlp, hV⟩ := key_prime t β hβ hE α n hα c x hx hsep p
  have := (hV L hL).1 (hle (Ideal.mem_span_singleton_self _)) i hi
  simpa [this] using hlp i

theorem A2 (L L' : Finset (Fin a)) (hL : L.card = n) (hL' : L'.card = n) (ne : L ≠ L') :
    IsCoprime (ElementarySymmetricCombination t c x n L) (ElementarySymmetricCombination t c x n L') := by
  have : (1 : B) ∈ Ideal.span {ElementarySymmetricCombination t c x n L, ElementarySymmetricCombination t c x n L'} := by
    by_contra h1
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 h1)
    obtain ⟨l, hc, -, hV⟩ := key_prime t β hβ hE α n hα c x hx hsep m
    have h1 := (hV L hL).1 (hle (Ideal.subset_span (by simp)))
    have h2 := (hV L' hL').1 (hle (Ideal.subset_span (by simp)))
    have sub : L ∪ L' ⊆ Finset.univ.filter fun i => l i = α := fun i hi => by
      rcases Finset.mem_union.1 hi with hi | hi
      · simp [h1 i hi]
      · simp [h2 i hi]
    have c1 := Finset.card_le_card sub
    rw [hc] at c1
    have e1 : L = L ∪ L' := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [hL]; exact c1)
    have e2 : L' = L ∪ L' := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [hL']; exact c1)
    exact ne (e1.trans e2.symm)
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 this
  exact ⟨u, v, e⟩

theorem A3 : IsNilpotent (∏ L ∈ Finset.univ.powersetCard n, ElementarySymmetricCombination t c x n L) := by
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  rintro p hp
  haveI : Ideal.IsPrime p := hp
  obtain ⟨l, hc, -, hV⟩ := key_prime t β hβ hE α n hα c x hx hsep p
  set L0 := Finset.univ.filter fun i => l i = α
  have hmem : L0 ∈ Finset.univ.powersetCard n := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hc⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  exact Ideal.mul_mem_right _ _ ((hV L0 hc).2 fun i hi => (Finset.mem_filter.1 hi).2)
end
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open Filter
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {k B N : Type} [Field k] [CommRing B] [Algebra k B] [AddCommGroup N] [Module k N]
  [FiniteDimensional k N] (ι : B →ₐ[k] Module.End k N)

theorem eventually_fitting_isCompl (f : Module.End k N) : ∀ᶠ D in atTop, IsCompl (LinearMap.ker (f ^ D)) (LinearMap.range (f ^ D)) :=
  f.eventually_isCompl_ker_pow_range_pow

theorem M2 {b v : B} (h : b ∈ (Ideal.span {v}).radical) :
    ∀ᶠ D in atTop, ∀ y, (ι v ^ D) y = 0 → (ι b ^ D) y = 0 := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hr
  filter_upwards [eventually_ge_atTop (Module.finrank k N)] with D hD y hy
  have h1 : (ι b ^ (r * D)) y = 0 := by
    rw [← map_pow, pow_mul, ← hu, mul_pow, map_mul, map_pow, map_pow, Module.End.mul_apply, hy,
      map_zero]
  have h2 : y ∈ LinearMap.ker (ι b ^ (D + r * D)) := by
    rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply, h1, map_zero]
  rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (by omega),
    ← Module.End.ker_pow_eq_ker_pow_finrank_of_le hD] at h2
  exact h2

omit [FiniteDimensional k N] in
theorem M3 {v w : B} (h : IsCoprime v w) (D : ℕ) (y : N) (hy : (ι w ^ D) y = 0) :
    y ∈ LinearMap.range (ι v ^ D) := by
  obtain ⟨u, u', e⟩ := h.pow (m := D) (n := D)
  have : y = (ι v ^ D) (ι u y) := by
    have h3 := congrArg (fun f => (ι f) y) e
    simp only [map_add, map_mul, map_one, map_pow, LinearMap.add_apply, Module.End.mul_apply, hy,
      map_zero, add_zero, Module.End.one_apply] at h3
    conv_lhs => rw [← h3]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_pow, ← map_mul, ← map_mul, mul_comm]
  exact ⟨_, this.symm⟩

omit [FiniteDimensional k N] in
theorem M4 {ι' : Type} (Ls : Finset ι') (V : ι' → B) (hP : IsNilpotent (∏ L ∈ Ls, V L)) (D : ℕ) (hD : 1 ≤ D)
    (T : ι' → Module.End k N) (hT : ∀ L, T L = ι (V L))
    (hfit' : ∀ L ∈ Ls, IsCompl (LinearMap.ker (T L ^ D)) (LinearMap.range (T L ^ D)))
    (m : N) (hm' : ∀ L ∈ Ls, m ∈ LinearMap.range (T L ^ D)) : m = 0 := by
  have hfit : ∀ L ∈ Ls, IsCompl (LinearMap.ker (ι (V L) ^ D)) (LinearMap.range (ι (V L) ^ D)) :=
    fun L hL => hT L ▸ hfit' L hL
  have hm : ∀ L ∈ Ls, m ∈ LinearMap.range (ι (V L) ^ D) := fun L hL => hT L ▸ hm' L hL
  let W : Set N := {m | ∀ L ∈ Ls, m ∈ LinearMap.range (ι (V L) ^ D)}
  let Good : B → Prop := fun b => (∀ m ∈ W, ι b m ∈ W) ∧ ∀ m ∈ W, ι b m = 0 → m = 0
  have gmul : ∀ b b', Good b → Good b' → Good (b * b') := fun b b' hb hb' =>
    ⟨fun m hm => by rw [map_mul, Module.End.mul_apply]; exact hb.1 _ (hb'.1 m hm),
     fun m hm e => by
      rw [map_mul, Module.End.mul_apply] at e
      exact hb'.2 m hm (hb.2 _ (hb'.1 m hm) e)⟩
  have gone : Good 1 := ⟨fun m hm => by simpa using hm, fun m _ e => by simpa using e⟩
  have gV : ∀ L ∈ Ls, Good (V L) := fun L hL => by
    refine ⟨fun m hm L' hL' => ?_, fun m hm e => ?_⟩
    · obtain ⟨z, rfl⟩ := hm L' hL'
      refine ⟨ι (V L) z, ?_⟩
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_pow, ← map_mul, ← map_mul, mul_comm]
    · have hk : m ∈ LinearMap.ker (ι (V L) ^ D) := by
        rw [LinearMap.mem_ker, show D = (D - 1) + 1 by omega, pow_succ, Module.End.mul_apply, e,
          map_zero]
      exact Submodule.disjoint_def.1 (hfit L hL).disjoint m hk (hm L hL)
  have gP : Good (∏ L ∈ Ls, V L) := Finset.prod_induction _ Good gmul gone gV
  have gpow : ∀ r : ℕ, Good ((∏ L ∈ Ls, V L) ^ r) := by
    intro r
    induction r with
    | zero => simpa using gone
    | succ r ih => rw [pow_succ]; exact gmul _ _ ih gP
  obtain ⟨r, hr⟩ := hP
  exact (gpow r).2 m hm (by rw [hr, map_zero]; rfl)
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
