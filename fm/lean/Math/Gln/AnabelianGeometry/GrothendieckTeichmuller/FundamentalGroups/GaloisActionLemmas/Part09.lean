import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

namespace EquivariantTuples

theorem exists_finite_col_of_splits {K : Type} [Field K] (L : Set K[X]) (hL : L.Finite)
    (hs : ∀ f ∈ L, ∀ g ∈ L, (f - g).Splits) :
    ∃ (I : Type) (_ : Finite I) (_ : Nontrivial I) (S : I ↪ K),
      ∀ (J : Type) (g : J → K[X]), Function.Injective g → (∀ j, g j ∈ L) → Col S g := by
  classical
  let R : Set K := insert 0 (insert 1 (⋃ f ∈ L, ⋃ g ∈ L, ((f - g).roots.toFinset : Set K)))
  have hR : R.Finite :=
    ((hL.biUnion fun f _ => hL.biUnion fun g _ => Finset.finite_toSet _).insert 1).insert 0
  refine ⟨R, hR.to_subtype, ⟨⟨0, by simp [R]⟩, ⟨1, by simp [R]⟩, by simp⟩,
    Function.Embedding.subtype _, ?_⟩
  intro J g hg hgL j k hjk
  have hne : g j ≠ g k := fun e => hjk (hg e)
  refine ⟨hne, hs _ (hgL j) _ (hgL k), fun r hr => ⟨⟨r, ?_⟩, rfl⟩⟩
  refine Or.inr (Or.inr ?_)
  simp only [Set.mem_iUnion]
  refine ⟨g j, hgL j, g k, hgL k, ?_⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (sub_ne_zero.2 hne)]
  exact hr

theorem eval_sub_ne_zero_of_col {K I J : Type} [Field K] (ρ : K →+* ℂ) (S : I ↪ K) (h : J → K[X]) (hc : Col S h)
    (z : ℂ) (hz : z ∉ Set.range (ρ ∘ S)) (j k : J) (hjk : j ≠ k) :
    (h j - h k).eval₂ ρ z ≠ 0 := by
  obtain ⟨hne, hs, hr⟩ := hc j k hjk
  intro h0
  have h1 : (h j - h k) ≠ 0 := sub_ne_zero.2 hne
  have h2 : z ∈ ((h j - h k).map ρ).roots := by
    rw [mem_roots (Polynomial.map_ne_zero h1), IsRoot.def, eval_map]
    exact h0
  rw [hs.roots_map_of_ne_zero (Polynomial.map_ne_zero h1), Multiset.mem_map] at h2
  obtain ⟨r, hr1, rfl⟩ := h2
  obtain ⟨i, rfl⟩ := hr r ((mem_roots h1).1 hr1)
  exact hz ⟨i, rfl⟩

theorem exists_sub_C_mul_X_pow_eq_X_sub_C_mul {K : Type} [Field K] (n : ℕ)
    (hs : ∀ p : K[X], p.natDegree ≤ n + 1 → p.Splits) (e : K[X]) (he : e.natDegree ≤ n) :
    ∃ (a : K) (q : K[X]), q.natDegree ≤ n ∧ e - C a * X ^ n = (X - C a) * q := by
  have hd : (X ^ (n + 1) - e : K[X]).natDegree = n + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    omega
  have h0 : (X ^ (n + 1) - e : K[X]) ≠ 0 := by
    intro h; rw [h] at hd; simp at hd
  obtain ⟨a, ha⟩ := (hs _ hd.le).exists_eval_eq_zero (by
    rw [degree_eq_natDegree h0, hd]; exact_mod_cast Nat.succ_ne_zero n)
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 ha
  have hg0 : g ≠ 0 := by
    rintro rfl; exact h0 (by simpa using hg)
  have hgd : g.natDegree = n := by
    rw [hg, natDegree_mul (X_sub_C_ne_zero a) hg0, natDegree_X_sub_C] at hd
    omega
  refine ⟨a, X ^ n - g, ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans (by simp [hgd])
  · linear_combination -hg

theorem exists_sub_eq_mul_X_pow_sub {K J : Type} [Field K] (n : ℕ) (hn : 0 < n)
    (hs : ∀ p : K[X], p.natDegree ≤ n + 1 → p.Splits) (h : J → K[X])
    (hh : ∀ j, h j = X ^ (n + 1) ∨ (h j).natDegree ≤ n) (hi : Function.Injective h) :
    ∃ (A : J → K[X]) (t : J → J → K[X]), (∀ j, (A j).natDegree ≤ 1) ∧
      (∀ j, (h j - A j * X ^ n).natDegree ≤ n) ∧ (∀ j k, (t j k).natDegree ≤ n ∧ t j k ≠ X ^ n) ∧
      ∀ j k, A j = A k ∨ h j - h k = (A j - A k) * (X ^ n - t j k) := by
  have h1 : ∀ j, ∃ A : K[X], (h j - A * X ^ n).natDegree ≤ n ∧ ((h j = X ^ (n + 1) ∧ A = X) ∨
      ∃ (a : K) (q : K[X]), A = C a ∧ q.natDegree ≤ n ∧ h j - C a * X ^ n = (X - C a) * q) := by
    intro j
    rcases hh j with e | e
    · refine ⟨X, ?_, Or.inl ⟨e, rfl⟩⟩
      rw [e, pow_succ']; simp
    · obtain ⟨a, q, hq, hf⟩ := exists_sub_C_mul_X_pow_eq_X_sub_C_mul n hs _ e
      refine ⟨C a, ?_, Or.inr ⟨a, q, rfl, hq, hf⟩⟩
      exact (natDegree_sub_le _ _).trans (max_le e (natDegree_C_mul_X_pow_le a n))
  choose A hB hA using h1
  have h2 : ∀ j k, ∃ t : K[X], (t.natDegree ≤ n ∧ t ≠ X ^ n) ∧
      (A j = A k ∨ h j - h k = (A j - A k) * (X ^ n - t)) := by
    intro j k
    by_cases hjk : A j = A k
    · exact ⟨0, ⟨by simp, (pow_ne_zero n X_ne_zero).symm⟩, Or.inl hjk⟩
    suffices H : ∃ t : K[X], t.natDegree ≤ n ∧ h j - h k = (A j - A k) * (X ^ n - t) by
      obtain ⟨t, ht, he⟩ := H
      refine ⟨t, ⟨ht, ?_⟩, Or.inr he⟩
      rintro rfl
      rw [sub_self, mul_zero, sub_eq_zero] at he
      exact hjk (by rw [hi he])
    rcases hA j with ⟨e, f⟩ | ⟨a, q, f, hq, e⟩ <;> rcases hA k with ⟨e', f'⟩ | ⟨a', q', f', hq', e'⟩
    · exact absurd (f.trans f'.symm) hjk
    · exact ⟨q', hq', by rw [f, f']; linear_combination e - e'⟩
    · exact ⟨q, hq, by rw [f, f']; linear_combination e - e'⟩
    · have hne : a - a' ≠ 0 := by
        intro h0; exact hjk (by rw [f, f', sub_eq_zero.1 h0])
      have hu : (C a - C a') * C (a - a')⁻¹ = (1 : K[X]) := by
        rw [← C_sub, ← C_mul, mul_inv_cancel₀ hne, C_1]
      refine ⟨C (a - a')⁻¹ * ((h k - A k * X ^ n) - (h j - A j * X ^ n)), ?_, ?_⟩
      · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (hB k) (hB j)))
      · rw [f, f']
        linear_combination ((h k - C a' * X ^ n) - (h j - C a * X ^ n)) * hu
  choose t ht he using h2
  refine ⟨A, t, fun j => ?_, hB, ht, he⟩
  rcases hA j with ⟨_, f⟩ | ⟨a, _, f, _⟩ <;> rw [f] <;> simp

theorem injective_option_elim_of_ne {K T : Type} [Field K] (τ : T → K[X]) (hτ : Function.Injective τ) (w : K[X])
    (hw : ∀ t, τ t ≠ w) : Function.Injective (fun o : Option T => o.elim w τ) := by
  rintro (_ | a) (_ | b) e
  · rfl
  · exact absurd e.symm (hw b)
  · exact absurd e (hw a)
  · exact congrArg some (hτ e)

theorem fundamentalGroupAction_seventh_holds : Q1 := by
  intro hb kit B K _ ι σ E hP n hn hs hQ J _ h hh hi
  obtain ⟨A, t, hA, hB, ht, he⟩ := exists_sub_eq_mul_X_pow_sub n hn hs h hh hi
  let T : Set K[X] := insert 0 (insert 1 (Set.range fun x : J × J => t x.1 x.2))
  have hT : T.Finite := ((Set.finite_range _).insert 1).insert 0
  have hTd : ∀ f ∈ T, f.natDegree ≤ n ∧ f ≠ X ^ n := by
    rintro f (rfl | rfl | ⟨x, rfl⟩)
    · exact ⟨by simp, (pow_ne_zero n X_ne_zero).symm⟩
    · refine ⟨by simp, fun e => ?_⟩
      have := congrArg natDegree e
      simp at this
      omega
    · exact ht _ _
  haveI : CharZero K := ι.charZero
  obtain ⟨c, hc⟩ := (hT.preimage (f := fun c : K => (C c : K[X])) C_injective.injOn).exists_notMem
  haveI : Finite T := hT.to_subtype
  haveI : Nontrivial T := ⟨⟨0, by simp [T]⟩, ⟨1, by simp [T]⟩, by simp⟩
  let L : Set K[X] := insert (X ^ n) (insert (C c) (T ∪ Set.range h))
  have hL : L.Finite := ((hT.union (Set.finite_range h)).insert _).insert _
  have hLd : ∀ f ∈ L, f.natDegree ≤ n + 1 := by
    rintro f (rfl | rfl | hf | ⟨j, rfl⟩)
    · simp
    · simp
    · exact (hTd f hf).1.trans n.le_succ
    · rcases hh j with e | e
      · rw [e]; simp
      · exact e.trans n.le_succ
  obtain ⟨I, _, _, S, hS⟩ := exists_finite_col_of_splits L hL fun f hf g hg =>
    hs _ ((natDegree_sub_le _ _).trans (max_le (hLd f hf) (hLd g hg)))
  have hC : Col S h := hS J h hi fun j => Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))
  refine ⟨I, inferInstance, inferInstance, S, hC, ?_⟩
  let φ : J → K[X][X] := fun j => C (A j) * X + C (h j - A j * X ^ n)
  have hφ : (fun j => (φ j).eval (X ^ n)) = h := by
    funext j
    simp only [φ, eval_add, eval_mul, eval_C, eval_X]
    ring
  rw [← hφ]
  refine kit.gp hb kit.rp kit.pa kit.sq B K ι σ E hP I T J S Subtype.val (X ^ n) (C c) φ
    (hS _ _ (injective_option_elim_of_ne _ Subtype.val_injective _ fun x => (hTd _ x.2).2) ?_)
    (hS _ _ (injective_option_elim_of_ne _ Subtype.val_injective _ fun x e => hc ?_) ?_) ?_
    (hQ I _ S _ ?_) (hQ I _ S _ ?_) (hQ I _ S _ ?_) (fun u F _ _ => hQ T _ F _ ?_)
  · rintro (_ | x)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl x.2))
  · show C c ∈ T
    rw [← e]; exact x.2
  · rintro (_ | x)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl x.2))
  · intro ρ _ z p hz hp j k e
    by_contra hjk
    have h0 := eval_sub_ne_zero_of_col ρ S h hC z hz j k hjk
    have hev : ∀ j, ((φ j).map (mapRingHom ρ)).evalEval z p = (A j).eval₂ ρ z * p +
        ((h j).eval₂ ρ z - (A j).eval₂ ρ z * z ^ n) := by
      intro j
      simp only [φ, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, evalEval_add, evalEval_mul,
        evalEval_C, evalEval_X, coe_mapRingHom, eval_map, eval₂_sub, eval₂_mul, eval₂_X_pow]
    simp only [hev] at e
    rcases he j k with f | f
    · apply h0
      rw [f] at e
      rw [eval₂_sub]
      linear_combination e
    · have hp' : p ≠ (t j k).eval₂ ρ z := hp ⟨t j k, Or.inr (Or.inr ⟨(j, k), rfl⟩)⟩
      have f' := congrArg (eval₂ ρ z) f
      rw [f, eval₂_mul] at h0
      have h1 := left_ne_zero_of_mul h0
      simp only [eval₂_sub, eval₂_mul, eval₂_X_pow] at f' h1
      apply mul_ne_zero h1 (sub_ne_zero.2 hp')
      linear_combination e - f'
  · rintro (_ | x)
    · simp
    · exact (hTd _ x.2).1
  · rintro (_ | x)
    · simp
    · exact (hTd _ x.2).1
  · intro j
    simp only [φ, eval_add, eval_mul, eval_C, eval_X]
    exact (natDegree_add_le _ _).trans
      (max_le ((natDegree_mul_C_le _ _).trans ((hA j).trans hn)) (hB j))
  · intro j
    exact natDegree_map_le.trans (natDegree_linear_le.trans hn)

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
