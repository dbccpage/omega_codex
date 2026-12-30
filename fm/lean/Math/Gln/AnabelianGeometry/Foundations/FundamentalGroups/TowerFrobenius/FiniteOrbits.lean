import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem ptDeepOrb_pow {T : Type} [Field T] (ph : T ≃+* T) (n : ℕ) (x : T) :
    (ph ^ n) x = (⇑ph)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl

theorem ptDeepOrb_int {T : Type} [Field T] (ph : T ≃+* T) (c : T)
    (h : {y | ∃ m : ℕ, (⇑ph)^[m] c = y}.Finite) :
    (Set.range fun m : ℤ => (ph ^ m) c).Finite := by
  obtain ⟨i, j, hij, he⟩ := h.exists_lt_map_eq_of_forall_mem
    (t := {y | ∃ m : ℕ, (⇑ph)^[m] c = y}) (f := fun n : ℕ => (⇑ph)^[n] c) (fun n => ⟨n, rfl⟩)
  set p : ℕ := j - i with hp
  have hp0 : 0 < p := by omega
  have hfix : (ph ^ p) c = c := by
    have h1 : (ph ^ i) ((ph ^ p) c) = (ph ^ i) c := by
      rw [show (ph ^ i) ((ph ^ p) c) = (ph ^ i * ph ^ p) c from rfl, ← pow_add,
        show i + p = j by omega, ptDeepOrb_pow, ptDeepOrb_pow]
      exact he.symm
    exact (ph ^ i).injective h1
  have hfixz : ∀ q : ℤ, ((ph ^ p) ^ q) c = c := by
    intro q
    have hs : ph ^ p ∈ MulAction.stabilizer (T ≃+* T) c := hfix
    exact zpow_mem hs q
  refine h.subset ?_
  rintro y ⟨m, rfl⟩
  refine ⟨(m % (p : ℤ)).toNat, ?_⟩
  have hm : m = (m % (p : ℤ)).toNat + (p : ℤ) * (m / (p : ℤ)) := by
    have h0 : 0 ≤ m % (p : ℤ) := Int.emod_nonneg _ (by omega)
    rw [Int.toNat_of_nonneg h0]
    exact (Int.emod_add_mul_ediv m p).symm
  simp only
  rw [← ptDeepOrb_pow]
  have hpm : ph ^ m = ph ^ (m % (p : ℤ)).toNat * (ph ^ p) ^ (m / (p : ℤ)) := by
    rw [← zpow_natCast, ← zpow_natCast ph p, ← zpow_mul, ← zpow_add, ← hm]
  rw [hpm, show (ph ^ (m % (p : ℤ)).toNat * (ph ^ p) ^ (m / (p : ℤ))) c =
    (ph ^ (m % (p : ℤ)).toNat) (((ph ^ p) ^ (m / (p : ℤ))) c) from rfl, hfixz]

theorem ptDeepOrb_alg {L T : Type} [Field L] [Field T] [Algebra L T] (ph : T ≃+* T)
    (hfin : ∀ x : L, {y | ∃ m : ℕ, (⇑ph)^[m] (algebraMap L T x) = y}.Finite)
    (b : T) (hb : IsAlgebraic L b) :
    (Set.range fun m : ℤ => (ph ^ m) b).Finite := by
  obtain ⟨f, hf0, hfb⟩ := hb
  set d := f.natDegree
  let P : ℤ → Polynomial T := fun m => (f.map (algebraMap L T)).map (ph ^ m).toRingHom
  let v : ℤ → (Fin (d + 1) → T) := fun m i => (ph ^ m) (algebraMap L T (f.coeff i))
  let g : (Fin (d + 1) → T) → Polynomial T :=
    fun w => ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (w i)
  have hPg : ∀ m, P m = g (v m) := by
    intro m
    ext n
    simp only [P, g, v, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases hn : n ≤ d
    · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hn⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h; apply hj; ext; exact h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      · intro j _
        rw [if_neg]
        intro h; have := j.2; omega
  have hv : (Set.range v).Finite := by
    have hpi : (Set.pi Set.univ fun i : Fin (d + 1) =>
        Set.range fun m : ℤ => (ph ^ m) (algebraMap L T (f.coeff i))).Finite :=
      Set.Finite.pi (fun i => ptDeepOrb_int ph _ (hfin _))
    refine hpi.subset ?_
    rintro w ⟨m, rfl⟩ i -
    exact ⟨m, rfl⟩
  have hP : (Set.range P).Finite := by
    refine (hv.image g).subset ?_
    rintro Q ⟨m, rfl⟩
    exact ⟨v m, ⟨m, rfl⟩, (hPg m).symm⟩
  have hP0 : ∀ m, P m ≠ 0 := by
    intro m
    simp only [P]
    rw [Ne, Polynomial.map_eq_zero_iff (ph ^ m).injective,
      Polynomial.map_eq_zero_iff (algebraMap L T).injective]
    exact hf0
  have hU : (⋃ Q ∈ Set.range P, {x : T | Q.IsRoot x}).Finite := by
    refine hP.biUnion ?_
    rintro Q ⟨m, rfl⟩
    exact Polynomial.finite_setOfPred_isRoot (hP0 m)
  refine hU.subset ?_
  rintro y ⟨m, rfl⟩
  refine Set.mem_biUnion ⟨m, rfl⟩ ?_
  show (P m).IsRoot ((ph ^ m) b)
  simp only [P, Polynomial.IsRoot, Polynomial.eval_map]
  have key := Polynomial.hom_eval₂ (f.map (algebraMap L T)) (RingHom.id T) (ph ^ m).toRingHom b
  rw [RingHom.comp_id] at key
  rw [show (ph ^ m) b = (ph ^ m).toRingHom b from rfl, ← key]
  show (ph ^ m) (Polynomial.eval b (f.map (algebraMap L T))) = 0
  rw [Polynomial.eval_map, ← Polynomial.aeval_def, hfb, map_zero]

end G
end PadicSections

end
