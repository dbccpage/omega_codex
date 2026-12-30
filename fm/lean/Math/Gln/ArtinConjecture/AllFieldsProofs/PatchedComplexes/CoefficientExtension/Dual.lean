import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.DetectingPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassCombinationCoefficients
open ArtinSoluble ArtinSoluble.CA Function Topology

variable {p : ℕ} [Fact p.Prime] {A R Ω T : Type} [CommRing R] [Field Ω] [Algebra Ω R] (L : R ≃ₗ[Ω] (Fin 2 → Ω))

structure IsDual : Prop where
  one : L 1 = ![1, 0]
  sq : L.symm ![0, 1] * L.symm ![0, 1] = 0

variable {L}

theorem IsDual.split (h : IsDual L) (r : R) : r = algebraMap Ω R (L r 0) + L r 1 • L.symm ![0, 1] := by
  apply L.injective
  rw [map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, h.one, L.apply_symm_apply]
  ext i; fin_cases i <;> simp

theorem IsDual.coord (h : IsDual L) (a b : Ω) : L (algebraMap Ω R a + b • L.symm ![0, 1]) = ![a, b] := by
  rw [map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, h.one, L.apply_symm_apply]
  ext i; fin_cases i <;> simp

theorem IsDual.mul (h : IsDual L) (r s : R) : L (r * s) = ![L r 0 * L s 0, L r 0 * L s 1 + L r 1 * L s 0] := by
  rw [← h.coord]
  congr 1
  conv_lhs => rw [h.split r, h.split s]
  simp only [Algebra.smul_def, map_mul, map_add]
  linear_combination (algebraMap Ω R (L r 1) * algebraMap Ω R (L s 1)) * h.sq

theorem IsDual.mul_zero' (h : IsDual L) (r s : R) : L (r * s) 0 = L r 0 * L s 0 := by simp [h.mul]
theorem IsDual.mul_one' (h : IsDual L) (r s : R) : L (r * s) 1 = L r 0 * L s 1 + L r 1 * L s 0 := by simp [h.mul]

theorem IsDual.scalar (h : IsDual L) (a : Ω) (r : R) : L (algebraMap Ω R a * r) = a • L r := by rw [← Algebra.smul_def, map_smul]

theorem IsDual.pow_p (h : IsDual L) [CharP R p] (r : R) : r ^ p = algebraMap Ω R (L r 0 ^ p) := by
  conv_lhs => rw [h.split r]
  have hp : L.symm ![0, 1] ^ p = 0 := pow_eq_zero_of_le (Fact.out : p.Prime).two_le (by rw [pow_two, h.sq])
  rw [add_pow_char, smul_pow, hp, smul_zero, add_zero, map_pow]

theorem isCont_coord [TopologicalSpace T] [CommRing A] [Algebra A R] [Algebra A Ω] (h : IsDual L)
    (h0 : ∀ a, L (algebraMap A R a) 0 = algebraMap A Ω a) (h1 : ∀ a, ∃ a', L (algebraMap A R a) 1 = algebraMap A Ω a')
    {f : T → R} (hf : IsCont A f) (i : Fin 2) : IsCont A fun t => L (f t) i := by
  obtain ⟨N, fg, m, c⟩ := hf
  obtain ⟨s, hs⟩ := fg
  let M : Submodule A Ω := Submodule.span A ((fun q : R × Fin 2 => L q.1 q.2) '' ((s : Set R) ×ˢ Set.univ))
  have e0 (a : A) (r : R) : L (a • r) 0 = a • L r 0 := by rw [Algebra.smul_def, h.mul_zero', h0, Algebra.smul_def]
  have e1 (a : A) (r : R) : ∃ a' : A, L (a • r) 1 = a • L r 1 + a' • L r 0 := by
    obtain ⟨a', e⟩ := h1 a
    exact ⟨a', by rw [Algebra.smul_def, h.mul_one', h0, e, Algebra.smul_def, Algebra.smul_def]⟩
  have base (r : R) (hr : r ∈ N) : L r 0 ∈ M ∧ L r 1 ∈ M := by
    rw [← hs] at hr
    refine Submodule.span_induction (p := fun r _ => L r 0 ∈ M ∧ L r 1 ∈ M) ?_ (by simp) ?_ ?_ hr
    · exact fun r hr => ⟨Submodule.subset_span ⟨(r, 0), ⟨hr, trivial⟩, rfl⟩, Submodule.subset_span ⟨(r, 1), ⟨hr, trivial⟩, rfl⟩⟩
    · exact fun x y _ _ hx hy => ⟨by simpa using M.add_mem hx.1 hy.1, by simpa using M.add_mem hx.2 hy.2⟩
    · intro a x _ hx
      obtain ⟨a', e⟩ := e1 a x
      exact ⟨e0 a x ▸ M.smul_mem a hx.1, e ▸ M.add_mem (M.smul_mem a hx.2) (M.smul_mem a' hx.1)⟩
  have main (n : ℕ) : ∀ r ∈ Ring.jacobson A ^ n • N, L r 0 ∈ Ring.jacobson A ^ n • M ∧ L r 1 ∈ Ring.jacobson A ^ (n - 1) • M := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      intro r hr
      rw [pow_succ', Submodule.mul_smul] at hr
      refine Submodule.smul_induction_on hr (fun a ha x hx => ?_) fun x y hx hy =>
        ⟨by simpa using add_mem hx.1 hy.1, by simpa using add_mem hx.2 hy.2⟩
      obtain ⟨u, v⟩ := ih x hx
      obtain ⟨a', e⟩ := e1 a x
      refine ⟨?_, ?_⟩
      · rw [e0, pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul ha u
      · rw [e, Nat.add_sub_cancel]
        refine add_mem ?_ (Submodule.smul_mem _ a' u)
        cases n with
        | zero => simpa using M.smul_mem a (by simpa using v)
        | succ n => rw [pow_succ', Submodule.mul_smul]; exact Submodule.smul_mem_smul ha v
  refine ⟨M, Submodule.fg_span ((s.finite_toSet.prod Set.finite_univ).image _), fun t => ?_, fun n t => ?_⟩
  · fin_cases i
    exacts [(base _ (m t)).1, (base _ (m t)).2]
  · filter_upwards [c (n + 1) t] with t' a
    obtain ⟨u, v⟩ := main _ _ a
    rw [map_sub] at u v
    fin_cases i
    · exact Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ) u
    · simpa using v

end ArtinAllFieldsProofs.ClassCombinationCoefficients
