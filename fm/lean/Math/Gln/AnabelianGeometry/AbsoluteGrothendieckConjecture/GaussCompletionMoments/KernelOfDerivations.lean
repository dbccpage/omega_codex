import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.KernelOneVariable

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

theorem ker_eq_finset (hK : isDiscretelyValuedNorm K) (s : Finset (Fin (d + 1))) :
    {f : GaussCompletion K d | ∀ j ∈ (s : Set (Fin (d + 1))), gaussCompletionPderiv K d j f = 0} =
      omitVarsClosure K d (s : Set (Fin (d + 1))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, omitVarsClosure_empty]
    ext f
    simp
  | insert a s ha ih =>
    ext f
    constructor
    · intro hf
      have hs : f ∈ omitVarsClosure K d (s : Set (Fin (d + 1))) := by
        rw [← ih]
        intro j hj
        exact hf j (by rw [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hj)
      have hdiff : ((insert a s : Finset (Fin (d + 1))) : Set (Fin (d + 1))) \ {a} =
          (s : Set (Fin (d + 1))) := by
        ext l
        simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd h1 h2
          · exact h1
        · intro hl
          exact ⟨Or.inr hl, fun h => ha (h ▸ hl)⟩
      refine mem_omitVarsClosure_of_pderiv_eq_zero hK _ a (by simp) f (by rw [hdiff]; exact hs) (hf a (by simp))
    · intro hf j hj
      exact gaussCompletionPderiv_eq_zero_of_mem_E _ j hj f hf

theorem ker_gaussCompletionPderiv_eq_omitVarsClosure (hK : isDiscretelyValuedNorm K) (J : Set (Fin (d + 1))) :
    {f : GaussCompletion K d | ∀ j ∈ J, gaussCompletionPderiv K d j f = 0} = omitVarsClosure K d J := by
  classical
  have h := ker_eq_finset (K := K) (d := d) hK J.toFinset
  rwa [Set.coe_toFinset] at h

theorem exists_const_of_forall_gaussCompletionPderiv_eq_zero (hK : isDiscretelyValuedNorm K) (f : GaussCompletion K d) (hf : ∀ j, gaussCompletionPderiv K d j f = 0) :
    ∃ c : K, f = gaussCompletionConst K d c := by
  have hE : f ∈ omitVarsClosure K d Set.univ := by
    rw [← ker_gaussCompletionPderiv_eq_omitVarsClosure hK Set.univ]
    intro j _
    exact hf j
  have hsub : (omitVarsSubfield K d Set.univ : Set (MvRationalFunctionField K d)) ⊆
      ((algebraMap K (MvRationalFunctionField K d)).fieldRange : Set (MvRationalFunctionField K d)) := by
    have : omitVarsSubfield K d Set.univ ≤ (algebraMap K (MvRationalFunctionField K d)).fieldRange := by
      unfold omitVarsSubfield
      rw [Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | ⟨l, hl, -⟩)
      · exact RingHom.mem_fieldRange.mpr ⟨c, rfl⟩
      · exact absurd (Set.mem_univ l) hl
    exact this
  have himg : toGaussCompletion K d '' (omitVarsSubfield K d Set.univ : Set (MvRationalFunctionField K d)) ⊆
      Set.range (gaussCompletionConst K d) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.mp (hsub hy)
    exact ⟨c, rfl⟩
  have hcl : omitVarsClosure K d Set.univ ⊆ Set.range (gaussCompletionConst K d) :=
    closure_minimal himg isClosed_range_κ
  obtain ⟨c, hc⟩ := hcl hE
  exact ⟨c, hc.symm⟩

theorem iter_monomial (j : Fin (d + 1)) (a : GaussCompletion K d) (ha : gaussCompletionPderiv K d j a = 0)
    (N : ℕ) : (gaussCompletionPderiv K d j)^[N] (a * gaussCompletionVar K d j ^ N) =
      ((N.factorial : ℕ) : GaussCompletion K d) * a := by
  classical
  have h := iterate_D_eval j (Polynomial.monomial N a) (by
    intro i
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact ha
    · exact gaussCompletionPderiv_zero j) N
  rw [Polynomial.eval_monomial, Polynomial.hasseDeriv_monomial, Nat.sub_self,
    Nat.choose_self, Nat.cast_one, one_mul, Polynomial.eval_monomial, pow_zero, mul_one] at h
  exact h

theorem poly_of_iterate (hK : isDiscretelyValuedNorm K) (j : Fin (d + 1)) (N : ℕ) (f : GaussCompletion K d)
    (hf : (gaussCompletionPderiv K d j)^[N] f = 0) :
    ∃ e : Fin N → GaussCompletion K d, (∀ i, e i ∈ omitVarsClosure K d {j}) ∧
      f = ∑ i, e i * gaussCompletionVar K d j ^ (i : ℕ) := by
  induction N generalizing f with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    rw [Function.iterate_zero, id] at hf
    rw [hf, Finset.univ_eq_empty, Finset.sum_empty]
  | succ N ih =>
    set g := (gaussCompletionPderiv K d j)^[N] f with hg
    have hDg : gaussCompletionPderiv K d j g = 0 := by
      rw [hg, ← Function.iterate_succ_apply' (gaussCompletionPderiv K d j) N f]; exact hf
    have hgE : g ∈ omitVarsClosure K d {j} := by
      rw [← ker_gaussCompletionPderiv_eq_omitVarsClosure hK {j}]
      intro j' hj'
      rw [Set.mem_singleton_iff.mp hj']
      exact hDg
    set S := omitVarsClosureSubfield (K := K) (d := d) ({j} : Set (Fin (d + 1)))
    have hmem : ∀ y, y ∈ S ↔ y ∈ omitVarsClosure K d {j} := mem_ESub {j}
    have hNne := factorial_ne (K := K) (d := d) N
    set a := g * (((N.factorial : ℕ) : GaussCompletion K d))⁻¹ with ha_def
    have haE : a ∈ omitVarsClosure K d {j} :=
      (hmem _).mp (S.mul_mem ((hmem _).mpr hgE) (S.inv_mem (natCast_mem S _)))
    have hinv : (((N.factorial : ℕ) : GaussCompletion K d))⁻¹ =
        gaussCompletionConst K d (((N.factorial : ℕ) : K))⁻¹ := by
      rw [map_inv₀, map_natCast]
    have hDa : gaussCompletionPderiv K d j a = 0 := by
      rw [ha_def, gaussCompletionPderiv_mul, hinv, gaussCompletionPderiv_κ, hDg, mul_zero, mul_zero, add_zero]
    set h := f - a * gaussCompletionVar K d j ^ N with hh
    have e1 : f = h + a * gaussCompletionVar K d j ^ N := by rw [hh]; ring
    have e3 : ((N.factorial : ℕ) : GaussCompletion K d) * a = g := by
      rw [ha_def, mul_comm, mul_assoc, inv_mul_cancel₀ hNne, mul_one]
    have e2 : g = (gaussCompletionPderiv K d j)^[N] h + ((N.factorial : ℕ) : GaussCompletion K d) * a := by
      rw [hg]
      conv_lhs => rw [e1]
      rw [iterate_gaussCompletionPderiv_add, iter_monomial j a hDa N]
    have hDh : (gaussCompletionPderiv K d j)^[N] h = 0 := by linear_combination -e2 - e3
    obtain ⟨e', he'E, he'⟩ := ih h hDh
    refine ⟨Fin.snoc (α := fun _ => GaussCompletion K d) e' a, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact haE
      · rw [Fin.snoc_castSucc]; exact he'E i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rw [← he']
      exact e1

end
