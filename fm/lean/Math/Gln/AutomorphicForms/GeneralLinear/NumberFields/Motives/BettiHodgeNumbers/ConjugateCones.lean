import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps

open NumberField Filter Matrix GaussianVarieties ComplexConjugate
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers.Rep
open VarietiesAutomorphy DeRham
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {S : Set (MvPolynomial ι (𝓞 K))} {P : Factor} {W : Matrix (Slot K × ι) P.Var Qbar} {C : Matrix P.Var (Slot K × ι) Qbar}

theorem lin_slot {T σ : Type} [Fintype T] [Fintype σ] (C : Matrix σ (T × ι) ℂ) (t : T) (x : ι → ℂ) :
    lin (C.submatrix id (t, ·)) x = C *ᵥ fun p => if p.1 = t then x p.2 else 0 := by
  ext a
  simp [lin, mulVec, dotProduct, Fintype.sum_prod_type]

theorem cone_eq (mo : Model S P W C) (e : Qbar →+* ℂ) : KahlerHodge.cone P = ⋃ r : Slot K, lin ((C.map e).submatrix id (r, ·)) '' coneAt S (e.comp r.1) := by
  obtain ⟨s, hs⟩ := mo.points
  replace hs := hs ℂ ⊤ e (fun τ => (e.comp τ).comp (algebraMap (𝓞 K) K)) ⟨e.comp (Subring.subtype ⊤), fun _ => rfl⟩ (fun _ _ => trivial) fun _ _ => rfl
  have l (y) : W.map e *ᵥ C.map e *ᵥ y = y := by rw [mulVec_mulVec, ← Matrix.map_mul, mo.left, Matrix.map_one _ (map_zero e) (map_one e), one_mulVec]
  have r (y) : C.map e *ᵥ W.map e *ᵥ y = y := by rw [mulVec_mulVec, ← Matrix.map_mul, mo.right, Matrix.map_one _ (map_zero e) (map_one e), one_mulVec]
  ext z
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨z0, h⟩
    obtain ⟨t, a, b⟩ := (hs z z0).1 h
    have : lin ((C.map e).submatrix id (t, ·)) (fun i => (W.map e *ᵥ z) (t, i)) = z := by
      rw [lin_slot]
      refine .trans (congrArg _ (funext fun p => ?_)) (r z)
      split_ifs with q
      · rw [← q]
      · exact (a _ q _).symm
    exact ⟨t, _, ⟨fun q => z0 (by rw [← this, q, map_zero]), b⟩, this⟩
  · rintro ⟨t, x, ⟨x0, b⟩, rfl⟩
    have k (t' i) : (W.map e *ᵥ lin ((C.map e).submatrix id (t, ·)) x) (t', i) = if t' = t then x i else 0 := by rw [lin_slot, l]; congr
    have z0 : lin ((C.map e).submatrix id (t, ·)) x ≠ 0 := fun q => x0 (funext fun i => by simpa [q] using (k t i).symm)
    exact ⟨z0, (hs _ z0).2 ⟨t, fun t' n i => by rw [k, ite_eq_right n], by simpa only [k, ite_true] using b⟩⟩

theorem swap_eq (W : Matrix (Slot K × ι) P.Var Qbar) (C : Matrix P.Var (Slot K × ι) Qbar) (e : Qbar →+* ℂ) (i : K →+* Qbar) (σ : Equiv.Perm (Slot K))
    (a : σ (i, false) = (i, true)) (b : σ (i, true) = (i, false)) (c : ∀ x, x ≠ (i, false) → x ≠ (i, true) → σ x = x) :
    C.map e * (W.map e).submatrix (Prod.map σ id) id = (swapAt W C {i}).map e := by
  rw [swapAt, Matrix.map_mul, submatrix_map]
  congr 3
  funext ⟨⟨τ, ε⟩, j⟩
  by_cases h : τ = i
  · subst h; cases ε <;> simp [a, b]
  · simp [h, c (τ, ε) (by simp [h]) (by simp [h])]

open GaussianVarieties.Weil GaussianVarieties.Weil.Super Setting Ground in
theorem exists_iso [Ground] (h1 : St_forms) (h3 : St_slot) (mo : Model S P W C) {i : K →+* Qbar} {f : obj P ⟶ obj P} (l : IsLin (obj P).e (swapAt W C {i}) f.map)
    {e : Qbar →+* ℂ} {h} (c : Compares e h) (j : ℕ) : ∃ k : ComplexDifferentialForm ι j →ₗ[ℂ] Coh P, Iso (coneAt S (e.comp i)) k (dg P j ⊓ LinearMap.ker (pl f + 1)) (ac P <| h ·) := by
  obtain ⟨k, a, b⟩ := c P j
  rw [cone_eq mo e] at a b
  refine h3 h1 (Slot K) ι P.Var (Coh P) (W.map e) (C.map e) (fun r => coneAt S (e.comp r.1)) (i, false) (i, true) j k _ _ (pl f) ?_ ?_ (fun _ h => h.1 rfl) (by simp) rfl a fun α m => ?_
  · rw [← Matrix.map_mul, mo.left]; convert Matrix.map_one _ (map_zero e) (map_one e)
  · rw [← Matrix.map_mul, mo.right]; convert Matrix.map_one _ (map_zero e) (map_one e)
  · rw [swap_eq W C e i]
    · exact b _ f l α m
    · exact @Equiv.swap_apply_left _ (_) _ _
    · exact @Equiv.swap_apply_right _ (_) _ _
    · exact fun _ => @Equiv.swap_apply_of_ne_of_ne _ (_) _ _ _

theorem exponents_hodge_sum_formula (X : Set (ι → ℂ)) (j : ℕ) (ζ : ℂ) : LanglandsGroupStatements.tx (exponents X j) ζ =
    (∑ p ∈ Finset.range (j + 1), hodge X j p * (Complex.exp ζ ^ p * conj (Complex.exp ζ) ^ (j - p))) / Complex.exp ((2 * ζ.re : ℝ) * (j / 2)) := by
  rw [LanglandsGroupStatements.tx, exponents, Finset.sum_div, ← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun p m => ?_
  have m := Finset.mem_range_succ_iff.1 m
  rw [Multiset.coe_mapAddMonoidHom, Multiset.coe_sumAddMonoidHom, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, mul_div_assoc, ← Complex.exp_conj, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub, LanglandsGroupStatements.ex, Nat.cast_sub m]
  congr 2
  apply Complex.ext <;> simp <;> ring

end GeneralLinearForms.Link.BettiHodgeNumbers.Rep
