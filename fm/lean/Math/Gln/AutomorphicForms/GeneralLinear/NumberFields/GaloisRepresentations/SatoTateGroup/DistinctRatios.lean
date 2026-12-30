import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps

open Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)

namespace Ratio
variable {d : ℕ} {W : Submodule ℂ (ComplexSquareMatrix₆ d)} (V : UnitaryMatrixGroup₂ d)

def cj (W : Submodule ℂ (ComplexSquareMatrix₆ d)) : Submodule ℂ (ComplexSquareMatrix₆ d) := W.comap (LinearMap.mulRight ℂ (star V.1) ∘ₗ LinearMap.mulLeft ℂ V.1)
theorem mem_unitaryConj {X : ComplexSquareMatrix₆ d} : X ∈ cj V W ↔ V.1 * X * star V.1 ∈ W := Iff.rfl
theorem star_mul_mul (X : ComplexSquareMatrix₆ d) : star V.1 * (V.1 * X) = X := by rw [← mul_assoc, V.2.1, one_mul]
theorem mul_star_mul (X : ComplexSquareMatrix₆ d) : V.1 * (star V.1 * X) = X := by rw [← mul_assoc, V.2.2, one_mul]
theorem mem_cj' {X : ComplexSquareMatrix₆ d} : star V.1 * X * V.1 ∈ cj V W ↔ X ∈ W := by simp only [mem_unitaryConj, mul_assoc, mul_star_mul, V.2.2, mul_one]
theorem eq_top_of_cj_eq_top (h : cj V W = ⊤) : W = ⊤ := eq_top_iff.2 fun _ _ => (mem_cj' V).1 (h ▸ Submodule.mem_top)

theorem starLie_unitaryConj (h : StarLie W) : StarLie (cj V W) := by
  refine ⟨by simpa only [mem_unitaryConj, mul_one, V.2.2] using h.1, fun X x => ⟨?_, fun Y y => ?_⟩⟩
  · simpa only [mem_unitaryConj, ← star_eq_conjTranspose, star_mul, star_star, mul_assoc] using (h.2 _ ((mem_unitaryConj V).1 x)).1
  · simpa only [mem_unitaryConj, mul_assoc, star_mul_mul, mul_sub, sub_mul] using (h.2 _ ((mem_unitaryConj V).1 x)).2 _ ((mem_unitaryConj V).1 y)

theorem prim_unitaryConj (h : Prim W) : Prim (cj V W) := by
  refine ⟨starLie_unitaryConj V h.1, h.2.1, fun U st => ?_⟩
  have e (x) : star V.1 *ᵥ (V.1 *ᵥ x) = x := by rw [mulVec_mulVec, V.2.1, one_mulVec]
  refine (h.2.2 (U.comap (star V.1).mulVecLin) fun X x hx => ?_).imp (fun z => eq_bot_iff.2 fun x hx => ?_) fun z => eq_top_iff.2 fun x _ => ?_
  · simpa only [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mul_assoc, V.2.2, mul_one] using st ⟨_, (mem_cj' V).2 X.2⟩ (star V.1 *ᵥ x) hx
  · have : V.1 *ᵥ x = 0 := z.le (show star V.1 *ᵥ (V.1 *ᵥ x) ∈ U by rwa [e])
    rw [← e x, this, mulVec_zero]; rfl
  · exact e x ▸ z.ge (Submodule.mem_top (x := V.1 *ᵥ x))

theorem keeps_unitaryConj {s : UnitaryMatrixGroup₂ d} (h : Keeps W s) : Keeps (cj V W) (star V * s * V) := fun X x => by
  simpa only [mem_unitaryConj, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_assoc, mul_star_mul, V.2.2, mul_one] using h _ ((mem_unitaryConj V).1 x)

theorem part {l : Fin d → Fin d → ℂ} (h : ∀ Y ∈ W, (of fun i j => l i j * Y i j) ∈ W) {Y : ComplexSquareMatrix₆ d} (y : Y ∈ W) (c : ℂ) : (of fun i j => if l i j = c then Y i j else 0) ∈ W := by
  have k (s : Finset ℂ) : (of fun i j => (∏ a ∈ s, (l i j - a)) * Y i j) ∈ W := by
    induction s using Finset.induction_on with
    | empty => convert y using 1; ext; simp
    | insert a s n ih => convert W.sub_mem (h _ ih) (W.smul_mem a ih) using 1; ext; simp [Finset.prod_insert n]; ring
  let s := (Finset.univ.image l.uncurry).erase c
  have ne : ∏ a ∈ s, (c - a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => sub_ne_zero.2 (Finset.ne_of_mem_erase ha).symm
  convert W.smul_mem (∏ a ∈ s, (c - a))⁻¹ (k s) using 1
  ext i j
  simp only [of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with e
  · rw [e, inv_mul_cancel_left₀ ne]
  · rw [Finset.prod_eq_zero (s := s) (f := fun a => l i j - a) (Finset.mem_erase.2 ⟨e, Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))⟩) (sub_self _), zero_mul, mul_zero]

theorem ad_diag (h : StarLie W) {x : Fin d → ℂ} (hx : diagonal x ∈ W) : ∀ Y ∈ W, (of fun i j => (x i - x j) * Y i j) ∈ W := fun Y y => by
  convert (h.2 _ hx).2 _ y using 1; ext; simp; ring

theorem moves (h : Prim W) {S : Set (Fin d)} (z : ∀ Y ∈ W, Y.IsHermitian → ∀ l ∉ S, ∀ k ∈ S, Y l k = 0) {j : Fin d} (hj : j ∈ S) (i : Fin d) : i ∈ S := by
  have z' (Y) (y : Y ∈ W) (l) (hl : l ∉ S) (k) (hk : k ∈ S) : Y l k = 0 := by
    have a := z _ (W.add_mem y (h.1.2 _ y).1) (isHermitian_add_transpose_self Y) l hl k hk
    have b := z _ (W.smul_mem Complex.I (W.sub_mem y (h.1.2 _ y).1)) (by ext; simp; ring) l hl k hk
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_eq_zero, Complex.I_ne_zero, false_or] at a b
    linear_combination (a + b) / 2
  rcases h.2.2 (.pi Sᶜ fun _ => ⊥) fun X x hx l hl => Finset.sum_eq_zero (s := .univ) fun k _ => mul_eq_zero.2 <| (em (k ∈ S)).imp (z' _ X.2 l hl k) (hx k) with e | e
  · have : Pi.single j (1 : ℂ) = (0 : Fin d → ℂ) := e.le fun l hl => Pi.single_eq_of_ne (fun r : l = j => hl (r ▸ hj)) _
    simp at this
  · by_contra n
    exact one_ne_zero (show (1 : ℂ) = 0 from e.ge (Submodule.mem_top (x := 1)) i n)

theorem top_of (h : Prim W) {l : Fin d → Fin d → ℂ} (st : ∀ Y ∈ W, (of fun i j => l i j * Y i j) ∈ W) (u : ∀ i j k m, i ≠ j → l i j = l k m → i = k ∧ j = m) : W = ⊤ := by
  have one {Y} (y : Y ∈ W) {i j} (n : i ≠ j) (ne : Y i j ≠ 0) : single i j (1 : ℂ) ∈ W := by
    convert W.smul_mem (Y i j)⁻¹ (part st y (l i j)) using 1
    ext k m
    by_cases e : i = k ∧ j = m
    · obtain ⟨rfl, rfl⟩ := e; simp [ne]
    · simp [single, e, show l k m ≠ l i j from fun r => e (u _ _ _ _ n r.symm)]
  have off (i j) : i = j ∨ single i j (1 : ℂ) ∈ W := by
    refine moves h (S := {i | i = j ∨ single i j (1 : ℂ) ∈ W}) (fun Y y _ a ha b hb => by_contra fun ne => ?_) (.inl rfl) i
    have ab := one y (fun r : a = b => ha (r ▸ hb)) ne
    rcases hb with rfl | hb
    · exact ha (.inr ab)
    · have aj : j ≠ a := fun r => ha (.inl r.symm)
      exact ha (.inr (by simpa [aj] using (h.1.2 _ ab).2 _ hb))
  have df (i j) : single i i (1 : ℂ) - single j j 1 ∈ W := by
    rcases eq_or_ne i j with rfl | n
    · simp
    · simpa using (h.1.2 _ ((off i j).resolve_left n)).2 _ ((off j i).resolve_left n.symm)
  have all (i j) : single i j (1 : ℂ) ∈ W := by
    refine (off i j).elim (fun r => ?_) id
    subst r
    have := W.add_mem (W.sum_mem (t := .univ) fun j _ => df i j) h.1.1
    rw [Finset.sum_sub_distrib, sum_single_one, sub_add_cancel, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact (W.smul_mem_iff (by exact_mod_cast h.2.1.ne')).1 this
  refine eq_top_iff.2 fun X _ => ?_
  rw [matrix_eq_sum_single X]
  exact W.sum_mem fun i _ => W.sum_mem fun j _ => by simpa using W.smul_mem (X i j) (all i j)

theorem top_of_diag (h : Prim W) {x : Fin d → ℂ} (hx : diagonal x ∈ W) (u : ∀ i j k m, i ≠ j → x i + x m = x k + x j → i = k ∧ j = m) : W = ⊤ :=
  top_of h (ad_diag h.1 hx) fun i j k m n e => u i j k m n (by linear_combination e)

theorem exists_equiv (x : Fin d → ℂ) : ∃ e : Fin d ≃ (Finset.univ.val.map x : Multiset ℂ), ∀ i, (e i : ℂ) = x i := by
  let f (i : Fin d) : (Finset.univ.val : Multiset (Fin d)) := ⟨i, 0, by simp⟩
  have : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e => congrArg Sigma.fst e, by simp⟩
  exact ⟨(Equiv.ofBijective f this).trans (Multiset.mapEquiv _ x), fun i => Multiset.mapEquiv_apply ..⟩
theorem ratios_iff (x : Fin d → ℂ) : Ratios (Finset.univ.val.map x) ↔ ∀ i j k m, i ≠ j → x i * x m = x k * x j → i = k ∧ j = m := by
  obtain ⟨e, h⟩ := exists_equiv x
  simp only [Ratios, e.surjective.forall, h, e.injective.eq_iff, ne_eq]
theorem gaps_iff (x : Fin d → ℂ) : HasDistinctDifferences₂ (Finset.univ.val.map x) ↔ ∀ i j k m, i ≠ j → x i + x m = x k + x j → i = k ∧ j = m := by
  obtain ⟨e, h⟩ := exists_equiv x
  simp only [HasDistinctDifferences₂, e.surjective.forall, h, e.injective.eq_iff, ne_eq]

theorem exists_sorted {H : ComplexSquareMatrix₆ d} (h : H.IsHermitian) : ∃ (V : UnitaryMatrixGroup₂ d) (x : Fin d → ℝ), Monotone x ∧ H = V.1 * diagonal (fun i => (x i : ℂ)) * star V.1 := by
  let σ := Tuple.sort h.eigenvalues
  have k (A B : ComplexSquareMatrix₆ d) : A.submatrix id σ * star (B.submatrix id σ) = A * star B := by
    rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv]; rfl
  refine ⟨⟨h.eigenvectorUnitary.1.submatrix id σ, mem_unitaryGroup_iff.2 ((k _ _).trans h.eigenvectorUnitary.2.2)⟩, _, Tuple.monotone_sort h.eigenvalues, ?_⟩
  refine h.spectral_theorem.trans (((k _ _).symm).trans ?_)
  congr 1; ext; simp [σ]

theorem exists_diag (h : Prim W) {a b : Fin d} (n : a ≠ b) : ∃ (V : UnitaryMatrixGroup₂ d) (x : Fin d → ℝ), Monotone x ∧ diagonal (fun i => (x i : ℂ)) ∈ cj V W ∧ ∃ i, x i ≠ x a := by
  by_contra! z
  refine n (moves h (S := {b}) (fun Y y hy l hl k hk => ?_) rfl a)
  obtain ⟨V, x, m, rfl⟩ := exists_sorted hy
  simp only [z V x m y, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, mul_one, V.2.2]
  simp [one_apply_ne (show l ≠ k from fun r => hl (r ▸ hk))]
end Ratio
open Ratio

theorem s_ratio : St_ratio := by
  rintro d W h (⟨s, k, r⟩ | ⟨H, m, hH, g⟩ | rfl)
  · obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal s.2
    rw [e, LanglandsGroupTheory.Forms.roots_conj V.2.1, ratios_iff] at r
    have e' : (star V * s * V).1 = diagonal x := by simp only [Submonoid.coe_mul, Unitary.coe_star, e, mul_assoc, star_mul_mul, V.2.1, mul_one]
    have u (i) : x i * conj (x i) = 1 := by simpa [e', star_eq_conjTranspose] using congrFun₂ (star V * s * V).2.2 i i
    refine eq_top_of_cj_eq_top V (top_of (prim_unitaryConj V h) (l := fun i j => x i * conj (x j)) (fun Y y => ?_) fun i j k m n e => r i j k m n ?_)
    · convert keeps_unitaryConj V k Y y using 1; ext; simp [e', star_eq_conjTranspose]; ring
    · linear_combination x j * x m * e - x i * x m * u j + x k * x j * u m
  · obtain ⟨V, x, -, rfl⟩ := exists_sorted hH
    rw [LanglandsGroupTheory.Forms.roots_conj V.2.1, gaps_iff] at g
    exact eq_top_of_cj_eq_top V (top_of_diag (prim_unitaryConj V h) m g)
  · obtain ⟨V, x, -, m, i, n⟩ := exists_diag h (a := 0) (b := 1) (by simp)
    refine eq_top_of_cj_eq_top V (top_of_diag (prim_unitaryConj V h) m ?_)
    norm_cast
    revert i
    simp only [Fin.forall_fin_two]
    grind

end GeneralLinearForms.Link.SatoTateGroupIdentification
