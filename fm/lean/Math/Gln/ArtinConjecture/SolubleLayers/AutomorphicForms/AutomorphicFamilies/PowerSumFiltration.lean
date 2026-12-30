import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Eigenvalues
noncomputable section
namespace ArtinSoluble.X.Fr.Coef
open ArtinGalois.AW Places Matrix ComplexConjugate
variable {n : ℕ} {sp : Prop}

open MvPolynomial in
theorem newton {A : Type} [CommRing A] [Algebra ℂ A] (F : ℕ → Submodule ℂ A) (mono : Monotone F) (one : 1 ∈ F 0)
    (mul : ∀ {i j a b}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j)) (t u : Fin (2 * n + 1) → A) (inv : ∀ j, t j * u j = 1) (det : ∏ j, t j = 1)
    (ht : ∀ m, 0 < m → m ≤ n → ∑ j, t j ^ m ∈ F m) (hu : ∀ m, 0 < m → m ≤ n → ∑ j, u j ^ m ∈ F m) (m) (m0 : 0 < m) : ∑ j, t j ^ m ∈ F m := by
  have sg {k i : ℕ} {a} (h : a ∈ F i) : (-1) ^ k * a ∈ F i := by simpa using zsmul_mem h ((-1) ^ k)
  have ps (t : Fin (2 * n + 1) → A) (m) : aeval t (psum _ ℂ m) = ∑ j, t j ^ m := by simp [psum]
  have low (t : Fin (2 * n + 1) → A) (h : ∀ m, 0 < m → m ≤ n → ∑ j, t j ^ m ∈ F m) (k) (l : k ≤ n) : aeval t (esymm _ ℂ k) ∈ F k := by
    induction k using Nat.strong_induction_on with | _ k ih => ?_
    obtain rfl | k0 := eq_or_ne k 0
    · simpa
    rw [← (F k).smul_mem_iff (s := (k : ℂ)) (by simpa), ← map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_esymm_eq_sum]
    simp only [map_mul, map_pow, map_neg, map_one, map_sum, mul_assoc, ps]
    refine sg (sum_mem fun a m => sg ?_)
    simp at m
    exact mono m.1.le (mul (ih _ m.2 (by omega)) (h _ (by omega) (by omega)))
  have all (k) : aeval t (esymm _ ℂ k) ∈ F k := by
    obtain l | l := le_or_gt k n
    · exact low t ht k l
    obtain g | g := lt_or_ge (2 * n + 1) k
    · rw [esymm, Finset.powersetCard_eq_empty.2 (by simpa)]; simp
    convert mono (show _ ≤ k by omega) (low u hu (2 * n + 1 - k) (by omega)) using 1
    simp only [esymm, map_sum, map_prod, aeval_X]
    refine Finset.sum_bijective _ compl_bijective (fun s => by have := s.card_le_univ; simp [Finset.card_compl] at this ⊢; omega) fun s _ => ?_
    exact left_inv_eq_right_inv ((s.prod_mul_prod_compl t).trans det) (by simp [← Finset.prod_mul_distrib, inv])
  induction m using Nat.strong_induction_on with | _ k ih => ?_
  rw [← ps, psum_eq_mul_esymm_sub_sum _ _ _ m0]
  simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_sub, map_natCast, mul_assoc, ps]
  refine sub_mem (sg (by simpa using nsmul_mem (all k) k)) (sum_mem fun a m => sg ?_)
  simp at m
  exact mono m.1.le (mul (all _) (ih _ (by omega) (by omega)))

theorem mem_grp {g : OddUnitaryGroup n} : g ∈ grp n sp ↔ (sp → g.1.det = 1) ∧ (¬ sp → g.1ᵀ * DegenerateAlternatingMatrix n * g.1 = DegenerateAlternatingMatrix n ∧ g.1 *ᵥ Pi.single 0 1 = Pi.single 0 1) := by
  classical exact ite_prop_iff_and

theorem det_grp (g : grp n sp) : g.1.1.det = 1 := by
  refine (em sp).elim (mem_grp.1 g.2).1 fun h => ?_
  obtain ⟨j, z⟩ := (mem_grp.1 g.2).2 h
  generalize g.1.1 = A at j z
  replace z (i) : A i 0 = if i = 0 then 1 else 0 := by simpa [Pi.single_apply] using congrFun z i
  let f : Unit ⊕ Fin n ⊕ Fin n → Fin (2 * n + 1) := Sum.elim 0 (Sum.elim (fun i => ⟨2 * n - i, by omega⟩) fun i => ⟨i + 1, by omega⟩)
  have b : f.Bijective := (Fintype.bijective_iff_injective_and_card f).2
    ⟨by rintro (i | i | i) (j | j | j) <;> simp [f, Fin.ext_iff] <;> omega, by simp; omega⟩
  have eJ : (DegenerateAlternatingMatrix n).submatrix f f = fromBlocks 0 0 0 (J (Fin n) ℂ) := by
    ext (i | i | i) (j | j | j) <;> simp [f, DegenerateAlternatingMatrix, J, one_apply] <;> grind
  obtain ⟨B, D, e⟩ : ∃ B D, A.submatrix f f = fromBlocks 1 B 0 D := ⟨(A.submatrix f f).toBlocks₁₂, (A.submatrix f f).toBlocks₂₂, by
    ext (i | i) (j | j)
    exacts [z 0, rfl, (z _).trans (if_neg (b.1.ne (Sum.inr_ne_inl (a := ())))), rfl]⟩
  replace j := congrArg (·.submatrix f f) j
  simp only [submatrix_mul _ _ f f f b, ← transpose_submatrix, e, eJ, fromBlocks_transpose, fromBlocks_multiply] at j
  refine (det_submatrix_equiv_self (.ofBijective f b) A).symm.trans ((congrArg det e).trans ?_)
  rw [det_fromBlocks_zero₂₁, det_one, one_mul]
  exact SymplecticGroup.det_eq_one (SymplecticGroup.mem_iff'.2 (by simpa using j))

open scoped Matrix.Norms.L2Operator in
theorem exists_eig (g : grp n sp) : ∃ t : Fin (2 * n + 1) → ℂ, (∀ j, t j * conj (t j) = 1) ∧ ∏ j, t j = 1 ∧ ∀ m, (g.1.1 ^ m).trace = ∑ j, t j ^ m := by
  have en (s : Multiset ℂ) (N) (h : s.card = N) : ∃ t : Fin N → ℂ, s = Finset.univ.val.map t := by
    obtain ⟨l⟩ := s
    obtain rfl : l.length = N := h
    exact ⟨l.get, by simp⟩
  obtain ⟨t, e⟩ := en g.1.1.charpoly.roots (2 * n + 1) (by simp [IsAlgClosed.card_roots_eq_natDegree])
  refine ⟨t, fun j => ?_, by rw [← det_grp g, det_eq_prod_roots_charpoly, e]; rfl, fun m => ?_⟩
  · have := spectrum.norm_eq_one_of_unitary g.1.2 (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots (e ▸ Multiset.mem_map_of_mem t (Finset.mem_univ_val j))))
    simp [Complex.mul_conj', this]
  rw [ArtinGaloisProofs.SpecialUnitaryWeylMoments.trace_pow', e, Multiset.map_map]; rfl

theorem real_tr (h : ¬ sp) (g : grp n sp) (m : ℕ) : conj (g.1.1 ^ m).trace = (g.1.1 ^ m).trace := by
  rw [show g.1.1 ^ m = (g ^ m).1.1 by simp]
  obtain ⟨⟨A, u⟩, k⟩ := g ^ m
  obtain ⟨j, z⟩ := (mem_grp.1 k).2 h
  replace j := congrArg (· * star A) j
  simp only [mul_assoc, u.2, mul_one] at j
  refine (map_sum ..).trans (Fintype.sum_equiv (.neg _) _ _ fun i => ?_).symm
  obtain rfl | i0 := eq_or_ne i 0
  · simp [show A 0 0 = 1 by simpa using congrFun z 0]
  have zero (a b) (h : -a ≠ b) : DegenerateAlternatingMatrix n a b = 0 := if_neg fun e => h (neg_eq_of_add_eq_zero_right (Fin.ext (by simp [Fin.val_add, e])))
  have e : ∑ a, A a i * DegenerateAlternatingMatrix n a (-i) = ∑ a, DegenerateAlternatingMatrix n i a * conj (A (-i) a) := congrFun₂ j i (-i)
  rw [Fintype.sum_eq_single i fun a h => by rw [zero _ _ (neg_injective.ne h), mul_zero],
    Fintype.sum_eq_single (-i) fun a h => by rw [zero _ _ h.symm, zero_mul], mul_comm] at e
  refine mul_left_cancel₀ ?_ e
  rw [DegenerateAlternatingMatrix, of_apply, if_pos (by rw [Fin.val_neg, if_neg i0]; omega)]; split_ifs <;> simp

open Complex in
theorem exists_diag (θ : Fin (2 * n + 1) → ℝ) (z : ∑ j, θ j = 0) (s : ¬ sp → ∀ j, θ (-j) = -θ j) : ∃ g : grp n sp, g.1.1 = diagonal fun j => exp (θ j * I) := by
  refine ⟨⟨⟨diagonal fun j => exp (θ j * I), mem_unitaryGroup_iff.2 ?_⟩, mem_grp.2 ⟨fun _ => ?_, fun h => ⟨?_, ?_⟩⟩⟩, rfl⟩
  · simp [star_eq_conjTranspose, mul_conj']
  · rw [det_diagonal, ← exp_sum, ← Finset.sum_mul, ← ofReal_sum, z]; simp
  · ext i j
    simp only [diagonal_transpose, mul_diagonal, diagonal_mul]
    by_cases e : i.1 + j = 2 * n + 1
    · obtain rfl : -i = j := neg_eq_of_add_eq_zero_right (Fin.ext (by simp [Fin.val_add, e]))
      rw [mul_right_comm, ← exp_add, s h]; simp
    · simp [DegenerateAlternatingMatrix, e]
  · have := s h 0
    rw [neg_zero] at this
    rw [diagonal_mulVec_single, show θ 0 = 0 by linarith]; simp

variable {B : Places}

theorem len_add (μ ν : B.P →₀ ℕ) : len (μ + ν) = len μ * len ν := Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _

theorem le_len (h : B.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) : 2 ^ ∑ p ∈ μ.support, μ p * deg p ≤ len μ := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun p _ => (pow_mul' ..).trans_le (Nat.pow_le_pow_left (Nat.pow_le_pow_left (h.1 _) _) _)

theorem cover {P : Type} (s : Finset (P →₀ ℕ)) : ∃ (t : Finset P) (u : P → Finset (P →₀ ℕ)), s.card ≤ ∑ p ∈ t, (u p).card + 1 ∧
    ∀ p, ∀ ν ∈ u p, ν + Finsupp.single p 1 ∈ s := by
  classical
  obtain ⟨u, h⟩ : ∃ u : P → Finset (P →₀ ℕ), ∀ p ν, ν ∈ u p ↔ ν + Finsupp.single p 1 ∈ s :=
    ⟨fun p => s.preimage (· + Finsupp.single p 1) (add_left_injective _).injOn, by simp⟩
  have sub : s ⊆ insert 0 ((s.biUnion Finsupp.support).biUnion fun p => (u p).image (· + Finsupp.single p 1)) := by
    refine fun μ m => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun n => ?_)
    obtain ⟨p, k⟩ := Finsupp.support_nonempty_iff.2 n
    have e := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 k)
    simp only [Finset.mem_biUnion, Finset.mem_image, h]
    exact ⟨p, ⟨μ, m, k⟩, _, by rwa [e], e⟩
  exact ⟨s.biUnion Finsupp.support, u, by grw [Finset.card_le_card sub, Finset.card_insert_le, Finset.card_biUnion_le]; exact Nat.succ_le_succ (Finset.sum_le_sum fun _ _ => Finset.card_image_le), fun p ν => (h p ν).1⟩

theorem count (h : B.HasBoundedNormMultiplicity) : ∃ O : ℕ, ∀ (l : ℕ) (s : Finset (B.P →₀ ℕ)), (∀ μ ∈ s, len μ ≤ l) → s.card ≤ l ^ O := by
  classical
  obtain ⟨M, hM⟩ := h.2
  have two (p : B.P) : 2 ≤ nm p := (h.1 _).trans (Nat.le_self_pow p.1.2.2.ne_zero _)
  have sq (t : Finset B.P) : ∑ p ∈ t, ((nm p : ℝ) ^ 2)⁻¹ ≤ M := by
    rw [← Finset.sum_fiberwise_of_maps_to' (g := nm) (t := .Ioo 1 (t.sup nm + 1)) (fun p m => Finset.mem_Ioo.2 ⟨two p, Nat.lt_succ_of_le (Finset.le_sup m)⟩)
      fun m => ((m : ℝ) ^ 2)⁻¹]
    refine le_trans ?_ (mul_le_of_le_one_right M.cast_nonneg ((sum_Ioo_inv_sq_le 1 (t.sup nm + 1)).trans (by norm_num)))
    simp only [Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    gcongr with m
    exact (Set.ncard_coe_finset _).ge.trans ((Set.ncard_le_ncard (fun _ h => (Finset.mem_filter.1 h).2) (hM m).1).trans (hM m).2)
  refine ⟨M + 2, fun l => ?_⟩
  induction l using Nat.strong_induction_on with | _ l ih => ?_
  intro s hs
  obtain rfl | ⟨μ, m⟩ := s.eq_empty_or_nonempty
  · simp
  have l0 : 0 < l := (Nat.two_pow_pos _).trans_le ((le_len h μ).trans (hs μ m))
  have lt (t : Finset B.P) : ∑ p ∈ t, (l / nm p) ^ (M + 2) < l ^ (M + 2) := by
    rw [← Nat.cast_lt (α := ℝ)]; push_cast
    calc _ ≤ ∑ p ∈ t, (l : ℝ) ^ (M + 2) / 2 ^ M * ((nm p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun p _ => by
           grw [Nat.cast_div_le]
           rw [div_pow, pow_add (nm p : ℝ), ← div_div, ← div_eq_mul_inv]; gcongr; exact mod_cast two p
      _ < (l : ℝ) ^ (M + 2) / 2 ^ M * 2 ^ M := by rw [← Finset.mul_sum]; gcongr; exact (sq t).trans_lt (mod_cast Nat.lt_two_pow_self)
      _ = _ := by simp
  obtain ⟨t, u, le, k⟩ := cover s
  refine le.trans (Nat.add_one_le_of_lt (lt_of_le_of_lt (Finset.sum_le_sum fun p _ => ?_) (lt t)))
  refine ih (l / nm p) (Nat.div_lt_self l0 (two p)) (u p) fun ν m => ?_
  have := hs _ (k p ν m)
  rw [len_add, show len (.single p 1) = nm p by simp [len]] at this
  exact (Nat.le_div_iff_mul_le (two_pos.trans_le (two p))).2 this

end ArtinSoluble.X.Fr.Coef
