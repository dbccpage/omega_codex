import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations
open LocalCorrespondence (WD)

theorem cast_tr {x : LocalCorrespondence.LF} {m m' : ℕ} (h : m = m') (V : WD x m) (w : x.W) :
    (h ▸ V : WD x m').tr w = V.tr w := by subst h; rfl
theorem cast_N {x : LocalCorrespondence.LF} {m m' : ℕ} (h : m = m') (V : WD x m) :
    (h ▸ V : WD x m').N = 0 ↔ V.N = 0 := by subst h; rfl

theorem roots_card {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : M.charpoly.roots.card = n := by
  rw [splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
theorem roots_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : M.charpoly.roots.sum = M.trace :=
  (Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)).symm

theorem root_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (h : M ^ m = 1) :
    ∀ z ∈ M.charpoly.roots, z ^ m = 1 := by
  intro z hz
  have h0 : M.charpoly.IsRoot z := (mem_roots (Matrix.charpoly_monic M).ne_zero).1 hz
  rw [IsRoot, Matrix.eval_charpoly] at h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have e1 : M.mulVec v = z • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
    rw [← hv0, Matrix.scalar_apply]
    funext i; simp [Matrix.mulVec_diagonal]
  have e2 : ∀ k : ℕ, (M ^ k).mulVec v = z ^ k • v := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have := e2 m
  rw [h, Matrix.one_mulVec] at this
  have h3 : (z ^ m - 1) • v = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 hv

theorem charpoly_root_eq_one_or_neg_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : M * M = 1) :
    ∀ z ∈ M.charpoly.roots, z = 1 ∨ z = -1 := by
  intro z hz
  have := root_pow M 2 (by rw [sq, h]) z hz
  rw [sq] at this
  exact mul_self_eq_one_iff.1 this

theorem eq_replicate_add_replicate_of_sign (S : Multiset ℂ) (hS : ∀ z ∈ S, z = 1 ∨ z = -1) :
    S = Multiset.replicate (S.filter (· = 1)).card 1 + Multiset.replicate (S.filter (fun z => ¬ z = 1)).card (-1) := by
  conv_lhs => rw [← Multiset.filter_add_not (· = 1) S]
  congr 1
  · exact Multiset.eq_replicate.2 ⟨rfl, fun b hb => (Multiset.mem_filter.1 hb).2⟩
  · refine Multiset.eq_replicate.2 ⟨rfl, fun b hb => ?_⟩
    obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 hb
    exact (hS b h1).resolve_left h2

theorem multiset_sign_eq_of_card_of_sum (S T : Multiset ℂ) (hS : ∀ z ∈ S, z = 1 ∨ z = -1) (hT : ∀ z ∈ T, z = 1 ∨ z = -1)
    (hc : S.card = T.card) (hs : S.sum = T.sum) : S = T := by
  rw [eq_replicate_add_replicate_of_sign S hS, eq_replicate_add_replicate_of_sign T hT] at hc hs ⊢
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul, mul_one, mul_neg] at hc hs
  set a := (S.filter (· = 1)).card
  set b := (S.filter (fun z => ¬ z = 1)).card
  set a' := (T.filter (· = 1)).card
  set b' := (T.filter (fun z => ¬ z = 1)).card
  have hc' : ((a + b : ℕ) : ℂ) = ((a' + b' : ℕ) : ℂ) := by rw [hc]
  push_cast at hc'
  have ha : (a : ℂ) = a' := by linear_combination (hc' + hs) / 2
  have hb : (b : ℂ) = b' := by linear_combination (hc' - hs) / 2
  rw [Nat.cast_inj.1 ha, Nat.cast_inj.1 hb]

theorem inv_roots {n n' : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (M' : Matrix (Fin n') (Fin n') ℂ) (h : M * M = 1)
    (h' : M' * M' = 1) (hn : n = n') (ht : M.trace = M'.trace) : M.charpoly.roots = M'.charpoly.roots :=
  multiset_sign_eq_of_card_of_sum _ _ (charpoly_root_eq_one_or_neg_one M h) (charpoly_root_eq_one_or_neg_one M' h') (by rw [roots_card, roots_card, hn]) (by rw [roots_sum, roots_sum, ht])


theorem mat_eq_zero {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℂ) (h : LinearMap.ker M.mulVecLin = ⊤) : M = 0 :=
  Matrix.ext_iff_mulVec.2 fun v => by
    have : v ∈ LinearMap.ker M.mulVecLin := h ▸ Submodule.mem_top
    simpa using this

theorem tensor_monodromy_eq_zero₂ {x : LocalCorrespondence.LF} {n m l : ℕ} {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U)
    (hV : V.N = 0) (hV' : V'.N = 0) : U.N = 0 := by
  obtain ⟨_, t, hspan, ht⟩ := h
  apply mat_eq_zero
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro c ⟨a, b, rfl⟩
  simp [(ht a b).1, hV, hV']

theorem sum_N {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ}
    {U : WD x n} (h : WD.IsSum V s U) (hV : ∀ i, (V i).N = 0) : U.N = 0 := by
  obtain ⟨_, j, hsup, hj⟩ := h
  apply mat_eq_zero
  rw [eq_top_iff, ← hsup]
  refine iSup_le fun i => ?_
  rintro _ ⟨y, rfl⟩
  simp [Matrix.mulVec_mulVec, (hj i).1, hV i]

theorem dual_N {x : LocalCorrespondence.LF} {n : ℕ} {V U : WD x n} (h : V.IsDual U) (hV : V.N = 0) : U.N = 0 := by
  obtain ⟨B, hB, -⟩ := h
  rw [hV, Matrix.transpose_zero, zero_mul, eq_comm, neg_eq_zero] at hB
  calc U.N = (B⁻¹).val * (B.val * U.N) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = 0 := by rw [hB, mul_zero]

theorem res_N {x y : LocalCorrespondence.LF} {n : ℕ} {e : LocalCorrespondence.Ext x y} {V : WD x n} {U : WD y n} (h : WD.IsRes e V U)
    (hV : V.N = 0) : U.N = 0 := by
  obtain ⟨X, hX, -⟩ := h
  rw [hV, mul_zero] at hX
  calc U.N = U.N * X.val * (X⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 0 := by rw [hX, zero_mul]

theorem tr_conj {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (X : GL (Fin n) ℂ) (h : A * X.val = X.val * B) :
    A.trace = B.trace := by
  have : A = X.val * B * (X⁻¹).val := by rw [← h, mul_assoc, Units.mul_inv, mul_one]
  rw [this, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem res_tr {x y : LocalCorrespondence.LF} {n : ℕ} {e : LocalCorrespondence.Ext x y} {V : WD x n} {U : WD y n} (h : WD.IsRes e V U)
    {w' : y.W} {w : x.W} (hw : e.Im w' w) : U.tr w' = V.tr w := by
  obtain ⟨X, -, hX⟩ := h
  exact tr_conj _ _ X (hX w' w hw)

theorem aeval_mulVecLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p : ℂ[X]) :
    aeval M.mulVecLin p = (aeval M p).mulVecLin := by
  rw [← Matrix.toLin'_apply', ← Matrix.toLin'_apply']
  exact aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)) M p

theorem isSemisimple_of_pow_eq_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (hm : 0 < m) (h : M ^ m = 1) :
    Module.End.IsSemisimple M.mulVecLin := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ m - C 1)
  · exact (separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hm.ne') one_ne_zero).squarefree
  · rw [aeval_mulVecLin]; simp [h]

theorem fin_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (hm : 0 < m) (h : M ^ m = 1)
    (ht : M.trace = n) : M = 1 := by
  have hr : ∀ z ∈ M.charpoly.roots, z = 1 := by
    intro z hz
    have h1 : ∀ z ∈ M.charpoly.roots, z.re ≤ 1 := fun z hz => by
      have := Complex.norm_eq_one_of_pow_eq_one (root_pow M m h z hz) hm.ne'
      exact (Complex.re_le_norm z).trans this.le
    obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hz
    have hsum : (M.charpoly.roots.map Complex.re).sum = n := by
      have e : ∀ T : Multiset ℂ, (T.map Complex.re).sum = T.sum.re := fun T =>
        Multiset.induction_on T (by simp) fun a T ih => by simp [ih]
      rw [e, roots_sum, ht]; simp
    have hcard := roots_card M
    rw [hS] at hsum hcard h1
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at hsum hcard
    have h2 : (S.map Complex.re).sum ≤ (S.map fun _ => (1 : ℝ)).sum :=
      Multiset.sum_map_le_sum_map _ _ fun a ha => h1 a (Multiset.mem_cons_of_mem ha)
    simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at h2
    have hre : z.re = 1 := by
      have := h1 z (Multiset.mem_cons_self _ _)
      have hc : (n : ℝ) = S.card + 1 := by rw [← hcard]; push_cast; ring
      linarith
    have hn := Complex.norm_eq_one_of_pow_eq_one (root_pow M m h z hz) hm.ne'
    apply Complex.ext
    · simpa using hre
    · have h5 : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, hn]; norm_num
      rw [hre] at h5
      simpa using mul_self_eq_zero.1 (by linarith : z.im * z.im = 0)
  have hcp : M.charpoly = (X - C 1) ^ n := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic M),
      Multiset.eq_replicate.2 ⟨roots_card M, hr⟩]
    simp
  have h1 : minpoly ℂ M ∣ (X - C 1) ^ n := minpoly.dvd ℂ M (by rw [← hcp, Matrix.aeval_self_charpoly])
  have h2 : minpoly ℂ M ∣ X ^ m - C 1 := minpoly.dvd ℂ M (by simp [h])
  have hsq : Squarefree (minpoly ℂ M) :=
    ((separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hm.ne') one_ne_zero).squarefree).squarefree_of_dvd h2
  obtain ⟨i, hi, hass⟩ := (dvd_prime_pow (prime_X_sub_C (1 : ℂ)) n).1 h1
  have hi1 : i ≤ 1 := by
    by_contra hc
    have hsq' := (hass.squarefree_iff).1 hsq
    have : (X - C (1 : ℂ)) * (X - C 1) ∣ (X - C 1) ^ i := by
      rw [← sq]; exact pow_dvd_pow _ (by omega)
    exact (prime_X_sub_C (1 : ℂ)).not_isUnit (hsq' _ this)
  have h3 : minpoly ℂ M ∣ X - C 1 := hass.dvd.trans ((pow_dvd_pow _ hi1).trans (by rw [pow_one]))
  have h4 := aeval_eq_zero_of_dvd_aeval_eq_zero h3 (minpoly.aeval ℂ M)
  simpa [sub_eq_zero] using h4

end ArtinGaloisProofs.ArtinFamilyOperations
