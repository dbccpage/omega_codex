import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.Shirshov.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.ShirshovLemma

theorem stdIdentity {R : Type} [CommRing R] {N m : ℕ} (hm : N * N < m)
    (A : Fin m → Matrix (Fin N) (Fin N) R) :
    ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • (List.ofFn (A ∘ σ)).prod = 0 := by
  have h0 : MultilinearMap.alternatization
      (MultilinearMap.mkPiAlgebraFin R m (Matrix (Fin N) (Fin N) R)) = 0 := by
    refine Module.Basis.ext_alternating (Matrix.stdBasis R (Fin N) (Fin N)) fun v hv => ?_
    have := Fintype.card_le_of_injective v hv
    simp at this
    omega
  have h1 := DFunLike.congr_fun h0 A
  rw [MultilinearMap.alternatization_apply] at h1
  simpa [Function.comp_def] using h1

theorem trace_mem (r N : ℕ) : ∃ L : ℕ, ∀ {R : Type} [CommRing R]
    (y : Fin r → Matrix (Fin N) (Fin N) R) (w : List (Fin r)), (w.map y).prod.trace ∈
      Subring.closure {c | ∃ (v : List (Fin r)) (i : ℕ), v.length ≤ L ∧ i ≤ N ∧
        c = (v.map y).prod.charpolyRev.coeff i} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, fun y w => ?_⟩
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty]
    exact zero_mem _
  obtain ⟨L, hL⟩ := shirshov r N (N * N + 1)
  refine ⟨L, fun {R} _ y w => ?_⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim ((w.map y).prod.trace) 0]
    exact zero_mem _
  set S := Subring.closure {c : R | ∃ (v : List (Fin r)) (i : ℕ), v.length ≤ L ∧ i ≤ N ∧
        c = (v.map y).prod.charpolyRev.coeff i} with hS
  have hgen : ∀ (v : List (Fin r)) (i : ℕ), v.length ≤ L → i ≤ N →
      (v.map y).prod.charpolyRev.coeff i ∈ S :=
    fun v i h1 h2 => Subring.subset_closure ⟨v, i, h1, h2, rfl⟩
  suffices h : ∀ n, ∀ w : List (Fin r), w.length = n → (w.map y).prod.trace ∈ S from
    h _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    have : Finite {l : List (Fin r) // l.length = n} :=
      (List.finite_length_eq (Fin r) n).to_subtype
    suffices h : ∀ l : {l : List (Fin r) // l.length = n}, (l.1.map y).prod.trace ∈ S from
      fun w hw => h ⟨w, hw⟩
    refine fun l => wellFounded_lt.induction (C := fun l : {l : List (Fin r) // l.length = n} =>
      (l.1.map y).prod.trace ∈ S) l fun l ihl => ?_
    · obtain ⟨w, hw⟩ := l
      show (w.map y).prod.trace ∈ S
      by_cases hlt : w.length < L
      · have h1 := hgen w 1 hlt.le hN
        rw [Matrix.coeff_charpolyRev_eq_neg_trace] at h1
        simpa using neg_mem h1
      have hlt' : L ≤ (w.take L).length := by simp; omega
      rcases hL (w.take L) hlt' with ⟨u, hu, p, q, hpq⟩ | ⟨u, ⟨p, q, hpq⟩, hord⟩
      ·
        obtain ⟨post, hwq⟩ : ∃ post, w = p ++ (List.replicate N u).flatten ++ post :=
          ⟨q ++ w.drop L, by rw [← List.append_assoc, hpq, List.take_append_drop]⟩
        have hpw : ∀ k : ℕ, (((List.replicate k u).flatten).map y).prod = (u.map y).prod ^ k := by
          intro k
          simp [List.map_flatten, List.prod_flatten, List.map_replicate]
        have hul : u.length ≤ L := by
          have h1 : (List.replicate N u).flatten.length ≤ (w.take L).length := by
            rw [← hpq]
            simp
            omega
          have h2 : u.length ≤ N * u.length := Nat.le_mul_of_pos_left _ hN
          simp at h1
          omega
        set A := (u.map y).prod with hA
        have hCH : A ^ N = - ∑ i ∈ Finset.range N, A.charpoly.coeff i • A ^ i := by
          have h1 := A.aeval_self_charpoly
          rw [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin,
            Finset.sum_range_succ] at h1
          have hlead : A.charpoly.coeff N = 1 := by
            have h2 := A.charpoly_monic.coeff_natDegree
            rwa [A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h2
          rw [hlead, one_smul] at h1
          exact eq_neg_of_add_eq_zero_right h1
        have hco : ∀ i < N, A.charpoly.coeff i ∈ S := by
          intro i hi
          have h1 := hgen u (N - i) hul (by omega)
          rw [← hA, ← Matrix.reverse_charpoly, Polynomial.coeff_reverse,
            A.charpoly_natDegree_eq_dim, Fintype.card_fin,
            Polynomial.revAt_le (by omega : N - i ≤ N),
            show N - (N - i) = i by omega] at h1
          exact h1
        rw [hwq, List.map_append, List.map_append, List.prod_append, List.prod_append, hpw, hCH]
        simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
        refine neg_mem (sum_mem fun i hi => mul_mem (hco i (Finset.mem_range.1 hi)) ?_)
        rw [← hpw, ← List.prod_append, ← List.map_append, ← List.prod_append, ← List.map_append]
        refine ihn _ ?_ _ rfl
        rw [← hw, hwq]
        have : i * u.length < N * u.length :=
          Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hi) (List.length_pos_of_ne_nil hu)
        simp
        omega
      ·
        obtain ⟨post, hwq⟩ : ∃ post, w = p ++ (List.ofFn u).flatten ++ post :=
          ⟨q ++ w.drop L, by rw [← List.append_assoc, hpq, List.take_append_drop]⟩
        let f : Equiv.Perm (Fin (N * N + 1)) → List (Fin r) :=
          fun σ => p ++ (List.ofFn (u ∘ σ)).flatten ++ post
        have hf : ∀ σ, ((f σ).map y).prod =
            (p.map y).prod * (List.ofFn ((fun i => ((u i).map y).prod) ∘ σ)).prod *
              (post.map y).prod := by
          intro σ
          simp only [f, List.map_append, List.prod_append, List.map_flatten, List.prod_flatten,
            List.map_ofFn]
          rfl
        have hsum : ∑ σ : Equiv.Perm (Fin (N * N + 1)),
            Equiv.Perm.sign σ • ((f σ).map y).prod.trace = 0 := by
          have h1 := congrArg (fun M => ((p.map y).prod * M * (post.map y).prod).trace)
            (stdIdentity (Nat.lt_succ_self (N * N)) (fun i => ((u i).map y).prod))
          simp only [Finset.mul_sum, Finset.sum_mul, Units.smul_def, mul_smul_comm,
            smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, mul_zero, zero_mul,
            Matrix.trace_zero] at h1
          simpa only [hf, Units.smul_def] using h1
        have hone : w = f 1 := by simpa [f] using hwq
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin (N * N + 1)))),
          Equiv.Perm.sign_one, one_smul, ← hone] at hsum
        rw [eq_neg_of_add_eq_zero_left hsum]
        refine neg_mem (sum_mem fun σ hσ => ?_)
        have hperm : ((List.ofFn (u ∘ σ)).flatten).length = (List.ofFn u).flatten.length :=
          ((Equiv.Perm.ofFn_comp_perm σ u).flatten).length_eq
        have hflen : (f σ).length = n := by
          rw [← hw, hwq]
          simp only [f, List.length_append, hperm]
        rw [Units.smul_def]
        refine zsmul_mem ?_ _
        refine ihl ⟨f σ, hflen⟩ ?_
        show f σ < w
        rw [hwq]
        simp only [f, List.append_assoc]
        exact lt_append_left _ (lt_append_right hperm (hord σ (Finset.mem_erase.1 hσ).1) _ _)

end ArtinAllFieldsProofs.ShirshovLemma
