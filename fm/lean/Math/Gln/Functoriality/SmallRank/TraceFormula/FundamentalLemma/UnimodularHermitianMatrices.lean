import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.BinaryQuadraticForms
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.CyclicVectors
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.LieAlgebraForm
section
open Polynomial Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)] {N : ℕ}
theorem scalar_norm {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) (u : K) (hs : star u = u) (hu : ‖u‖ = 1) : ∃ s, star s * s = u := by
  have hsep : (rM (1 : Matrix (Fin 1) (Fin 1) K)).charpoly.Separable := by
    rw [residueMatrix_one, ← Matrix.diagonal_one, Matrix.charpoly_diagonal, Fin.prod_univ_one]
    exact separable_X_sub_C
  have hW : ‖(KrylovMatrix₃ (1 : Matrix (Fin 1) (Fin 1) K) (fun _ => 1)).det‖ = 1 := by
    simp [KrylovMatrix₃, Matrix.det_fin_one]
  set S : Matrix (Fin 1) (Fin 1) K := u • 1 with hS
  have iS : IsIntegralMatrix₁₁ S := IsIntegralMatrix₁₁.one.smul hu.le
  have Sh : Sᴴ = S := by rw [hS, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hs]
  have Sd : ‖S.det‖ = 1 := by simp [hS, Matrix.det_smul, hu]
  obtain ⟨w, -, -, w3, -⟩ := exists_commuting_hermitian_norm h (IsIntegralMatrix₁₁.one (n := Fin 1)) (by simp) (v := fun _ => 1) (by simp) hW hsep Sh iS Sd (by simp)
  refine ⟨w 0 0, ?_⟩
  have := congrFun (congrFun w3 0) 0
  simpa [Matrix.mul_apply, hS, Matrix.smul_apply] using this
theorem herm_diag {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) {a : ℕ} {G : Matrix (Fin a) (Fin a) K} (hG : Gᴴ = G) (iG : IsIntegralMatrix₁₁ G) (dG : ‖G.det‖ = 1) :
    ∃ A : Matrix (Fin a) (Fin a) K, IsIntegralMatrix₁₁ A ∧ ‖A.det‖ = 1 ∧ Aᴴ * A = G := by
  have iso := hf.out
  obtain ⟨τ, t1, t2⟩ := exists_tau h
  let H : (Fin a → K) → (Fin a → K) → K := fun x y => star x ⬝ᵥ G.mulVec y
  let Mg : AddSubgroup (Fin a → K) :=
    { carrier := {x | ∀ i, ‖x i‖ ≤ 1}
      add_mem' := fun hx hy i => (oK K).add_mem (hx i) (hy i)
      zero_mem' := fun i => by simp
      neg_mem' := fun hx i => by simpa using hx i }
  have hy : UnitaryTraceFormula.HermitianWeightedCorrespondence.OrthonormalBasisLattice.Hy H Mg := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z; simp only [H, Matrix.mulVec_add, dotProduct_add]
    · intro c x y; simp only [H, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    · intro x y
      show star (star x ⬝ᵥ G.mulVec y) = star y ⬝ᵥ G.mulVec x
      rw [Matrix.star_dotProduct y, Matrix.star_mulVec, hG, ← Matrix.dotProduct_mulVec]
    · intro c hc x hx i
      exact (oK K).mul_mem hc (hx i)
    · intro y
      constructor
      · intro hy x hx
        show ‖∑ i, star x i * G.mulVec y i‖ ≤ 1
        exact (oK K).sum_mem fun i _ => (oK K).mul_mem (by rw [Pi.star_apply, mem_integerRing_iff_norm_le_one₃, iso]; exact hx i) (mv iG hy i)
      · intro hd
        have h1 : ∀ i, ‖G.mulVec y i‖ ≤ 1 := by
          intro i
          have hx : (Pi.single i 1 : Fin a → K) ∈ Mg := by
            intro j
            by_cases e : j = i
            · subst e; simp
            · simp [Pi.single_eq_of_ne e]
          have := hd _ hx
          simpa [H] using this
        have h0 : G.det ≠ 0 := by intro e; simp [e] at dG
        have e : y = G⁻¹.mulVec (G.mulVec y) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0), Matrix.one_mulVec]
        rw [e]
        exact mv (iG.inv dG) h1
    · intro x hx
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      have hi' : x i ≠ 0 := hi
      refine ⟨(x i)⁻¹ * ϖ⁻¹, fun hm => ?_⟩
      have h1 := hm i
      have e : ((x i)⁻¹ * ϖ⁻¹) • x = ((x i)⁻¹ * ϖ⁻¹) • x := rfl
      have e2 : (((x i)⁻¹ * ϖ⁻¹) • x) i = ϖ⁻¹ := by
        rw [Pi.smul_apply, smul_eq_mul]; field_simp
      rw [e2, norm_inv] at h1
      have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
      have := (one_le_inv₀ hp).1 |> fun _ => (one_lt_inv₀ hp).2 h.lt
      linarith
  have hNS : ∀ u : K, star u = u → ‖u‖ = 1 → ∃ s, star s * s = u := scalar_norm h
  obtain ⟨φ, o1, o2⟩ := UnitaryTraceFormula.HermitianWeightedCorrespondence.OrthonormalBasisLattice.exists_isometry_of_selfDual h t1 t2 hNS hy
  have hd : Module.finrank K (Fin a → K) = a := Module.finrank_fin_fun K
  let A : Matrix (Fin a) (Fin a) K := fun i j => φ (Pi.single j 1) (Fin.cast hd.symm i)
  have hmem : ∀ j, (Pi.single j 1 : Fin a → K) ∈ Mg := by
    intro j i
    by_cases e : i = j
    · subst e; simp
    · simp [Pi.single_eq_of_ne e]
  have iA : IsIntegralMatrix₁₁ A := fun i j => (o2 _).1 (hmem j) _
  have hAG : Aᴴ * A = G := by
    ext i j
    have e1 := o1 (Pi.single i 1) (Pi.single j 1)
    have e2 : H (Pi.single i 1) (Pi.single j 1) = G i j := by simp [H]
    rw [e2] at e1
    rw [← e1, Matrix.mul_apply]
    show _ = ∑ l, star (φ (Pi.single i 1)) l * φ (Pi.single j 1) l
    refine Fintype.sum_equiv (finCongr hd.symm) _ _ fun k => ?_
    rfl
  refine ⟨A, iA, ?_, hAG⟩
  have e3 := congrArg (fun B => ‖Matrix.det B‖) hAG
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, iso, dG] at e3
  nlinarith [norm_nonneg A.det, iA.det]
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
section F
variable {F : Type} [Field F] {N : ℕ}
lemma comp_pow (P : F[X]) (hN : 0 < N) (j : Fin N) :
    ((comp N P) ^ (j : ℕ)).mulVec (Pi.single ⟨0, hN⟩ 1) = Pi.single j 1 := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero =>
    show ((comp N P) ^ 0).mulVec _ = _
    rw [pow_zero, Matrix.one_mulVec]
  | succ j ih =>
    have h1 := ih (by omega)
    rw [pow_succ', ← Matrix.mulVec_mulVec, h1]
    ext i
    rw [Matrix.mulVec_single_one]
    simp only [comp, Matrix.col_apply, Matrix.of_apply, if_pos hj]
    by_cases e : (i : ℕ) = j + 1
    · have : i = ⟨j + 1, hj⟩ := Fin.ext e
      simp [this]
    · have : i ≠ ⟨j + 1, hj⟩ := fun h => e (by rw [h])
      simp [e, Pi.single_eq_of_ne this]
lemma charpoly_companion₂ {P : F[X]} (hm : P.Monic) (hn : P.natDegree = N) : (comp N P).charpoly = P := by
  have hc := (comp N P).charpoly_monic
  have hcn : (comp N P).charpoly.natDegree = N := by
    have := (comp N P).charpoly_natDegree_eq_dim
    rwa [Fintype.card_fin] at this
  by_cases hN : N = 0
  · subst hN
    rw [hc.natDegree_eq_zero.1 hcn, hm.natDegree_eq_zero.1 hn]
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  set e : Fin N → F := Pi.single ⟨0, hN0⟩ 1 with he
  have hW : KrylovMatrix₃ (comp N P) e = 1 := by
    ext i j
    show ((comp N P ^ (j : ℕ)).mulVec e) i = _
    rw [comp_pow P hN0 j, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h, h]
  have hCC := mul_Wm_eq_Wm_mul_comp_charpoly (comp N P) e
  rw [hW, Matrix.mul_one, Matrix.one_mul] at hCC
  let l₀ : Fin N := ⟨N - 1, by omega⟩
  have hco : ∀ l : Fin N, P.coeff l = (comp N P).charpoly.coeff l := by
    intro l
    have := congrFun (congrFun hCC l) l₀
    have hnot : ¬ ((l₀ : ℕ) + 1 < N) := by simp [l₀]; omega
    simp only [comp, Matrix.of_apply, if_neg hnot] at this
    exact (neg_injective this)
  refine Polynomial.ext fun n => ?_
  by_cases h : n < N
  · exact (hco ⟨n, h⟩).symm
  · rcases (not_lt.1 h).eq_or_lt with e0 | e0
    · have a1 := hc.coeff_natDegree
      rw [hcn] at a1
      have a2 := hm.coeff_natDegree
      rw [hn] at a2
      rw [← e0, a1, a2]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
end F
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)] {N : ℕ}
lemma sr_coeff {P : K[X]} (hP : SR P) : star (P.coeff 0) * P.coeff 0 = 1 := by
  have := congrArg (fun Q => Q.coeff 0) hP.2.2
  simp only [coeff_map, coeff_C_mul, coeff_reverse] at this
  have e : revAt P.natDegree 0 = P.natDegree := by rw [revAt_le (Nat.zero_le _)]; simp
  rw [e, hP.1.coeff_natDegree, map_one] at this
  exact this.symm
lemma sr_rev {P : K[X]} (hP : SR P) : P.reverse = C (P.coeff 0) * P.map (starRingEnd K) := by
  have := congrArg (fun Q => Q.map (starRingEnd K)) hP.2.2
  simp only [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C] at this
  have e : (starRingEnd K).comp (starRingEnd K) = RingHom.id K := by ext x; simp
  rw [e, Polynomial.map_id] at this
  rw [this, starRingEnd_apply, star_star]
lemma charpoly_inv_eq_map_star [Infinite K] {M M' : Matrix (Fin N) (Fin N) K} (h : M * M' = 1) (hP : SR M.charpoly) :
    M'.charpoly = M.charpoly.map (starRingEnd K) := by
  set P := M.charpoly with hPd
  have hmP : P.Monic := M.charpoly_monic
  have hn : P.natDegree = N := by
    have := M.charpoly_natDegree_eq_dim
    rwa [Fintype.card_fin] at this
  have hM' : M' * M = 1 := mul_eq_one_comm.1 h
  have hev : ∀ t : K, t ≠ 0 → M'.charpoly.eval t = (M'.det * (-1) ^ N) * P.reverse.eval t := by
    intro t ht
    have e1 : M' - t • (1 : Matrix (Fin N) (Fin N) K) = (-t) • (M' * (M - t⁻¹ • (1 : Matrix (Fin N) (Fin N) K))) := by
      rw [Matrix.mul_sub, hM', Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul]
      simp [ht]
      abel
    have e2 := eval_cp' M' t
    rw [e1, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at e2
    have e3 := eval_cp' M t⁻¹
    rw [Fintype.card_fin] at e3
    have e4 : (M - t⁻¹ • (1 : Matrix (Fin N) (Fin N) K)).det = (-1) ^ N * P.eval t⁻¹ := by
      rw [← hPd] at e3
      rw [e3, ← mul_assoc, ← mul_pow]; simp
    have e5 : P.reverse.eval t = t ^ N * P.eval t⁻¹ := by
      haveI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
      have := eval₂_reverse_mul_pow (RingHom.id K) t⁻¹ P
      simp only [eval₂_id, invOf_eq_inv, inv_inv, hn] at this
      have hp : (t⁻¹) ^ N ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
      rw [← this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
    rw [e2, e4, e5, neg_pow t]
    have : ((-1 : K) ^ N) * ((-1) ^ N) = 1 := by rw [← mul_pow]; simp
    calc _ = ((-1 : K) ^ N * (-1) ^ N) * ((-1) ^ N * (t ^ N * (M'.det * P.eval t⁻¹))) := by ring
      _ = _ := by rw [this]; ring
  have e1 : M'.charpoly = C (M'.det * (-1) ^ N) * P.reverse := by
    refine eq_of_eval_ne 0 fun t ht => ?_
    rw [hev t ht, eval_mul, eval_C]
  rw [sr_rev hP, ← mul_assoc, ← C_mul] at e1
  set κ := M'.det * (-1) ^ N * P.coeff 0 with hκ
  have hm : (P.map (starRingEnd K)).Monic := hmP.map _
  have hmn : (P.map (starRingEnd K)).natDegree = N := by
    rw [natDegree_map, hn]
  have hn' : M'.charpoly.natDegree = N := by
    have := M'.charpoly_natDegree_eq_dim
    rwa [Fintype.card_fin] at this
  have : κ = 1 := by
    have e2 := congrArg (fun Q => Q.coeff N) e1
    simp only [coeff_C_mul] at e2
    have a1 := M'.charpoly_monic.coeff_natDegree
    have a2 := hm.coeff_natDegree
    rw [hn'] at a1
    rw [hmn] at a2
    rw [a1, a2] at e2
    simpa using e2.symm
  rw [this, C_1, one_mul] at e1
  exact e1
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)] {N : ℕ}
lemma tr_semi {L : Type} [Field L] {T A B : Matrix (Fin N) (Fin N) L} (hT : T.det ≠ 0) (h : SemiconjBy T A B) : A.trace = B.trace := by
  have e1 : T * A * T⁻¹ = B := by
    rw [h.eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hT), Matrix.mul_one]
  rw [← e1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hT), Matrix.one_mul]
lemma star_tr (A : Matrix (Fin N) (Fin N) K) : star A.trace = (A.map (starRingEnd K)).trace := by
  rw [Matrix.trace, Matrix.trace, ← starRingEnd_apply, map_sum]
  rfl
lemma Gm_herm {C C' : Matrix (Fin N) (Fin N) K} (h : C * C' = 1) (hs : C'.charpoly.Separable)
    (hc : (C.map (starRingEnd K)).charpoly = C'.charpoly) : (MixedTraceGramMatrix C C')ᴴ = MixedTraceGramMatrix C C' := by
  set σ := starRingEnd K with hσ
  set M₁ := C.map σ with hM₁
  set M₁' := C'.map σ with hM₁'
  have mm : M₁ * M₁' = 1 := by
    have := congrArg σ.mapMatrix h
    rw [map_mul, map_one] at this
    exact this
  obtain ⟨v₁, hv₁⟩ := exists_cyclic (M := M₁) (by rw [hc]; exact hs)
  obtain ⟨v₂, hv₂⟩ := exists_cyclic (M := C') hs
  set T := KrylovMatrix₃ C' v₂ * (KrylovMatrix₃ M₁ v₁)⁻¹ with hT
  have hI : C' * T = T * M₁ := sim hc hv₁
  have hTd : T.det ≠ 0 := by
    rw [hT, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero hv₂ (inv_ne_zero hv₁)
  have s1 : SemiconjBy T M₁ C' := hI.symm
  have s2 : SemiconjBy T M₁' C := by
    show T * M₁' = C * T
    calc T * M₁' = (C * C') * T * M₁' := by rw [h, Matrix.one_mul]
      _ = C * (C' * T) * M₁' := by simp only [Matrix.mul_assoc]
      _ = C * T * (M₁ * M₁') := by rw [hI]; simp only [Matrix.mul_assoc]
      _ = C * T := by rw [mm, Matrix.mul_one]
  ext i j
  show star ((C' ^ (j : ℕ) * C ^ (i : ℕ)).trace) = (C' ^ (i : ℕ) * C ^ (j : ℕ)).trace
  have e1 : (C' ^ (j : ℕ) * C ^ (i : ℕ)).map σ = M₁' ^ (j : ℕ) * M₁ ^ (i : ℕ) := by
    have := map_mul σ.mapMatrix (C' ^ (j : ℕ)) (C ^ (i : ℕ))
    rw [map_pow, map_pow] at this
    exact this
  rw [star_tr, e1, tr_semi hTd ((s2.pow_right j).mul_right (s1.pow_right i)), Matrix.trace_mul_comm]
lemma comp_star (P : K[X]) (k i : Fin N) : comp N (P.map (starRingEnd K)) k i = star (comp N P k i) := by
  simp only [comp, Matrix.of_apply]
  split_ifs <;> simp [coeff_map, starRingEnd_apply]
lemma Gm_inv {P : K[X]} (hm : P.Monic) (hn : P.natDegree = N) {C' : Matrix (Fin N) (Fin N) K}
    (h' : C' * comp N P = 1) (hc' : C'.charpoly = P.map (starRingEnd K)) :
    (comp N P)ᴴ * MixedTraceGramMatrix (comp N P) C' * comp N P = MixedTraceGramMatrix (comp N P) C' := by
  set C := comp N P with hC
  have cp : C.charpoly = P := charpoly_companion₂ hm hn
  have aC : aeval C P = 0 := by rw [← cp]; exact Matrix.aeval_self_charpoly C
  have aC' : aeval C' (P.map (starRingEnd K)) = 0 := by rw [← hc']; exact Matrix.aeval_self_charpoly C'
  ext i j
  have hV := pow_succ_eq_sum_companion hm hn aC j
  have hU := pow_succ_eq_sum_companion (hm.map (starRingEnd K)) (by rw [natDegree_map, hn]) aC' i
  simp only [comp_star, ← hC] at hU
  rw [← hC] at hV
  have e1 : (C' ^ ((i : ℕ) + 1) * C ^ ((j : ℕ) + 1)).trace = (C' ^ (i : ℕ) * C ^ (j : ℕ)).trace := by
    rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc C', h', Matrix.one_mul]
  show _ = (C' ^ (i : ℕ) * C ^ (j : ℕ)).trace
  rw [← e1, hU, hV, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  show star (C k i) * (C' ^ (k : ℕ) * C ^ (l : ℕ)).trace * C l j = _
  ring
theorem exists_g {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) {P : K[X]} (hP : SR P) (hn : P.natDegree = N) (hI : IsIntegralPolynomial P) (hsep : P.Separable)
    (hres : ‖P.resultant (derivative P) N (N - 1)‖ = 1) : ∃ g : GL (Fin N) K, g ∈ IntegralUnitaryGroup₂ K N ∧ g.val.charpoly = P := by
  have iso := hf.out
  haveI : CharZero K := h.ch
  have hm := hP.1
  set C := comp N P with hC
  have cp : C.charpoly = P := charpoly_companion₂ hm hn
  have iC : IsIntegralMatrix₁₁ C := by
    intro i j
    simp only [hC, comp, Matrix.of_apply]
    split_ifs
    · simp
    · simp
    · simpa using hI i
  have p0 : ‖P.coeff 0‖ = 1 := by
    have := congrArg norm (sr_coeff hP)
    rw [norm_mul, iso, norm_one] at this
    nlinarith [norm_nonneg (P.coeff 0)]
  have dC : ‖C.det‖ = 1 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, cp, norm_mul, p0]; simp
  have dC0 : C.det ≠ 0 := by intro e; simp [e] at dC
  set C' := C⁻¹ with hC'
  have iC' : IsIntegralMatrix₁₁ C' := iC.inv dC
  have m1 : C * C' = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dC0)
  have m2 : C' * C = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dC0)
  have c' : C'.charpoly = P.map (starRingEnd K) := by
    have := charpoly_inv_eq_map_star m1 (by rw [cp]; exact hP)
    rwa [cp] at this
  obtain ⟨-, g2, g3⟩ := gram_data m1 (by rw [cp]; exact hsep)
  rw [cp] at g2
  have iG : IsIntegralMatrix₁₁ (MixedTraceGramMatrix C C') := fun i j => IsIntegralMatrix₁₁.trace ((iC'.pow _).mul (iC.pow _))
  have hGh : (MixedTraceGramMatrix C C')ᴴ = MixedTraceGramMatrix C C' :=
    Gm_herm m1 (by rw [c']; exact hsep.map) (by rw [c', Matrix.charpoly_map, cp])
  have dG : ‖(MixedTraceGramMatrix C C').det‖ = 1 := by
    have e1 := congrArg norm (g3.trans g2.symm)
    simp only [norm_mul, norm_pow, dC, hres, one_pow, mul_one] at e1
    have := norm_nonneg (MixedTraceGramMatrix C C').det
    nlinarith
  obtain ⟨A, iA, dA, hA⟩ := herm_diag h hGh iG dG
  have hinv := Gm_inv hm hn m2 c'
  rw [← hC] at hinv
  have dA0 : A.det ≠ 0 := by intro e; simp [e] at dA
  set Ai := A⁻¹ with hAi
  have a1 : A * Ai = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dA0)
  have a2 : Ai * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dA0)
  have a3 : Aiᴴ * Aᴴ = 1 := by rw [← Matrix.conjTranspose_mul, a1, Matrix.conjTranspose_one]
  set g := A * C * Ai with hg
  have ig : IsIntegralMatrix₁₁ g := (iA.mul iC).mul (iA.inv dA)
  have ug : gᴴ * g = 1 := by
    rw [hg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc _ = Aiᴴ * (Cᴴ * (Aᴴ * A) * C) * Ai := by simp only [Matrix.mul_assoc]
      _ = Aiᴴ * (Aᴴ * A) * Ai := by rw [hA, hinv]
      _ = (Aiᴴ * Aᴴ) * (A * Ai) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [a3, a1, Matrix.mul_one]
  refine ⟨glOf ug, (mem_integralUnitaryGroup_iff iso).2 ⟨ug, ig⟩, ?_⟩
  show g.charpoly = P
  rw [hg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, a2, Matrix.one_mul, cp]
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)] {N : ℕ}
lemma sep_of_res {P : K[X]} (hm : P.Monic) (hn : P.natDegree = N) (hres : ‖P.resultant (derivative P) N (N - 1)‖ = 1) : P.Separable := by
  by_cases hN : N = 0
  · subst hN
    rw [hm.natDegree_eq_zero.1 hn]; exact separable_one
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) (m := N) (n := N - 1) hn.le
    ((natDegree_derivative_le P).trans (by omega)) (Or.inl hN)
  set r := P.resultant (derivative P) N (N - 1) with hr
  have r0 : r ≠ 0 := by intro e0; simp [e0] at hres
  rw [separable_def]
  refine ⟨C r⁻¹ * p, C r⁻¹ * q, ?_⟩
  calc C r⁻¹ * p * P + C r⁻¹ * q * derivative P = C r⁻¹ * (P * p + derivative P * q) := by ring
    _ = 1 := by rw [e, ← C_mul, inv_mul_cancel₀ r0, C_1]
lemma sep_res {γ : Matrix (Fin N) (Fin N) K} (hγ : IsIntegralMatrix₁₁ γ) {P : K[X]} (hc : γ.charpoly = P) (hn : P.natDegree = N)
    (hres : ‖P.resultant (derivative P) N (N - 1)‖ = 1) : (rM γ).charpoly.Separable := by
  by_cases hN : N = 0
  · subst hN
    have h1 := (rM γ).charpoly_monic
    have h2 := (rM γ).charpoly_natDegree_eq_dim
    rw [h1.natDegree_eq_zero.1 (by simpa using h2)]; exact separable_one
  set γ₀ := lift hγ with hγ₀
  set P₀ := γ₀.charpoly with hP₀
  have e1 : P₀.map (oK K).subtype = P := by
    rw [hP₀, ← Matrix.charpoly_map, hγ₀]
    rw [show (lift hγ).map (oK K).subtype = γ from lift_map hγ, hc]
  have e2 : (rM γ).charpoly = P₀.map red := by
    rw [rM_eq_map_lift hγ, Matrix.charpoly_map]
  have hm₀ : P₀.Monic := γ₀.charpoly_monic
  have hn₀ : P₀.natDegree = N := by
    have := γ₀.charpoly_natDegree_eq_dim
    rwa [Fintype.card_fin] at this
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant P₀ (derivative P₀) (m := N) (n := N - 1) hn₀.le
    ((natDegree_derivative_le P₀).trans (by omega)) (Or.inl hN)
  set r := P₀.resultant (derivative P₀) N (N - 1) with hr
  have e3 : (r : K) = P.resultant (derivative P) N (N - 1) := by
    rw [← e1, derivative_map, resultant_map_map]; rfl
  have r1 : red r ≠ 0 := by
    intro e0
    have := red_zero.1 e0
    rw [e3, hres] at this
    exact lt_irrefl _ this
  rw [e2, separable_def]
  have e4 := congrArg (Polynomial.map red) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, derivative_map] at e4
  refine ⟨C (red r)⁻¹ * p.map red, C (red r)⁻¹ * q.map red, ?_⟩
  calc C (red r)⁻¹ * p.map red * P₀.map red + C (red r)⁻¹ * q.map red * derivative (P₀.map red) =
        C (red r)⁻¹ * (P₀.map red * p.map red + derivative (P₀.map red) * q.map red) := by ring
    _ = 1 := by rw [derivative_map, e4, ← C_mul, inv_mul_cancel₀ r1, C_1]
lemma residueMap_mulVec {A : Matrix (Fin N) (Fin N) K} (ha : IsIntegralMatrix₁₁ A) {v : Fin N → K} (hv : ∀ i, ‖v i‖ ≤ 1) (i : Fin N) :
    rd ((A.mulVec v) i) = ((rM A).mulVec (fun j => rd (v j))) i := by
  let B : Matrix (Fin N) Unit K := fun j _ => v j
  have iB : IsIntegralMatrix₁₁ B := fun j _ => hv j
  have := congrFun (congrFun (residueMatrix_mul ha iB) i) ()
  exact this
lemma cyc_unit {γ : Matrix (Fin N) (Fin N) K} (hγ : IsIntegralMatrix₁₁ γ) (hs : (rM γ).charpoly.Separable) :
    ∃ v : Fin N → K, (∀ i, ‖v i‖ ≤ 1) ∧ ‖(KrylovMatrix₃ γ v).det‖ = 1 := by
  obtain ⟨w, hw⟩ := exists_cyclic hs
  choose x hx using fun i => red_surj (w i)
  refine ⟨fun i => (x i : K), fun i => (x i).2, ?_⟩
  have hv : ∀ i, ‖(x i : K)‖ ≤ 1 := fun i => (x i).2
  rw [det_unit (hγ.IsIntegralMatrix_krylovMatrix hv)]
  have : rM (KrylovMatrix₃ γ fun i => (x i : K)) = KrylovMatrix₃ (rM γ) w := by
    ext i j
    show rd (((γ ^ (j : ℕ)).mulVec fun i => (x i : K)) i) = ((rM γ ^ (j : ℕ)).mulVec w) i
    rw [residueMap_mulVec (hγ.pow _) hv, rM_map_pow hγ]
    congr 2
    ext l
    rw [residueMap_coe₃, hx]
  rw [this]; exact hw
theorem uniq {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) {γ γ' : Matrix (Fin N) (Fin N) K} (i1 : IsIntegralMatrix₁₁ γ) (u1 : γᴴ * γ = 1) (i2 : IsIntegralMatrix₁₁ γ') (u2 : γ'ᴴ * γ' = 1)
    (hc : γ.charpoly = γ'.charpoly) (s1 : (rM γ).charpoly.Separable) (s2 : (rM γ').charpoly.Separable) :
    ∃ k ∈ IntegralUnitaryGroup₂ K N, k.val * γ * (k⁻¹ : GL (Fin N) K).val = γ' := by
  have iso := hf.out
  obtain ⟨v, v1, v2⟩ := cyc_unit i1 s1
  obtain ⟨v', v1', v2'⟩ := cyc_unit i2 s2
  have hW0 : (KrylovMatrix₃ γ v).det ≠ 0 := by intro e; simp [e] at v2
  set T := KrylovMatrix₃ γ' v' * (KrylovMatrix₃ γ v)⁻¹ with hT
  have iT : IsIntegralMatrix₁₁ T := (i2.IsIntegralMatrix_krylovMatrix v1').mul ((i1.IsIntegralMatrix_krylovMatrix v1).inv v2)
  have dT : ‖T.det‖ = 1 := by
    rw [hT, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_mul, norm_inv, v2, v2']; simp
  have hI : γ' * T = T * γ := sim hc hW0
  have iTh : IsIntegralMatrix₁₁ Tᴴ := IsIntegralMatrix₁₁.ct iso iT
  have hSh : (Tᴴ * T)ᴴ = Tᴴ * T := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have dS : ‖(Tᴴ * T).det‖ = 1 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, iso, dT]; simp
  obtain ⟨u, iu, du, e1, e2⟩ := exists_commuting_hermitian_norm h i1 u1 v1 v2 s1 hSh (iTh.mul iT) dS (S_comm u1 u2 hI)
  exact conj_of_T u1 u2 iT dT hI iu du e1 e2
lemma eq_sum_trace_smul_pow_of_commute {M t : Matrix (Fin N) (Fin N) K} {v : Fin N → K} (hv : (KrylovMatrix₃ M v).det ≠ 0) (hc : t * M = M * t) (hd : (TraceHankelMatrix M).det ≠ 0) :
    t = ∑ j : Fin N, ((TraceHankelMatrix M)⁻¹.mulVec (fun i : Fin N => (M ^ (i : ℕ) * t).trace)) j • M ^ (j : ℕ) := by
  have e1 := comm_poly hv hc
  set c := (KrylovMatrix₃ M v)⁻¹.mulVec (t.mulVec v) with hcd
  have e2 : (TraceHankelMatrix M).mulVec c = fun i : Fin N => (M ^ (i : ℕ) * t).trace := by
    ext i
    have : (M ^ (i : ℕ) * t).trace = ∑ j : Fin N, c j * (M ^ ((i : ℕ) + j)).trace := by
      conv_lhs => rw [e1]
      rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← pow_add]
    rw [this]
    show ∑ j : Fin N, (M ^ ((i : ℕ) + j)).trace * c j = _
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e3 : (TraceHankelMatrix M)⁻¹.mulVec (fun i : Fin N => (M ^ (i : ℕ) * t).trace) = c := by
    rw [← e2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]
  rw [e3]; exact e1
theorem T0_le {γ : GL (Fin N) K} (i1 : IsIntegralMatrix₁₁ γ.val) (u1 : γ.valᴴ * γ.val = 1) {P : K[X]} (hc : γ.val.charpoly = P)
    (hn : P.natDegree = N) (hres : ‖P.resultant (derivative P) N (N - 1)‖ = 1) : T0 γ ≤ IntegralUnitaryGroup₂ K N := by
  have iso := hf.out
  have hs : P.Separable := sep_of_res (hc ▸ γ.val.charpoly_monic) hn hres
  have s1 := sep_res i1 hc hn hres
  obtain ⟨v, v1, v2⟩ := cyc_unit i1 s1
  have hW0 : (KrylovMatrix₃ γ.val v).det ≠ 0 := by intro e; simp [e] at v2
  obtain ⟨g1, g2, -⟩ := gram_data (right_unit u1) (by rw [hc]; exact hs)
  rw [hc] at g2
  have dH : ‖(TraceHankelMatrix γ.val).det‖ = 1 := by
    have e1 := congrArg norm g2
    simp only [norm_pow, hres, one_pow] at e1
    have := norm_nonneg (TraceHankelMatrix γ.val).det
    nlinarith
  have iH : IsIntegralMatrix₁₁ (TraceHankelMatrix γ.val) := fun i j => IsIntegralMatrix₁₁.trace (i1.pow _)
  intro t ht
  rw [T0_eq, mem_hermitianCompactCentraliser_iff_of_cyclic γ.val hW0] at ht
  obtain ⟨t1, t2, t3⟩ := ht
  refine (mem_integralUnitaryGroup_iff iso).2 ⟨t1, ?_⟩
  have e := eq_sum_trace_smul_pow_of_commute hW0 t2 g1
  rw [e]
  have hb : ∀ i : Fin N, ‖(γ.val ^ (i : ℕ) * t.val).trace‖ ≤ 1 := by
    intro i
    have hcm : γ.val ^ (i : ℕ) * t.val = t.val * γ.val ^ (i : ℕ) :=
      ((show Commute t.val γ.val from t2).pow_right _).symm.eq
    exact (IsIntegralMatrixRoot.mul hcm (IsIntegralMatrixRoot.of_IM (i1.pow _)) (IsIntegralMatrixRoot.isIntegralMatrixRoot_of_charpoly t3)).trace
  have hcI := mv (iH.inv dH) hb
  intro a b
  rw [Matrix.sum_apply]
  exact (oK K).sum_mem fun j _ => (oK K).mul_mem (hcI j) ((i1.pow _) a b)
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)] {N : ℕ}
lemma adj {γ : Matrix (Fin N) (Fin N) K} (hU : γᴴ * γ = 1) {B : K[X]} (hB : SR B) :
    (aeval γ B)ᴴ = star (B.coeff 0) • (aeval γ B * (γᴴ) ^ B.natDegree) := by
  set b := B.natDegree with hb
  set g' := γᴴ with hg'
  have hU' : γ * g' = 1 := right_unit hU
  have cm : Commute γ g' := (show γ * g' = g' * γ by rw [hU', hU])
  have hrel : ∀ j, j ≤ b → star (B.coeff (b - j)) = star (B.coeff 0) * B.coeff j := by
    intro j hj
    have := congrArg (fun P => P.coeff j) hB.2.2
    simp only [coeff_map, coeff_C_mul, coeff_reverse] at this
    rw [revAt_le hj] at this
    exact this
  rw [aeval_eq_sum_range, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have e1 : b + 1 - 1 - l = b - l := by omega
  rw [e1, Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, ← hg', hrel l hl', Matrix.smul_mul, smul_smul]
  congr 1
  have e2 : b = l + (b - l) := by omega
  conv_rhs => rw [e2, pow_add, ← Matrix.mul_assoc, ← cm.mul_pow, hU', one_pow, Matrix.one_mul]
lemma res_AB {γ : Matrix (Fin N) (Fin N) K} (hγ : IsIntegralMatrix₁₁ γ) {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (hc : γ.charpoly = A * B)
    (iA : IsIntegralPolynomial A) (iB : IsIntegralPolynomial B) (hs : (rM γ).charpoly.Separable) : ‖A.resultant B A.natDegree B.natDegree‖ = 1 := by
  obtain ⟨A₀, a1, a2⟩ := exists_monic_lift_of_integral hA iA
  obtain ⟨B₀, b1, b2⟩ := exists_monic_lift_of_integral hB iB
  have hinj : Function.Injective (oK K).subtype := Subtype.val_injective
  have e0 : (lift hγ).charpoly = A₀ * B₀ := by
    apply Polynomial.map_injective _ hinj
    rw [← Matrix.charpoly_map, Polynomial.map_mul, a1, b1, ← hc]
    rw [show (lift hγ).map (oK K).subtype = γ from lift_map hγ]
  have e1 : (rM γ).charpoly = A₀.map red * B₀.map red := by
    rw [rM_eq_map_lift hγ, Matrix.charpoly_map, e0, Polynomial.map_mul]
  rw [e1] at hs
  have hcop : IsCoprime (A₀.map red) (B₀.map red) := hs.isCoprime
  have na : A.natDegree = A₀.natDegree := by rw [← a1]; exact a2.natDegree_map _
  have nb : B.natDegree = B₀.natDegree := by rw [← b1]; exact b2.natDegree_map _
  have ma : (A₀.map red).natDegree = A₀.natDegree := a2.natDegree_map _
  have mb : (B₀.map red).natDegree = B₀.natDegree := b2.natDegree_map _
  set r := A₀.resultant B₀ A₀.natDegree B₀.natDegree with hr
  have e2 : A.resultant B A.natDegree B.natDegree = (r : K) := by
    rw [na, nb, ← a1, ← b1, resultant_map_map]; rfl
  have e3 : red r ≠ 0 := by
    have := resultant_eq_zero_iff (f := A₀.map red) (g := B₀.map red)
    intro e0'
    have h0 : (A₀.map red).resultant (B₀.map red) = 0 := by
      show (A₀.map red).resultant (B₀.map red) (A₀.map red).natDegree (B₀.map red).natDegree = 0
      rw [ma, mb, resultant_map_map, ← hr, e0']
    exact (this.1 h0).2 hcop
  rw [e2]
  have := (residueMap_ne_zero_iff₃ r.2).1 (by rw [residueMap_coe₃]; exact e3)
  exact this
lemma sylvester_castAdd_eq_coeff {a b : ℕ} {A B : K[X]} (hB : B.natDegree = b) (j : Fin a) (k : Fin (a + b)) :
    (sylvester A B a b) k (Fin.castAdd b j) = (X ^ (j : ℕ) * B).coeff k := by
  rw [sylvester, Matrix.of_apply, Fin.addCases_left, coeff_X_pow_mul']
  by_cases h1 : (j : ℕ) ≤ k
  · rw [if_pos h1]
    by_cases h2 : (k : ℕ) ≤ j + b
    · rw [if_pos (Set.mem_Icc.2 ⟨h1, h2⟩)]
    · rw [if_neg (fun h => h2 (Set.mem_Icc.1 h).2), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [if_neg h1, if_neg (fun h => h1 (Set.mem_Icc.1 h).1)]
lemma sylvester_natAdd {a b : ℕ} {A B : K[X]} (hA : A.natDegree = a) (j : Fin b) (k : Fin (a + b)) :
    (sylvester A B a b) k (Fin.natAdd a j) = (X ^ (j : ℕ) * A).coeff k := by
  rw [sylvester, Matrix.of_apply, Fin.addCases_right, coeff_X_pow_mul']
  by_cases h1 : (j : ℕ) ≤ k
  · rw [if_pos h1]
    by_cases h2 : (k : ℕ) ≤ j + a
    · rw [if_pos (Set.mem_Icc.2 ⟨h1, h2⟩)]
    · rw [if_neg (fun h => h2 (Set.mem_Icc.1 h).2), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [if_neg h1, if_neg (fun h => h1 (Set.mem_Icc.1 h).1)]
lemma W_poly {M : Matrix (Fin N) (Fin N) K} (v : Fin N → K) {R : K[X]} (hR : R.natDegree < N) :
    (KrylovMatrix₃ M v).mulVec (fun k : Fin N => R.coeff k) = (aeval M R).mulVec v := by
  rw [Wm_mulVec_eq_sum_smul_pow_mulVec, aeval_eq_sum_range' hR, ← Fin.sum_univ_eq_sum_range (fun i => R.coeff i • M ^ i) N]
lemma orth {γ : Matrix (Fin N) (Fin N) K} (hU : γᴴ * γ = 1) {A B : K[X]} (hB : SR B) (hc : γ.charpoly = A * B) (i j : ℕ) :
    (aeval γ (X ^ i * B))ᴴ * aeval γ (X ^ j * A) = 0 := by
  set g' := γᴴ with hg'
  have hU' : γ * g' = 1 := right_unit hU
  set Bm := aeval γ B with hBm
  set Am := aeval γ A with hAm
  have zero : Bm * Am = 0 := by
    rw [hBm, hAm, ← map_mul, mul_comm, ← hc]; exact Matrix.aeval_self_charpoly γ
  have c1 : Commute Am γ := aeval_comm γ A
  have c2 : Commute Am g' := (show Commute g' Am from comm_of_inv hU' c1.symm.eq).symm
  have e1 : aeval γ (X ^ i * B) = γ ^ i * Bm := by rw [map_mul, map_pow, aeval_X]
  have e2 : aeval γ (X ^ j * A) = γ ^ j * Am := by rw [map_mul, map_pow, aeval_X]
  rw [e1, e2, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, adj hU hB, ← hg', ← hBm, Matrix.smul_mul]
  have : Bm * g' ^ B.natDegree * g' ^ i * (γ ^ j * Am) = (Bm * Am) * (g' ^ B.natDegree * g' ^ i * γ ^ j) := by
    have c3 : Commute Am (g' ^ B.natDegree * g' ^ i * γ ^ j) := ((c2.pow_right _).mul_right (c2.pow_right _)).mul_right (c1.pow_right _)
    calc _ = Bm * ((g' ^ B.natDegree * g' ^ i * γ ^ j) * Am) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← c3.eq]; simp only [Matrix.mul_assoc]
  rw [Matrix.smul_mul, this, zero, Matrix.zero_mul, smul_zero]
theorem kap_one {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) {a b : ℕ} {A B : K[X]} (ha : A.natDegree = a) (hb : B.natDegree = b)
    {γ : Matrix (Fin (a + b)) (Fin (a + b)) K}
    (iγ : IsIntegralMatrix₁₁ γ) (uγ : γᴴ * γ = 1) (sA : SR A) (sB : SR B) (hc : γ.charpoly = A * B) (hs : (rM γ).charpoly.Separable) :
    HasOrthonormalKernelFrame a (aeval γ A) := by
  have iso := hf.out
  have hIP : IsIntegralPolynomial (A * B) := by rw [← hc]; exact iγ.charpoly
  obtain ⟨iA, iB⟩ := IsIntegralPolynomial.of_mul sA.1 sB.1 hIP
  have hres := res_AB iγ sA.1 sB.1 hc iA iB hs
  rw [ha, hb] at hres
  obtain ⟨v, v1, v2⟩ := cyc_unit iγ hs
  set W := KrylovMatrix₃ γ v with hW
  set Y := W * sylvester A B a b with hY
  have dY : ‖Y.det‖ = 1 := by
    rw [hY, Matrix.det_mul, norm_mul, v2, one_mul]; exact hres
  let Ma : Matrix (Fin (a + b)) (Fin a) K := Matrix.of fun r i => ((aeval γ (X ^ (i : ℕ) * B)).mulVec v) r
  let Mb : Matrix (Fin (a + b)) (Fin b) K := Matrix.of fun r j => ((aeval γ (X ^ (j : ℕ) * A)).mulVec v) r
  have ipx : ∀ (n : ℕ) (R : K[X]), IsIntegralPolynomial R → IsIntegralPolynomial (X ^ n * R) := by
    intro n R hR
    refine IsIntegralPolynomial.mul (fun k => ?_) hR
    rw [coeff_X_pow]; split_ifs <;> simp
  have iMa : IsIntegralMatrix₁₁ Ma := fun r i => mv ((ipx _ _ iB).aeval iγ) v1 r
  have iMb : IsIntegralMatrix₁₁ Mb := fun r j => mv ((ipx _ _ iA).aeval iγ) v1 r
  have dgB : ∀ i : Fin a, (X ^ (i : ℕ) * B : K[X]).natDegree < a + b := by
    intro i
    rw [(monic_X_pow _).natDegree_mul sB.1, natDegree_X_pow, hb]
    have := i.2; omega
  have dgA : ∀ j : Fin b, (X ^ (j : ℕ) * A : K[X]).natDegree < a + b := by
    intro j
    rw [(monic_X_pow _).natDegree_mul sA.1, natDegree_X_pow, ha]
    have := j.2; omega
  have hY' : Y.submatrix id finSumFinEquiv = Matrix.fromCols Ma Mb := by
    ext r (i | j)
    · simp only [Matrix.submatrix_apply, id, finSumFinEquiv_apply_left, Matrix.fromCols_apply_inl]
      show (W.mulVec fun k => sylvester A B a b k (Fin.castAdd b i)) r = _
      have e : (fun k => sylvester A B a b k (Fin.castAdd b i)) = fun k : Fin (a + b) => (X ^ (i : ℕ) * B).coeff k :=
        funext (sylvester_castAdd_eq_coeff hb i)
      rw [e, hW, W_poly v (dgB i)]
      rfl
    · simp only [Matrix.submatrix_apply, id, finSumFinEquiv_apply_right, Matrix.fromCols_apply_inr]
      show (W.mulVec fun k => sylvester A B a b k (Fin.natAdd a j)) r = _
      have e : (fun k => sylvester A B a b k (Fin.natAdd a j)) = fun k : Fin (a + b) => (X ^ (j : ℕ) * A).coeff k :=
        funext (sylvester_natAdd ha j)
      rw [e, hW, W_poly v (dgA j)]
      rfl
  have ort : Maᴴ * Mb = 0 := by
    ext i j
    show star ((aeval γ (X ^ (i : ℕ) * B)).mulVec v) ⬝ᵥ (aeval γ (X ^ (j : ℕ) * A)).mulVec v = 0
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, orth uγ sB hc]
    simp
  have ort' : Mbᴴ * Ma = 0 := by
    have := congrArg Matrix.conjTranspose ort
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have hgram : (Y.submatrix id finSumFinEquiv)ᴴ * Y.submatrix id finSumFinEquiv = Matrix.fromBlocks (Maᴴ * Ma) 0 0 (Mbᴴ * Mb) := by
    rw [hY', Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols, ort, ort']
  have hdet : ‖(Maᴴ * Ma).det‖ * ‖(Mbᴴ * Mb).det‖ = 1 := by
    have e1 : (Y.submatrix id finSumFinEquiv)ᴴ * Y.submatrix id finSumFinEquiv = (Yᴴ * Y).submatrix finSumFinEquiv finSumFinEquiv := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
      rfl
    have e2 := congrArg Matrix.det hgram
    rw [e1, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul, Matrix.det_conjTranspose] at e2
    have e3 := congrArg norm e2
    rw [norm_mul, norm_mul, iso, dY, one_mul] at e3
    exact e3.symm
  have iGa : IsIntegralMatrix₁₁ (Maᴴ * Ma) := (IsIntegralMatrix₁₁.ct iso iMa).mul iMa
  have iGb : IsIntegralMatrix₁₁ (Mbᴴ * Mb) := (IsIntegralMatrix₁₁.ct iso iMb).mul iMb
  have dGa : ‖(Maᴴ * Ma).det‖ = 1 := by
    have l1 := iGa.det
    have l2 := iGb.det
    nlinarith [norm_nonneg (Maᴴ * Ma).det, norm_nonneg (Mbᴴ * Mb).det]
  obtain ⟨A₁, i₁, d₁, e₁⟩ := herm_diag h (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]) iGa dGa
  have d0 : A₁.det ≠ 0 := by intro e; simp [e] at d₁
  set Ai := A₁⁻¹ with hAi
  have a1 : A₁ * Ai = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 d0)
  have a3 : Aiᴴ * A₁ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, a1, Matrix.conjTranspose_one]
  refine ⟨Ma * Ai, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc _ = Aiᴴ * (Maᴴ * Ma) * Ai := by simp only [Matrix.mul_assoc]
      _ = (Aiᴴ * A₁ᴴ) * (A₁ * Ai) := by rw [← e₁]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [a3, a1, Matrix.mul_one]
  · have z : aeval γ A * Ma = 0 := by
      ext r i
      show ((aeval γ A).mulVec ((aeval γ (X ^ (i : ℕ) * B)).mulVec v)) r = 0
      rw [Matrix.mulVec_mulVec, ← map_mul]
      have : A * (X ^ (i : ℕ) * B) = (A * B) * X ^ (i : ℕ) := by ring
      rw [this, map_mul, ← hc, Matrix.aeval_self_charpoly, Matrix.zero_mul, Matrix.zero_mulVec]
      rfl
    rw [← Matrix.mul_assoc, z, Matrix.zero_mul]
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula
open CayleyTransform
theorem cay : CayleyReduction := by
  intro hL K _ _ q ϖ h a b A B m hab sA sB da db hsep hres
  haveI := h.ultra
  haveI := h.ch
  have iso := h.iso
  have mA := sA.1
  have mB := sB.1
  by_cases hI : IsIntegralPolynomial (A * B)
  · have iA := (IsIntegralPolynomial.of_mul mA mB hI).1
    have iB := (IsIntegralPolynomial.of_mul mA mB hI).2
    have hdeg : (A * B).natDegree = a + b := by rw [mA.natDegree_mul mB, da, db]
    obtain ⟨ξ, x1, x2⟩ := exists_xi h (mA.mul mB) hI (by rw [hdeg]; exact hab)
    obtain ⟨ω, w1, w2⟩ := h.unr
    have hd : TransformConstants ξ ω := ⟨iso, x1, w1, w2⟩
    have hxi := hd.xi
    have na : ‖A.eval ξ‖ = 1 ∧ ‖B.eval ξ‖ = 1 := by
      have l1 := iA.eval hxi.le
      have l2 := iB.eval hxi.le
      rw [eval_mul, norm_mul] at x2
      constructor <;> nlinarith [norm_nonneg (A.eval ξ), norm_nonneg (B.eval ξ)]
    have a0 : A.eval ξ ≠ 0 := by intro e; have := na.1; simp [e] at this
    have b0 : B.eval ξ ≠ 0 := by intro e; have := na.2; simp [e] at this
    have hw : ω ≠ star ω := by intro e; rw [← e] at w2; simp at w2
    have hres' : ‖(monicMoebiusTransform ξ ω (star ω) A).resultant (monicMoebiusTransform ξ ω (star ω) B) a b‖ = ‖ϖ‖ ^ m := by
      have := resultant_mobius ξ ω (star ω) mA mB a0 b0
      rw [da, db] at this
      have := congrArg norm this
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, na.1, na.2, norm_pow, norm_neg, hd.c, hres] at this
      simpa using this
    have key := hL K q ϖ h a b (monicMoebiusTransform ξ ω (star ω) A) (monicMoebiusTransform ξ ω (star ω) B) m (isMonicStarFixed_mobius hd sA a0) (isMonicStarFixed_mobius hd sB b0)
      (by rw [natDegree_mobius _ _ _ a0, da]) (by rw [natDegree_mobius _ _ _ b0, db])
      (by rw [← moebius_mul₄ _ _ _ a0 b0]; exact separable_mobius ξ ω (star ω) (mA.mul mB) hsep (by rw [eval_mul]; exact mul_ne_zero a0 b0) hd.ne hw)
      hres'
    have S1 : ∀ (n : ℕ) (P : K[X]), P.Monic → P.natDegree = n → ‖P.eval ξ‖ = 1 → SO n P = StableHermitianCount n (monicMoebiusTransform ξ ω (star ω) P) := by
      intro n P p1 p2 p3
      simp only [SO, StableHermitianCount, idx_eq]
      refine cls_sum hd p1 p2 p3 (fun M => (hermitianCentraliserIndex M : ℤ)) (fun M => (hermitianCentraliserIndex M : ℤ)) ?_ ?_ ?_
      · intro k hk M; simp only [hermitianCentraliserIndex_conj iso hk]
      · intro k hk M; simp only [hermitianCentraliserIndex_conj iso hk]
      · intro g Y r; simp only [r.idx hd.c0]
    have S2 : KappaOrbitalIntegral (a + b) A B = KappaHermitianCount (a + b) (monicMoebiusTransform ξ ω (star ω) A) (monicMoebiusTransform ξ ω (star ω) B) := by
      simp only [KappaOrbitalIntegral, KappaHermitianCount, idx_eq]
      rw [← moebius_mul₄ _ _ _ a0 b0]
      refine cls_sum hd (mA.mul mB) hdeg (by rw [eval_mul, norm_mul, na.1, na.2, one_mul])
        (fun M => hermitianKappaSign A M * (hermitianCentraliserIndex M : ℤ)) (fun M => hermitianKappaSign (monicMoebiusTransform ξ ω (star ω) A) M * (hermitianCentraliserIndex M : ℤ)) ?_ ?_ ?_
      · intro k hk M; simp only [hermitianCentraliserIndex_conj iso hk, hermitianKappaSign_conj iso hk]
      · intro k hk M; simp only [hermitianCentraliserIndex_conj iso hk, hermitianKappaSign_conj iso hk]
      · intro g Y r; simp only [r.idx hd.c0, r.kap hd.c0 a0]
    rw [S2, S1 a A mA da na.1, S1 b B mB db na.2]
    exact key
  · have e0 : Cls (a + b) (A * B) = ∅ := Cls_empty iso hI
    have l0 : KappaOrbitalIntegral (a + b) A B = 0 := by simp [KappaOrbitalIntegral, e0]
    rw [l0]
    by_cases hA : IsIntegralPolynomial A
    · have hB : ¬ IsIntegralPolynomial B := fun hB => hI (hA.mul hB)
      have : SO b B = 0 := by simp [SO, Cls_empty iso hB]
      simp [this]
    · have : SO a A = 0 := by simp [SO, Cls_empty iso hA]
      simp [this]

theorem fl0 : UnitOrbitalIntegralBasics := by
  intro K _ _ q ϖ h N
  haveI := h.ultra
  haveI : Fact (∀ x : K, ‖star x‖ = ‖x‖) := ⟨h.iso⟩
  have iso := h.iso
  refine ⟨fun g => mem_integralUnitaryGroup_iff iso, ?_, fun P hP => cls_fin h hP, ?_⟩
  · intro γ hU hs
    obtain ⟨v, hv⟩ := exists_cyclic hs
    have hmem : ∀ t, t ∈ T0 γ ↔ t.valᴴ * t.val = 1 ∧ Commute t γ ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1 := by
      intro t
      rw [T0_eq, mem_hermitianCompactCentraliser_iff_of_cyclic γ.val hv]
      have : Commute t γ ↔ t.val * γ.val = γ.val * t.val := by
        rw [Commute, SemiconjBy, Units.ext_iff]; rfl
      rw [this]; rfl
    have hcomp : IsCompact (T0 γ : Set (GL (Fin N) K)) := by
      have e : (T0 γ : Set (GL (Fin N) K)) = TS γ.val := by
        ext t
        rw [SetLike.mem_coe, T0_eq, mem_hermitianCompactCentraliser_iff_of_cyclic γ.val hv]
      rw [e]
      exact isCompact_TS_of_separable_charpoly h (right_unit hU) hs
    exact ⟨idx_ne hcomp fun t ht => ((hmem t).1 ht).1, hcomp, hmem⟩
  · intro P sP hn iP res
    have hsep := sep_of_res sP.1 hn res
    obtain ⟨g, gK, gc⟩ := exists_g h sP hn iP hsep res
    have gp := (mem_integralUnitaryGroup_iff iso).1 gK
    have gs := sep_res gp.2 gc hn res
    set c := ConjClasses.mk (⟨g, gK⟩ : IntegralUnitaryGroup₂ K N) with hc
    have hout : ∃ k : IntegralUnitaryGroup₂ K N, c.out = k * ⟨g, gK⟩ * k⁻¹ := exists_conjClasses_out_eq_conj _
    obtain ⟨k, ek⟩ := hout
    have ov : c.out.1.val = k.1.val * g.val * (k.1⁻¹ : GL (Fin N) K).val := by rw [ek]; rfl
    have ocp : c.out.1.val.charpoly = P := by rw [ov, charpoly_units_conj₄, gc]
    have op := (mem_integralUnitaryGroup_iff iso).1 c.out.2
    have os := sep_res op.2 ocp hn res
    refine ⟨c, ?_, ?_, ?_⟩
    · ext c'
      constructor
      · intro hc'
        have e1 : c'.out.1.val.charpoly = P := hc'
        have p1 := (mem_integralUnitaryGroup_iff iso).1 c'.out.2
        obtain ⟨l, hl, e⟩ := uniq h gp.2 gp.1 p1.2 p1.1 (gc.trans e1.symm) gs (sep_res p1.2 e1 hn res)
        show c' = c
        rw [← Quotient.out_eq c', hc]
        show ConjClasses.mk _ = ConjClasses.mk _
        rw [ConjClasses.mk_eq_mk_iff_isConj]
        apply IsConj.symm
        rw [isConj_iff]
        refine ⟨⟨l, hl⟩, ?_⟩
        apply Subtype.ext; apply Units.ext
        exact e
      · rintro rfl; exact ocp
    · exact Subgroup.relIndex_eq_one.2 (T0_le op.2 op.1 ocp hn res)
    · intro A B sA sB e
      have hN : A.natDegree + B.natDegree = N := by rw [← hn, e, sA.1.natDegree_mul sB.1]
      subst hN
      have : HasOrthonormalKernelFrame A.natDegree (aeval c.out.1.val A) :=
        kap_one h rfl rfl op.2 op.1 sA sB (ocp.trans e) os
      show hermitianKappaSign A c.out.1.val = 1
      rw [hermitianKappaSign_eq_ite, if_pos this]
end UnitaryTraceFormula
end
end
