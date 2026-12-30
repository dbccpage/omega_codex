import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.Defs
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.FT
open scoped Symb
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_minor {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] (B : Matrix ι σ F) (A : Matrix σ ι F) (h : B * A = 1) :
    ∃ f : ι → σ, f.Injective ∧ (A.submatrix f id).det ≠ 0 := by
  by_contra! H
  have z (f : ι → σ) : Matrix.detRowAlternating.toMultilinearMap (fun i => A (f i)) = 0 := by
    by_cases k : f.Injective
    · exact H f k
    · exact Matrix.detRowAlternating.map_eq_zero_of_not_injective _ fun h => k (.of_comp (f := A) h)
  have : (B * A).det = Matrix.detRowAlternating.toMultilinearMap fun i => ∑ t, B i t • A t :=
    congrArg Matrix.det (by ext; simp [Matrix.mul_apply])
  simp only [MultilinearMap.map_sum, MultilinearMap.map_smul_univ, z, h] at this
  simp at this

theorem jacobi {F : Type} [Field F] (A B : Matrix (ι ⊕ κ) (ι ⊕ κ) F) (h : A * B = 1) : A.toBlocks₁₁.det * B.det = B.toBlocks₂₂.det := by
  rw [← A.fromBlocks_toBlocks, ← B.fromBlocks_toBlocks, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h
  have := congrArg Matrix.det (Matrix.fromBlocks_multiply A.toBlocks₁₁ A.toBlocks₁₂ 0 1 B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂)
  rw [h.1, h.2.1, B.fromBlocks_toBlocks, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂] at this
  simpa using this

theorem exists_frame {I : ι → Emb p K} {I' : κ → Emb p K} (h : Function.Bijective (Sum.elim I I')) :
    ∃ (b : Module.Basis (ι ⊕ κ) ℚ_[p] K) (a : ι → K), (∀ x : K, ‖x‖ ≤ 1 ↔ ∀ t, ‖b.repr x t‖ ≤ 1) ∧
      (∀ x i, Algebra.trace ℚ_[p] K (x * a i) = b.repr x (.inl i)) ∧ (Matrix.of fun i j => I j (a i)).det ≠ 0 ∧
      ‖(Matrix.of fun i j => I j (a i)).det‖ * rootDisc p K = ‖(Matrix.of fun i j => I' j (b (.inr i))).det‖ := by
  obtain ⟨b, hb, hD⟩ := exists_intBasis p K
  have (t : Emb p K) : ∃ a : K, ∀ x, Algebra.trace ℚ_[p] K (x * a) = b.repr x t := by
    obtain ⟨a, h⟩ := ((Algebra.traceForm ℚ_[p] K).toDual (traceForm_nondegenerate _ _)).surjective (b.coord t)
    exact ⟨a, fun x => by rw [mul_comm]; exact LinearMap.congr_fun h x⟩
  choose a ha using this
  let A : Matrix _ _ ℂ_[p] := .of fun t σ : Emb p K => σ (a t)
  set B := Matrix.of fun σ τ : Emb p K => σ (b τ)
  have AB : A * B = 1 := by
    ext s t
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, ← map_mul]
    rw [← trace_eq_sum_embeddings, mul_comm, ha]
    rcases eq_or_ne s t with rfl | k
    · simp
    · simp [k]
  let e := Equiv.ofBijective _ h
  have inj : I.Injective := h.1.comp Sum.inl_injective
  obtain ⟨f, hf, ne⟩ := exists_minor (B.submatrix I id) (A.submatrix id I)
    (by rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, mul_eq_one_comm.1 AB, Matrix.submatrix_one _ inj])
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair I f inj hf
  obtain rfl := funext hσ
  refine ⟨b.reindex (e.trans σ).symm, fun i => a (σ (I i)), fun x => ?_, fun x i => ?_, ne, ?_⟩
  · simp only [b.repr_reindex_apply]; exact (hb x).trans (e.trans σ).surjective.forall
  · rw [b.repr_reindex_apply]; exact ha _ _
  have J := jacobi (A.submatrix (e.trans σ) e) (B.submatrix e (e.trans σ)) (by rw [Matrix.submatrix_mul_equiv, AB, Matrix.submatrix_one_equiv])
  have : ‖(B.submatrix e (e.trans σ)).det‖ = rootDisc p K := by
    rw [show B.submatrix e (e.trans σ) = (B.submatrix id σ).submatrix e e from rfl, Matrix.det_submatrix_equiv_self, Matrix.det_permute', ← hD]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [← this, ← norm_mul]
  refine congrArg norm (J.trans ?_)
  simp only [b.reindex_apply]; exact (Matrix.det_transpose _).symm

variable (b : Module.Basis ι ℚ_[p] K)

def box (n : ι → ℕ) : Set K := {x | ∀ t, ‖b.repr x t‖ ≤ ‖(p ^ n t : ℚ_[p])‖}

theorem isSchwartz_box_indicator (n : ι → ℕ) : IsSchwartz ((box b n).indicator (1 : K → ℂ_[p])) := by
  have e : box b n = b.equivFunL.toHomeomorph ⁻¹' .pi .univ fun t => Metric.closedBall 0 ‖(p ^ n t : ℚ_[p])‖ := by
    ext; simp only [Set.mem_preimage, Set.mem_univ_pi, mem_closedBall_zero_iff]; rfl
  have c : IsCompact (box b n) := e ▸ (Homeomorph.isCompact_preimage _).2 (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have o : IsOpen (box b n) := e ▸ (Homeomorph.isOpen_preimage _).2 (isOpen_set_pi Set.finite_univ fun _ _ =>
    IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.2 (pow_ne_zero _ (LF.p_ne p _))))
  exact ⟨(LocallyConstant.indicator 1 ⟨c.isClosed, o⟩).2, .intro c fun _ h => Set.indicator_of_notMem h _⟩

theorem haar_box (hb : ∀ x : K, ‖x‖ ≤ 1 ↔ ∀ t, ‖b.repr x t‖ ≤ 1) (n : ι → ℕ) :
    haar p K ((box b n).indicator 1) = (∏ t, (p : ℂ_[p]) ^ n t)⁻¹ := by
  classical
  have one (n : ℕ) (x : ℚ_[p]) : (if ‖x‖ ≤ 1 then 1 else 0 : ℂ_[p]) = ∑ j : ZMod (p ^ n), if ‖x + j.val‖ ≤ ‖(p ^ n : ℚ_[p])‖ then 1 else 0 := by
    split_ifs with h
    · obtain ⟨x, rfl⟩ : ∃ y : ℤ_[p], y = x := ⟨⟨x, h⟩, rfl⟩
      have (j : ZMod (p ^ n)) : ‖(x + j.val : ℚ_[p])‖ ≤ ‖(p ^ n : ℚ_[p])‖ ↔ j = -x.toZModPow n := by
        rw [Padic.norm_p_pow]
        refine (PadicInt.norm_le_pow_iff_mem_span_pow (x + (j.val : ℤ_[p])) n).trans ?_
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_add, map_natCast, ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg']
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · refine (Finset.sum_eq_zero fun j _ => if_neg fun k => h ?_).symm
      have le := IsUltrametricDist.norm_natCast_le_one ℚ_[p]
      rw [← Nat.cast_pow] at k
      simpa only [add_sub_cancel_right] using Symb.ultra_sub (k.trans (le _)) (le j.val)
  have : Set.indicator {a : K | ‖a‖ ≤ 1} (1 : K → ℂ_[p]) =
      ∑ j : ∀ t, ZMod (p ^ n t), fun x => (box b n).indicator 1 (x + ∑ t, ((j t).val : ℚ_[p]) • b t) := by
    ext x
    have := Fintype.prod_congr _ _ fun t => one (n t) (b.repr x t)
    simp only [Fintype.prod_sum, Fintype.prod_boole] at this
    simp only [Finset.sum_apply, Set.indicator_apply, box, Set.mem_setOf_eq, Pi.one_apply, map_add, Finsupp.add_apply, b.repr_sum_self, hb]
    convert this
  have h := (LF.haar_spec p K).1
  simp only [this, map_sum, LF.haar_add (isSchwartz_box_indicator b n)] at h
  exact eq_inv_of_mul_eq_one_right (by simpa using h)

theorem inf_le_one {ν : ℕ → ℝ} {c θ : ℝ} (hθ : θ < 1) (h : ∀ k, ν (k + 1) ^ p ≤ max (ν k) (θ * ν k ^ p)) (hc : ∀ k, c ≤ ν k) : c ≤ 1 := by
  refine (le_ciInf hc).trans (not_lt.1 fun m => ?_)
  have bd : BddBelow (Set.range ν) := ⟨c, Set.forall_mem_range.2 hc⟩
  have : iInf ν ∈ {x | iInf ν ^ p ≤ max x (θ * x ^ p)} := closure_minimal (s := .range ν) (t := {x | iInf ν ^ p ≤ max x (θ * x ^ p)})
    (by rintro _ ⟨k, rfl⟩; exact (pow_le_pow_left₀ (zero_le_one.trans m.le) (ciInf_le bd _) p).trans (h k))
    (isClosed_le (by fun_prop) (by fun_prop)) (csInf_mem_closure (Set.range_nonempty ν) bd)
  exact this.out.not_gt (max_lt (lt_self_pow₀ m hp.out.one_lt) (mul_lt_of_lt_one_left (pow_pos (one_pos.trans m) p) hθ))

theorem trace_le (B : Matrix ι ι ℂ_[p]) {C : ℝ} (h0 : 0 ≤ C) (h : ∀ (l : ℂ_[p]) u, u ≠ 0 → B.mulVec u = l • u → ‖l‖ ≤ C) : ‖B.trace‖ ≤ C := by
  rw [B.trace_eq_sum_roots_charpoly]
  refine Multiset.sum_induction (‖·‖ ≤ C) _ (fun _ _ => Symb.ultra) (by simpa) fun l hl => ?_
  obtain ⟨u, u0, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((B.eval_charpoly l).symm.trans (Polynomial.isRoot_of_mem_roots hl))
  rw [Matrix.sub_mulVec, sub_eq_zero] at e
  exact h l u u0 (by rw [← e]; ext; simp)

theorem fourier_shift (z : P.Roots p) {Ψ : K → ℂ_[p]} (h : IsSchwartz Ψ) (c y : K) :
    fourier z Ψ y = psi z (-(c * y)) * fourier z (fun x => Ψ (x + c)) y := by
  refine (LF.haar_add (Ψ := fun x => Ψ x * psi z (-(x * y)))
    ⟨h.1.mul ((LF.isLocallyConstant_psi z).comp_continuous (f := fun x => -(x * y)) (by fun_prop)), h.2.mul_right⟩ c).symm.trans ?_
  rw [fourier, ← smul_eq_mul, ← map_smul]
  congr 1; ext x; simp only [add_mul, neg_add, psi_add, Pi.smul_apply, smul_eq_mul]; ring

end ArtinSoluble.C.Rec.FT
