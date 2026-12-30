import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.VersalAdjugate
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.VersalCorank
open Matrix Module EisensteinContinuation₃.ConeAux
variable {Λ ι k : Type} [CommRing Λ] [Fintype ι] [DecidableEq ι] [Field k]

open TrivSqZeroExt in
theorem exists_adj (B B' : Matrix ι ι Λ) : ∃ A, B.adjugate * B' + A * B = (B.adjugate * B').trace • 1 ∧ B' * B.adjugate + B * A = (B.adjugate * B').trace • 1 ∧
    ∀ d : Derivation ℤ Λ Λ, d (B.adjugate * B').trace = (A * B.map d + B.adjugate * B'.map d).trace := by
  obtain ⟨M, rfl, rfl⟩ : ∃ M : Matrix ι ι (DualNumber Λ), M.map fst = B ∧ M.map snd = B' := ⟨fun i j => (B i j, B' i j), rfl, rfl⟩
  have adj : (M.map fst).adjugate = M.adjugate.map fst := ((fstHom Λ Λ Λ).map_adjugate M).symm
  have mul (M N : Matrix ι ι (DualNumber Λ)) : (M * N).map snd = M.map fst * N.map snd + M.map snd * N.map fst := by
    ext; simp [Matrix.mul_apply, snd_sum, Finset.sum_add_distrib]
  have jac (d : DualNumber Λ →+ DualNumber Λ) (h : ∀ x y, d (x * y) = x * d y + y * d x) : (d M.det).snd = ((M.adjugate * M.map d).map snd).trace := by
    have k {R : Type} [CommRing R] (d : R →+ R) (h : ∀ x y, d (x * y) = x * d y + y * d x) (M : Matrix ι ι R) : d M.det = (M.adjugate * M.map d).trace :=
      der_det (.mk' d.toIntLinearMap h) M
    rw [k d h]; exact snd_sum ..
  have det : (M.adjugate.map fst * M.map snd).trace = M.det.snd := by
    refine .trans ?_ (jac (.mk' (fun x => inr x.snd) (by simp [add_smul])) fun x y => by ext <;> simp [mul_comm]).symm
    simp [trace, Matrix.mul_apply, snd_sum, mul_comm]
  have one : (M.det • 1 : Matrix ι ι (DualNumber Λ)).map snd = M.det.snd • 1 := by ext i j; by_cases h : i = j <;> simp [h]
  rw [adj, det]
  refine ⟨M.adjugate.map snd, by rw [← mul, adjugate_mul, one], by rw [add_comm, ← mul, mul_adjugate, one], fun d => ?_⟩
  have := jac (.mk' (fun x => inl (d x.fst) + inr (d x.snd)) fun _ _ => by ext <;> simp) fun x y => by ext <;> simp; ring
  simp only [AddMonoidHom.mk'_apply] at this
  simpa [mul, Function.comp_def, add_comm] using this

theorem finrank_split {M : Type} [AddCommGroup M] [Module k M] [FiniteDimensional k M] (G : Submodule k (M × M)) :
    finrank k G = finrank k (G.comap (.inl k M M)) + finrank k (G.map (.snd k M M)) := by
  rw [← ((LinearMap.snd k M M).domRestrict G).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, add_comm]
  refine congrArg (· + _) (LinearEquiv.finrank_eq (.symm (.ofBijective ⟨⟨fun x => ⟨⟨(x.1, 0), x.2⟩, rfl⟩, fun _ _ => ?_⟩, fun _ _ => ?_⟩ ⟨fun _ _ h => ?_, ?_⟩)))
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero _).symm))
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero _).symm))
  · exact Subtype.ext (congrArg (·.1.1.1) h)
  · rintro ⟨⟨⟨x, y⟩, m⟩, rfl : y = 0⟩; exact ⟨⟨x, m⟩, rfl⟩

theorem finrank_outer {V W : Submodule k (ι → k)} {H : Submodule k (Matrix ι ι k)} (h : ∀ x ∈ V, ∀ y ∈ W, vecMulVec x y ∈ H) : finrank k V * finrank k W ≤ finrank k H := by
  have li (V : Submodule k (ι → k)) (c : _ → k) (z : ∀ a, ∑ i, c i * (finBasis k V i).1 a = 0) : ∀ i, c i = 0 :=
    Fintype.linearIndependent_iff.1 (finBasis k V).linearIndependent c (by ext a; simpa using z a)
  have : LinearIndependent k fun i : Fin _ × Fin _ => (⟨_, h _ (finBasis k V i.1).2 _ (finBasis k W i.2).2⟩ : H) := Fintype.linearIndependent_iff.2 fun c z i =>
    li W (fun j => c (i.1, j)) (fun b => li V (fun i => ∑ j, c (i, j) * (finBasis k W j).1 b) (fun a => by
      simpa [Matrix.sum_apply, vecMulVec_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_comm ((finBasis k W _).1 b)] using congrArg (·.1 a b) z) i.1) i.2
  simpa using this.fintype_card_le_finrank

variable (b b' : Matrix ι ι k)
abbrev matrixKernel₂ : Submodule k (ι → k) := LinearMap.ker b.mulVecLin
def ext : Submodule k (ι → k) := matrixKernel₂ b ⊓ (LinearMap.range (-b.mulVecLin)).comap b'.mulVecLin

theorem mem_ext {x} : x ∈ ext b b' ↔ ∃ y, b *ᵥ y + b' *ᵥ x = 0 ∧ b *ᵥ x = 0 := by simp [ext, neg_eq_iff_add_eq_zero, and_comm, -LinearMap.range_neg]
theorem rank_add_finrank_nul : b.rank + finrank k (matrixKernel₂ b) = Fintype.card ι := b.mulVecLin.finrank_range_add_finrank_ker.trans (by simp)

theorem rank_ext : (fromBlocks b b' 0 b).rank + (finrank k (matrixKernel₂ b) + finrank k (ext b b')) = 2 * Fintype.card ι := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι ι k k
  have m (y x) : (y, x) ∈ (matrixKernel₂ (fromBlocks b b' 0 b)).map e.toLinearMap ↔ b *ᵥ y + b' *ᵥ x = 0 ∧ b *ᵥ x = 0 := by
    rw [Submodule.mem_map_equiv]; change _ *ᵥ Sum.elim y x = 0 ↔ _
    simp [fromBlocks_mulVec, funext_iff]
  rw [two_mul, ← Fintype.card_sum, ← rank_add_finrank_nul (fromBlocks b b' 0 b), ← e.finrank_map_eq, finrank_split]
  generalize Submodule.map e.toLinearMap _ = G at m
  rw [show G.comap (.inl ..) = matrixKernel₂ b by ext; simp [m], show G.map (.snd ..) = ext b b' by ext; simp [m, mem_ext]]

theorem finrank_tr : finrank k (matrixKernel₂ bᵀ) = finrank k (matrixKernel₂ b) ∧ finrank k (ext bᵀ b'ᵀ) = finrank k (ext b b') := by
  have : (fromBlocks bᵀ b'ᵀ 0 bᵀ).rank = (fromBlocks b b' 0 b).rank := by
    rw [← rank_transpose, ← rank_submatrix _ (.sumComm ι ι) (.sumComm ι ι)]; congr 1; ext (i | i) (j | j) <;> rfl
  have := rank_ext b b'; have := rank_ext bᵀ b'ᵀ; have := rank_add_finrank_nul b; have := rank_add_finrank_nul bᵀ; have := b.rank_transpose
  omega

theorem det_zero_iff : b.det = 0 ↔ 1 ≤ finrank k (matrixKernel₂ b) := by
  rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff, ← exists_mulVec_eq_zero_iff]; exact exists_congr fun _ => and_comm

variable {b} in
theorem adj_zero_iff (d : b.det = 0) : b.adjugate = 0 ↔ 2 ≤ finrank k (matrixKernel₂ b) := by
  have key (i j) : b.adjugate i j = 0 ↔ ∃ z ≠ 0, z i = 0 ∧ ∀ l ≠ j, (b *ᵥ z) l = 0 := by
    simp [adjugate_apply, ← exists_mulVec_eq_zero_iff, updateRow_mulVec, Function.update_eq_iff]
  refine ⟨fun h => ((det_zero_iff b).1 d).lt_of_ne' fun e => ?_, fun h => Matrix.ext fun i j => (key i j).2 ?_⟩
  · obtain ⟨x, x0, sp⟩ := finrank_eq_one_iff'.1 e
    obtain ⟨y, y0, hy⟩ := exists_vecMul_eq_zero_iff.2 d
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Subtype.val_injective.ne x0)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 y0
    obtain ⟨z, z0, zi, hz⟩ := (key i j).1 (by rw [h]; rfl)
    have : y ⬝ᵥ b *ᵥ z = 0 := by rw [dotProduct_mulVec, hy, zero_dotProduct]
    rw [dotProduct, Fintype.sum_eq_single j fun l n => by rw [hz l n, mul_zero]] at this
    obtain ⟨c, e⟩ := sp ⟨z, funext fun l => (eq_or_ne l j).elim (· ▸ (mul_eq_zero.1 this).resolve_left hj) (hz l)⟩
    obtain rfl : c • x.1 = z := congrArg Subtype.val e
    exact z0 (by rw [(mul_eq_zero.1 zi).resolve_right hi, zero_smul])
  obtain ⟨z, m, n⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.proj i ∘ₗ (matrixKernel₂ b).subtype) (by rwa [finrank_self]))
  exact ⟨z, Subtype.val_injective.ne n, m, fun l _ => congrFun z.2 l⟩

theorem two_le_iff : 2 ≤ finrank k (matrixKernel₂ b) + finrank k (ext b b') ↔ b.det = 0 ∧ (b.adjugate * b').trace = 0 := by
  have le : finrank k (ext b b') ≤ finrank k (matrixKernel₂ b) := Submodule.finrank_mono inf_le_left
  by_cases d : b.det = 0
  swap; · have := (det_zero_iff b).not.1 d; exact iff_of_false (by omega) (d ·.1)
  by_cases a : b.adjugate = 0
  · have := (adj_zero_iff d).1 a; exact iff_of_true (by omega) (by simp [a, d])
  have := (det_zero_iff b).1 d; have := (adj_zero_iff d).not.1 a
  obtain ⟨A, l, r, -⟩ := exists_adj b b'
  refine Iff.trans (b := 1 ≤ finrank k (ext b b')) (by omega) ?_
  simp only [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff, mem_ext, d, true_and]
  refine ⟨fun ⟨x, ⟨y, e, z⟩, n⟩ => ?_, fun t => ?_⟩
  · have := congrArg (· *ᵥ x) l.symm
    simp only [add_mulVec, ← mulVec_mulVec, z, eq_neg_of_add_eq_zero_right e] at this
    simpa [mulVec_neg, adjugate_mul, d, smul_mulVec, n] using this
  · obtain ⟨x, n⟩ := not_forall.1 (ext_iff_mulVec.not.1 a)
    exact ⟨b.adjugate *ᵥ x, ⟨A *ᵥ x, by simp [← add_mulVec, add_comm (b * A), r, t], by simp [mul_adjugate, d]⟩, by simpa using n⟩

def rel : Submodule k (Matrix ι ι k × Matrix ι ι k) where
  carrier := {C | C.2 * b = 0 ∧ b * C.2 = 0 ∧ C.2 * b' + C.1 * b = 0 ∧ b' * C.2 + b * C.1 = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mul, mul_add, add_eq_zero_iff_eq_neg, add_comm]
  smul_mem' := by simp +contextual [← smul_add]

end ArtinAllFields.EF.RankInduction₂.Purity₃.VersalCorank
