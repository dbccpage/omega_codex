import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.LocalCosetCount
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open Cv.WhittakerUnfolding
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {a b : ℕ}

theorem val_toGL_of_det_ne_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) K} (h : M.det ≠ 0) : (gl M).val = M := by
  unfold gl; rw [dif_pos h]; rfl

def BlockUpperTriangularGL (c : GL (Fin a) K) (u : Matrix (Fin a) (Fin b) K) (d : GL (Fin b) K) : GL (Fin (a + b)) K :=
  gl (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks c.val u 0 d.val))

variable {c c' : GL (Fin a) K} {u u' : Matrix (Fin a) (Fin b) K} {d d' : GL (Fin b) K}

theorem blockUpperTriangularGL_val : (BlockUpperTriangularGL c u d).val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks c.val u 0 d.val) :=
  val_toGL_of_det_ne_zero (by rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]; exact mul_ne_zero c.det_ne_zero d.det_ne_zero)

theorem blockUpperTriangularGL_mul : BlockUpperTriangularGL c u d * BlockUpperTriangularGL c' u' d' = BlockUpperTriangularGL (c * c') (c.val * u' + u * d'.val) (d * d') := by
  ext1
  simp [blockUpperTriangularGL_val, Matrix.fromBlocks_multiply]

theorem blockUpperTriangularGL_one : BlockUpperTriangularGL (1 : GL (Fin a) K) 0 (1 : GL (Fin b) K) = 1 := by
  ext1
  simp [blockUpperTriangularGL_val]

theorem blockUpperTriangularGL_inv : (BlockUpperTriangularGL c u d)⁻¹ = BlockUpperTriangularGL c⁻¹ (-(c⁻¹.val * u * d⁻¹.val)) d⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, blockUpperTriangularGL_mul, ← blockUpperTriangularGL_one, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv]
  simp

theorem integral_blockUpperTriangularGL_iff : Lo.Int O (BlockUpperTriangularGL c u d) ↔ Lo.Int O c ∧ (∀ i j, u i j ∈ O) ∧ Lo.Int O d := by
  simp only [Lo.Int, blockUpperTriangularGL_val, Fin.forall_fin_add]
  simp [forall_and, and_assoc]

theorem blockUpperTriangularGL_mem_kg_iff : BlockUpperTriangularGL c u d ∈ Lo.IntegralGeneralLinearSubgroup O (a + b) ↔ c ∈ Lo.IntegralGeneralLinearSubgroup O a ∧ (∀ i j, u i j ∈ O) ∧ d ∈ Lo.IntegralGeneralLinearSubgroup O b := by
  simp only [mem_Kg_iff_integral_and_inv_integral, blockUpperTriangularGL_inv, integral_blockUpperTriangularGL_iff]
  refine ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2.1, h.1.2.2, h.2.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1, h.2.2.1⟩, h.1.2, fun i j => ?_, h.2.2.2⟩⟩
  simp only [Matrix.neg_apply, Matrix.mul_apply]
  exact neg_mem (sum_mem fun l _ => mul_mem (sum_mem fun l _ => mul_mem (h.1.2 _ _) (h.2.1 _ _)) (h.2.2.2 _ _))

theorem det_blockUpperTriangularGL : (BlockUpperTriangularGL c u d).val.det = c.val.det * d.val.det := by
  rw [blockUpperTriangularGL_val, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem exists_eq_blockUpperTriangularGL_of_upperTriangular (T : GL (Fin (a + b)) K) (h : ∀ i j, j < i → T.val i j = 0) : ∃ c u d, T = BlockUpperTriangularGL c u d := by
  set M := T.val.submatrix finSumFinEquiv finSumFinEquiv with hM
  have e : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    have : M.toBlocks₂₁ = 0 := by
      ext i j
      refine h _ _ ?_
      simp [Fin.lt_def]; omega
    rw [← this, Matrix.fromBlocks_toBlocks]
  have D : M.det ≠ 0 := by rw [hM, Matrix.det_submatrix_equiv_self]; exact T.det_ne_zero
  rw [e, Matrix.det_fromBlocks_zero₂₁] at D
  refine ⟨gl M.toBlocks₁₁, M.toBlocks₁₂, gl M.toBlocks₂₂, ?_⟩
  ext1
  rw [blockUpperTriangularGL_val, val_toGL_of_det_ne_zero (left_ne_zero_of_mul D), val_toGL_of_det_ne_zero (right_ne_zero_of_mul D), ← e, hM]
  simp

def ToFinsetOfFinite {X : Type} (s : Set X) : Finset X := if h : s.Finite then h.toFinset else ∅

theorem mem_toFinsetOfFinite_iff {X : Type} {s : Set X} (h : s.Finite) (x) : x ∈ ToFinsetOfFinite s ↔ x ∈ s := by simp [ToFinsetOfFinite, h]

variable {Om : Type} [Field Om] {ψ : AddChar K Om}

theorem finsum_mem_eq_sum_toFinsetOfFinite {X : Type} {s : Set X} (h : s.Finite) (f : X → Om) : ∑ᶠ x ∈ s, f x = ∑ x ∈ ToFinsetOfFinite s, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ h, ToFinsetOfFinite, dif_pos h]

theorem exists_length_of_integral (fr : Lo.Fr O π ψ) (hc : Lo.Int O c) : ∃ n, Lo.Len O π c n := by
  obtain ⟨n, hn⟩ := fr.2.2.1 _ c.det_ne_zero
  have : O.valuation c.val.det ≤ 1 := by
    rw [O.valuation_le_one_iff, Matrix.det_apply]
    exact sum_mem fun σ _ => by
      rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hc _ _) _
  rw [hn, zpow_le_one_iff_right_of_lt_one₀ (by simp [zero_lt_iff]) fr.2.1] at this
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le this
  exact ⟨n, hc, by simpa using hn⟩

theorem valuation_uniformizer_pow_injective (fr : Lo.Fr O π ψ) {m n : ℕ} (e : O.valuation π ^ m = O.valuation π ^ n) : m = n := by
  exact_mod_cast valuation_zpow_injective (m := m) (n := n) fr.2.1 (by simpa using e)

theorem exists_maximalCompact_out_eq_mul {k : ℕ} (g : GL (Fin k) K) : ∃ h ∈ Lo.IntegralGeneralLinearSubgroup O k, (QuotientGroup.mk g : _ ⧸ Lo.IntegralGeneralLinearSubgroup O k).out = g * h :=
  let ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Lo.IntegralGeneralLinearSubgroup O k) g; ⟨h, h.2, e⟩

theorem len_quotient_out_iff {k n : ℕ} (g : GL (Fin k) K) : Lo.Len O π (QuotientGroup.mk g : _ ⧸ Lo.IntegralGeneralLinearSubgroup O k).out n ↔ Lo.Len O π g n := by
  obtain ⟨h, hh, e⟩ := exists_maximalCompact_out_eq_mul (O := O) g
  rw [e]; simpa using len_K (h := g) (one_mem _) hh

theorem local_coset_sum_block_formula (iw : Lo.IwasawaCartanDecomposition) (zm : Lo.ZMu) (fr : Lo.Fr O π ψ) (hu : Cv.WhittakerUnfolding.IsUniformizerOfValuationSubring O π) {W : GL (Fin (a + b)) K → Om} (rk : Lo.IsRightIntegralInvariant₄ O W)
    (hW : ∀ c u d, W (BlockUpperTriangularGL c u d) = W (BlockUpperTriangularGL c 0 d)) (n : ℕ) : Lo.Zn O π n W 1 = ∑ m ∈ Finset.range (n + 1), (Nat.card (Lo.κ O) : Om) ^ (b * m) *
      Lo.Zn O π m (fun c => Lo.Zn O π (n - m) (fun d => W (BlockUpperTriangularGL c 0 d)) 1) 1 := by
  have fi := fun k n => (finite_cosets_length_and_inv_length (k := k) zm fr n).1
  have zn : ∀ k n (W : GL (Fin k) K → Om), Lo.Zn O π n W 1 = ∑ c ∈ ToFinsetOfFinite {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup O k | Lo.Len O π c.out n}, W c.out := fun k n W => by
    rw [← finsum_mem_eq_sum_toFinsetOfFinite (fi k n)]; simp [Lo.Zn]
  let T := fun c : GL (Fin a) K => {w : Matrix (Fin a) (Fin b) K ⧸ IntegralPreimageLattice O b (1 : GL (Fin a) K) | w.out ∈ IntegralPreimageLattice O b c}
  have := fr.1
  have Tf : ∀ c m, Lo.Len O π c m → (T c).Finite := fun c m h =>
    Nat.finite_of_card_ne_zero (by rw [card_cosets_integralPreimageLattice iw fr hu h]; exact pow_ne_zero _ Nat.card_pos.ne')
  have Tc : ∀ c m, Lo.Len O π c m → ∀ z : Om, (Nat.card (Lo.κ O) : Om) ^ (b * m) * z = ∑ w ∈ ToFinsetOfFinite (T c), z := fun c m h z => by
    rw [← Nat.cast_pow, ← card_cosets_integralPreimageLattice iw fr hu h, Finset.sum_const, nsmul_eq_mul, ToFinsetOfFinite, dif_pos (Tf c m h), Nat.card_eq_card_finite_toFinset (Tf c m h)]
  simp only [zn, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d _ => Tc _ m ((mem_toFinsetOfFinite_iff (fi _ _) c).1 hc) _]
  simp only [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => QuotientGroup.mk (BlockUpperTriangularGL x.2.1.out (x.2.1.out.val * x.2.2.2.out) x.2.2.1.out)) ?_ ?_ ?_ ?_
  · rintro ⟨m, c, d, w⟩ h
    simp only [Finset.mem_sigma, mem_toFinsetOfFinite_iff (fi _ _), Finset.mem_range, Set.mem_ofPred_eq] at h ⊢
    obtain ⟨h0, h1, h2, h3⟩ := h
    rw [mem_toFinsetOfFinite_iff (Tf _ _ h1)] at h3
    rw [len_quotient_out_iff]
    refine ⟨integral_blockUpperTriangularGL_iff.2 ⟨h1.1, h3, h2.1⟩, ?_⟩
    rw [det_blockUpperTriangularGL, map_mul, h1.2, h2.2, ← pow_add]; congr 1; omega
  · rintro ⟨m, c, d, w⟩ h ⟨m', c', d', w'⟩ h' e
    simp only [Finset.mem_sigma, mem_toFinsetOfFinite_iff (fi _ _), Finset.mem_range, Set.mem_ofPred_eq] at h h'
    simp only [QuotientGroup.eq, blockUpperTriangularGL_inv, blockUpperTriangularGL_mul, blockUpperTriangularGL_mem_kg_iff] at e
    obtain rfl : c = c' := by simpa using QuotientGroup.eq.2 e.1
    obtain rfl : d = d' := by simpa using QuotientGroup.eq.2 e.2.2
    obtain rfl : m = m' := valuation_uniformizer_pow_injective fr (h.2.1.2.symm.trans h'.2.1.2)
    obtain rfl : w = w' := by
      have := e.2.1
      simp only [Matrix.neg_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at this
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
      have q : -w.out + w'.out ∈ IntegralPreimageLattice O b (1 : GL (Fin a) K) := by simpa [mem_integralPreimageLattice, add_comm] using this
      simpa using QuotientAddGroup.eq.2 q
    rfl
  · intro g hg
    obtain ⟨ν, α, h, hh, hν, e⟩ := (iw K O π Om ψ _ fr g.out).1
    obtain ⟨c, u, d, e'⟩ := exists_eq_blockUpperTriangularGL_of_upperTriangular (ν * Lo.pw π α) fun i j q => by simp [uniformizerDiagonal_val₃, hν i j q.le, q.ne']
    obtain ⟨k1, h1, e1⟩ := exists_maximalCompact_out_eq_mul (O := O) c
    obtain ⟨k2, h2, e2⟩ := exists_maximalCompact_out_eq_mul (O := O) d
    obtain ⟨z, e3⟩ := QuotientAddGroup.mk_out_eq_add (IntegralPreimageLattice O b (1 : GL (Fin a) K)) ((c * k1)⁻¹.val * (u * k2.val))
    have hz := integralPreimageLattice_le_mul (mem_Kg_iff_integral_and_inv_integral.1 h1).1 1 z.2
    rw [mul_one] at hz
    have E : QuotientGroup.mk (BlockUpperTriangularGL (c * k1) ((c * k1).val * ((c * k1)⁻¹.val * (u * k2.val) + z.1)) (d * k2)) = g := by
      rw [← g.out_eq', e, e', Matrix.mul_add, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, add_comm (u * k2.val), Units.val_mul, Matrix.mul_assoc, ← blockUpperTriangularGL_mul]
      exact (QuotientGroup.mk_mul_of_mem _ (blockUpperTriangularGL_mem_kg_iff.2 ⟨h1, hz, h2⟩)).trans (QuotientGroup.mk_mul_of_mem _ hh).symm
    rw [← e3, ← e2] at E
    generalize (QuotientAddGroup.mk _ : _ ⧸ IntegralPreimageLattice O b (1 : GL (Fin a) K)) = w at E
    rw [← e1] at E
    rw [mem_toFinsetOfFinite_iff (fi _ _), ← E, Set.mem_ofPred_eq, len_quotient_out_iff] at hg
    obtain ⟨i1, i2, i3⟩ := integral_blockUpperTriangularGL_iff.1 hg.1
    obtain ⟨m, hm⟩ := exists_length_of_integral fr i1
    obtain ⟨l, hl⟩ := exists_length_of_integral fr i3
    obtain rfl : m + l = n := valuation_uniformizer_pow_injective fr (by rw [← hg.2, det_blockUpperTriangularGL, map_mul, hm.2, hl.2, pow_add])
    refine ⟨⟨m, QuotientGroup.mk c, QuotientGroup.mk d, w⟩, ?_, E⟩
    simp only [Finset.mem_sigma, mem_toFinsetOfFinite_iff (fi _ _), Finset.mem_range, Set.mem_ofPred_eq, mem_toFinsetOfFinite_iff (Tf _ _ hm)]
    exact ⟨by omega, hm, by simpa using hl, i2⟩
  · rintro ⟨m, c, d, w⟩ -
    obtain ⟨h, hh, e⟩ := exists_maximalCompact_out_eq_mul (O := O) (BlockUpperTriangularGL c.out (c.out.val * w.out) d.out)
    simp only [e, rk _ _ hh]
    exact (hW _ _ _).symm
end PadicSections.G.FunctionFieldLanglands.B2
