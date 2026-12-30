import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.Support
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem tri_diag_mul {A B : Matrix (Fin n) (Fin n) x.K} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id)
    (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · simp

theorem inv_tri {b : x.G n} (h : b.val.BlockTriangular id) : (b⁻¹).val.BlockTriangular id := by
  have : Invertible b.val := Units.invertible b
  rw [Matrix.coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular h

theorem tri_sep {b₁ b₂ k₁ k₂ : x.G n} (h₁ : b₁.val.BlockTriangular id) (h₂ : b₂.val.BlockTriangular id)
    (hk₁ : k₁ ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) (hk₂ : k₂ ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) (e : b₁ * k₁ = b₂ * k₂) (i : Fin n) :
    ‖b₁.val i i‖ = ‖b₂.val i i‖ := by
  have hU : b₂⁻¹ * b₁ = k₂ * k₁⁻¹ := by
    calc b₂⁻¹ * b₁ = b₂⁻¹ * (b₁ * k₁) * k₁⁻¹ := by group
      _ = k₂ * k₁⁻¹ := by rw [e]; group
  have hUK : b₂⁻¹ * b₁ ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := hU ▸ mul_mem hk₂ (inv_mem hk₁)
  have hUt : (b₂⁻¹ * b₁).val.BlockTriangular id := by rw [Units.val_mul]; exact (inv_tri h₂).mul h₁
  have hUit : ((b₂⁻¹ * b₁)⁻¹).val.BlockTriangular id := inv_tri hUt
  have hd : (b₂⁻¹ * b₁).val i i * ((b₂⁻¹ * b₁)⁻¹).val i i = 1 := by
    rw [← tri_diag_mul hUt hUit, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq]
  have n1 := (SymplecticTransfer.mem_integralGLSubgroup.1 hUK).1 i i
  have n2 := (SymplecticTransfer.mem_integralGLSubgroup.1 hUK).2 i i
  have hn : ‖(b₂⁻¹ * b₁).val i i‖ = 1 := by
    have := congrArg norm hd
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg ((b₂⁻¹ * b₁).val i i), norm_nonneg (((b₂⁻¹ * b₁)⁻¹).val i i)]
  have e2 : b₁ = b₂ * (b₂⁻¹ * b₁) := by group
  have e3 : b₁.val i i = b₂.val i i * (b₂⁻¹ * b₁).val i i := by
    conv_lhs => rw [e2]
    rw [Units.val_mul, tri_diag_mul h₂ hUt]
  rw [e3, norm_mul, hn, mul_one]

def dgG (t : x.K) (ht : t ≠ 0) : x.G n := SymplecticTransfer.dg fun i => if i.val = 0 then Units.mk0 t ht else 1

theorem firstDiagonalGL_val_of_ne_zero (t : x.K) (ht : t ≠ 0) : (dgG (n := n) t ht).val = dg t := by
  rw [dgG, SymplecticTransfer.diagonalGL_val, dg]; congr 1; funext i; split_ifs <;> rfl

theorem unitriangular_blockTriangular {u : x.G n} (hu : SymplecticTransfer.UniT u) : u.val.BlockTriangular id := fun i j h => by
  have h' : j < i := h
  rw [hu i j (le_of_lt h')]; exact Matrix.one_apply_ne (ne_of_gt h')

theorem unitriangular_diag_eq_one {u : x.G n} (hu : SymplecticTransfer.UniT u) (i : Fin n) : u.val i i = 1 := by
  rw [hu i i le_rfl, one_apply_eq]

theorem blockTriangular_torusElement (μ : Fin n → ℤ) : (SymplecticTransfer.tμ n x.v μ).val.BlockTriangular id := by
  rw [cocharacter_val_eq_diagonal]; exact blockTriangular_diagonal _

theorem class_eq {m W : ℕ} {μ μ' : Fin n → ℤ} (hW : ∀ r s, μ' r - μ' s ≤ W) (hm : W + 1 ≤ m)
    {u k k' g : x.G n} (hu : SymplecticTransfer.UniT u) (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) (hk' : k' ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n))
    (hg : g = u * SymplecticTransfer.tμ n x.v μ * k) (hP : InElementarySupport m ((g * (SymplecticTransfer.tμ n x.v μ' * k')⁻¹).val)) (i : Fin n)
    (hi : 0 < i.val) : μ i = μ' i := by
  obtain ⟨v, t, j, ht, hj, e⟩ := hP
  obtain ⟨J, hJ, hJv⟩ := SymplecticTransfer.Cong.exists_gl (by omega : 0 < m) ((inK_iff_congruent m j).1 hj)
  set a := SymplecticTransfer.tμ n x.v μ'
  have e1 : g * (a * k')⁻¹ = unipotentGL₂ v * dgG t ht * J := by
    refine Units.ext ?_
    rw [e, Units.val_mul, Units.val_mul, val_unipotentGL, firstDiagonalGL_val_of_ne_zero, hJv]
  have e2 : g = (unipotentGL₂ v * dgG t ht * a) * (a⁻¹ * J * a * k') := by
    calc g = g * (a * k')⁻¹ * (a * k') := by group
      _ = _ := by rw [e1]; group
  have hJ' : J ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) ((m - W) + W) := by
    rwa [show m - W + W = m by omega]
  have hmem : a⁻¹ * J * a * k' ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) :=
    mul_mem (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ (conj_torusElement_mem_congruence hW hJ').2) hk'
  have hb2 : (unipotentGL₂ v * dgG t ht * a).val.BlockTriangular id := by
    rw [Units.val_mul, Units.val_mul, val_unipotentGL, firstDiagonalGL_val_of_ne_zero]
    exact ((blockTriangular_unip v).mul (blockTriangular_diagonal _)).mul (blockTriangular_torusElement μ')
  have hb1 : (u * SymplecticTransfer.tμ n x.v μ).val.BlockTriangular id := by
    rw [Units.val_mul]; exact (unitriangular_blockTriangular hu).mul (blockTriangular_torusElement μ)
  have hs := tri_sep hb1 hb2 hk hmem (by rw [← hg, ← e2]) i
  have hdt : (dg t : Matrix (Fin n) (Fin n) x.K).BlockTriangular id := by
    unfold dg; exact blockTriangular_diagonal _
  have hb1d : (u * SymplecticTransfer.tμ n x.v μ).val i i = ((SymplecticTransfer.unif x.v ^ μ i : x.Kˣ) : x.K) := by
    rw [Units.val_mul, tri_diag_mul (unitriangular_blockTriangular hu) (blockTriangular_torusElement μ), unitriangular_diag_eq_one hu, one_mul, cocharacter_val_eq_diagonal,
      diagonal_apply_eq]
  have hb2d : (unipotentGL₂ v * dgG t ht * a).val i i = ((SymplecticTransfer.unif x.v ^ μ' i : x.Kˣ) : x.K) := by
    rw [Units.val_mul, Units.val_mul, val_unipotentGL, firstDiagonalGL_val_of_ne_zero,
      tri_diag_mul ((blockTriangular_unip v).mul hdt) (blockTriangular_torusElement μ'), tri_diag_mul (blockTriangular_unip v) hdt, unip_diag, one_mul,
      cocharacter_val_eq_diagonal, diagonal_apply_eq]
    simp only [dg, diagonal_apply_eq, if_neg (show i.val ≠ 0 by omega), one_mul]
  rw [hb1d, hb2d, SymplecticTransfer.norm_unif_zpow, SymplecticTransfer.norm_unif_zpow] at hs
  have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ x.v) (SymplecticTransfer.one_lt_residueCard₇ x.v).ne' hs
  simpa using this

abbrev LocalIntegralGL₂ (x : LocalCorrespondence.LF) (n : ℕ) : Subgroup (x.G n) := SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)
abbrev CongruenceCosets (x : LocalCorrespondence.LF) (n m' : ℕ) : Type := LocalIntegralGL₂ x n ⧸ (SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m').subgroupOf (LocalIntegralGL₂ x n)

instance finite_cosetQuotient (m' : ℕ) : Finite (CongruenceCosets x n m') := Subgroup.finite_quotient_of_finiteIndex
noncomputable instance fintype_cosetQuotient (m' : ℕ) : Fintype (CongruenceCosets x n m') := Fintype.ofFinite _

def rep {m' : ℕ} (q : CongruenceCosets x n m') : x.G n := ((Quotient.out q : LocalIntegralGL₂ x n) : x.G n)

theorem rep_mem {m' : ℕ} (q : CongruenceCosets x n m') : rep q ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := (Quotient.out q).2

def CongruenceCosetCount (m m' : ℕ) (a g : x.G n) : ℕ :=
  (Finset.univ.filter fun q : CongruenceCosets x n m' => InElementarySupport m ((g * (a * rep q)⁻¹).val)).card

theorem Sc_right {m m' : ℕ} {a : x.G n}
    (hc : ∀ J ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m', a * J * a⁻¹ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m)
    (g : x.G n) (y : LocalIntegralGL₂ x n) : CongruenceCosetCount m m' a (g * y) = CongruenceCosetCount m m' a g := by
  unfold CongruenceCosetCount
  refine Finset.card_equiv (Equiv.mulRight (QuotientGroup.mk (y⁻¹) : CongruenceCosets x n m')) fun q => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m').subgroupOf (LocalIntegralGL₂ x n))
    (Quotient.out q * y⁻¹)
  have hq : q * (QuotientGroup.mk y⁻¹ : CongruenceCosets x n m') = QuotientGroup.mk (Quotient.out q * y⁻¹) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
  rw [hq]
  unfold rep
  rw [hh]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  set o : x.G n := ((Quotient.out q : LocalIntegralGL₂ x n) : x.G n)
  have ho : o ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := (Quotient.out q).2
  have hh2 : ((h : LocalIntegralGL₂ x n) : x.G n) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m' := Subgroup.mem_subgroupOf.1 h.2
  set J := (o * (y : x.G n)⁻¹) * ((h : LocalIntegralGL₂ x n) : x.G n)⁻¹ * (o * (y : x.G n)⁻¹)⁻¹
  have hJ : J ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m' := SymplecticTransfer.principalCongruenceSubgroupGL_conj (mul_mem ho (inv_mem y.2)) (inv_mem hh2)
  have e : g * (a * (o * (y : x.G n)⁻¹ * ((h : LocalIntegralGL₂ x n) : x.G n)))⁻¹ =
      (g * y * (a * o)⁻¹) * (a * J * a⁻¹) := by simp only [J]; group
  rw [e, show ((g * y * (a * o)⁻¹ * (a * J * a⁻¹) : x.G n)).val =
    (g * y * (a * o)⁻¹).val * (a * J * a⁻¹).val from Units.val_mul _ _, Pc_mul_congruence_iff _ (hc J hJ)]

theorem Sc_left {m m' : ℕ} (a g : x.G n) (w : UnipotentIndex n → x.K) (t₀ : x.K) (ht₀ : t₀ ≠ 0) :
    CongruenceCosetCount m m' a (unipotentGL₂ w * dgG t₀ ht₀ * g) = CongruenceCosetCount m m' a g := by
  unfold CongruenceCosetCount
  congr 1
  refine Finset.filter_congr fun q _ => ?_
  rw [mul_assoc, mul_assoc, Units.val_mul, Units.val_mul, val_unipotentGL, firstDiagonalGL_val_of_ne_zero, ← Matrix.mul_assoc,
    Pc_unip_mul_dg_mul_iff w ht₀]

theorem Pc_one_matrix (m : ℕ) : InElementarySupport m (1 : Matrix (Fin n) (Fin n) x.K) :=
  ⟨0, 1, 1, one_ne_zero, (inK_iff_congruent m 1).2 (SymplecticTransfer.Cong.one m), by rw [unip_zero, firstDiagonal_one, Matrix.one_mul, Matrix.one_mul]⟩

theorem Sc_pos {m m' : ℕ} {a : x.G n}
    (hc : ∀ J ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m', a * J * a⁻¹ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m) :
    0 < CongruenceCosetCount m m' a a := by
  unfold CongruenceCosetCount
  refine Finset.card_pos.2 ⟨QuotientGroup.mk 1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m').subgroupOf (LocalIntegralGL₂ x n)) 1
  unfold rep
  rw [hh, one_mul]
  have hh2 : ((h : LocalIntegralGL₂ x n) : x.G n) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m' := Subgroup.mem_subgroupOf.1 h.2
  have e : a * (a * ((h : LocalIntegralGL₂ x n) : x.G n))⁻¹ = 1 * (a * ((h : LocalIntegralGL₂ x n) : x.G n)⁻¹ * a⁻¹) := by group
  rw [e, Units.val_mul, Units.val_one, Pc_mul_congruence_iff _ (hc _ (inv_mem hh2))]
  exact Pc_one_matrix m

end ArtinGaloisProofs.z6dec
