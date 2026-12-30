import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.GaloisRepresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CoboundaryInflationAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFieldsProofs.TwoBlockLinking Polynomial Matrix
variable {n : ℕ} {k : Type} [Field k] (C : Cut n)

theorem c_spec : (C.c = 0 ∧ C.edge = C.k) ∨ (C.c = C.k' + 1 ∧ C.edge = C.k' ∧ C.c + C.k = n) := by
  have := C.sum
  cases h : C.first
  · right; simp [Cut.c, Cut.edge, h]; omega
  · left; simp [Cut.c, Cut.edge, h]

theorem side_of_btw {i m l : Fin (n + 1)} (hb : i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) (h : InCutBlock C i ↔ InCutBlock C l) :
    InCutBlock C m ↔ InCutBlock C i := by
  have := C.sum
  have := i.2; have := l.2; have := m.2
  simp only [InCutBlock, Fin.le_def] at *
  rcases c_spec C with ⟨hc, -⟩ | ⟨hc, -, hn⟩ <;> constructor <;> intro <;> constructor <;> omega

theorem side_edge {j : Fin n} (hj : j.1 ≠ C.edge) : InCutBlock C j.castSucc ↔ InCutBlock C j.succ := by
  have := C.sum
  have := j.2
  simp only [InCutBlock, Fin.val_castSucc, Fin.val_succ]
  rcases c_spec C with ⟨hc, he⟩ | ⟨hc, he, hn⟩ <;> constructor <;> intro <;> constructor <;> omega

theorem not_side_edge : ¬ (InCutBlock C (edgeIndex C).castSucc ↔ InCutBlock C (edgeIndex C).succ) := by
  have := C.sum
  have he : (edgeIndex C).1 = C.edge := rfl
  simp only [InCutBlock, Fin.val_castSucc, Fin.val_succ, he]
  rcases c_spec C with ⟨hc, h⟩ | ⟨hc, h, hn⟩ <;> intro hi
  · have := hi.1 ⟨by omega, by omega⟩; omega
  · have := hi.2 ⟨by omega, by omega⟩; omega

def HasZeroBlockPart (a : MatrixVectorAlgebra n k) : Prop :=
  (∀ i l, (InCutBlock C i ↔ InCutBlock C l) → a.y i l = 0) ∧ ∀ j : Fin n, j.1 ≠ C.edge → a.u j = 0

abbrev U : MatrixVectorAlgebra n k := (basisH C (k := k) (.inr (.inr ()))).1

theorem U_y (i l : Fin (n + 1)) : (U C : MatrixVectorAlgebra n k).y i l = if i = l ∧ ¬ InCutBlock C i then 1 else 0 := by
  simp only [U, basisH, MatrixVectorAlgebra.sum_y, Matrix.sum_apply]
  rw [Fintype.sum_eq_single i]
  · by_cases h : InCutBlock C i <;> simp [h, MatrixVectorAlgebra.e, Matrix.single_apply]
  · intro m hm
    by_cases h : InCutBlock C m <;> simp [h, MatrixVectorAlgebra.e, Matrix.single_apply, hm]

theorem U_u : (U C : MatrixVectorAlgebra n k).u = 0 := by
  funext j
  simp only [U, basisH, MatrixVectorAlgebra.sum_u, Finset.sum_apply]
  exact Finset.sum_eq_zero fun m _ => by by_cases h : InCutBlock C m <;> simp [h, MatrixVectorAlgebra.e]

theorem HasZeroBlockPart.add {C : Cut n} {a b : MatrixVectorAlgebra n k} (ha : HasZeroBlockPart C a) (hb : HasZeroBlockPart C b) : HasZeroBlockPart C (a + b) :=
  ⟨fun i l h => by simp [ha.1 i l h, hb.1 i l h], fun j h => by simp [ha.2 j h, hb.2 j h]⟩
theorem HasZeroBlockPart.smul {C : Cut n} {a : MatrixVectorAlgebra n k} (ha : HasZeroBlockPart C a) (r : k) : HasZeroBlockPart C (r • a) :=
  ⟨fun i l h => by simp [ha.1 i l h], fun j h => by simp [ha.2 j h]⟩

theorem HasZeroBlockPart.mul {C : Cut n} {a : MatrixVectorAlgebra n k} (ha : HasZeroBlockPart C a) (x : MatrixVectorAlgebra n k) : HasZeroBlockPart C (x * a) ∧ HasZeroBlockPart C (a * x) := by
  refine ⟨⟨fun i l h => ?_, fun j h => ?_⟩, ⟨fun i l h => ?_, fun j h => ?_⟩⟩
  · rw [MatrixVectorAlgebra.mul_y, orderMul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [cst_zero]
    split_ifs with hb
    · rw [ha.1 m l (by rw [side_of_btw C hb h, h]), mul_zero]
    · simp
  · rw [MatrixVectorAlgebra.mul_u, ha.1 _ _ (side_edge C h), ha.1 _ _ Iff.rfl, ha.2 j h]; simp
  · rw [MatrixVectorAlgebra.mul_y, orderMul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [cst_zero]
    split_ifs with hb
    · rw [ha.1 i m (side_of_btw C hb h).symm, mul_zero, zero_mul]
    · simp
  · rw [MatrixVectorAlgebra.mul_u, ha.1 _ _ (side_edge C h).symm, ha.1 _ _ Iff.rfl, ha.2 j h]; simp

theorem Zr_commutator (x : MatrixVectorAlgebra n k) : HasZeroBlockPart C (x * U C - U C * x) := by
  refine ⟨fun i l h => ?_, fun j h => ?_⟩
  · simp only [MatrixVectorAlgebra.sub_y, MatrixVectorAlgebra.mul_y, Matrix.sub_apply, orderMul_apply]
    rw [Fintype.sum_eq_single l fun m hm => by simp [U_y, hm],
      Fintype.sum_eq_single i fun m hm => by simp [U_y, Ne.symm hm]]
    by_cases hi : InCutBlock C i
    · simp [U_y, hi, h.1 hi]
    · simp [U_y, hi, mt h.2 hi]
  · have hs := side_edge C h
    have ne := (Fin.castSucc_lt_succ (i := j)).ne
    simp only [MatrixVectorAlgebra.sub_u, Pi.sub_apply, MatrixVectorAlgebra.mul_u, U_u, U_y, Pi.zero_apply]
    by_cases hi : InCutBlock C j.succ <;> simp [ne, ne.symm, hi] <;> ring

theorem mem_hMod {q : MatrixVectorAlgebra n k × k} : q ∈ hMod C k ↔ HasZeroBlockPart C (q.1 - q.2 • U C) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i l h => ?_, fun j hj => ?_⟩
    · by_cases hi : InCutBlock C i
      · simp [U_y, hi, h1 i l hi (h.1 hi)]
      · simp [U_y, hi, h2 i l hi (mt h.2 hi)]
    · simp [U_u, h3 j hj]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
    · simpa [U_y, hi] using h1 i l (iff_of_true hi hl)
    · simpa [U_y, hi, sub_eq_zero] using h1 i l (iff_of_false hi hl)
    · simpa [U_u] using h2 j hj

theorem mem_hMod_iff_hasZeroBlockPart {a : MatrixVectorAlgebra n k} : (a, (0 : k)) ∈ hMod C k ↔ HasZeroBlockPart C a := by simp [mem_hMod]

theorem hasZeroBlockPart_e {i l : Fin (n + 1)} (h : ¬ (InCutBlock C i ↔ InCutBlock C l)) : HasZeroBlockPart C (MatrixVectorAlgebra.e i l : MatrixVectorAlgebra n k) := by
  refine ⟨fun a c hac => ?_, fun j _ => by simp [MatrixVectorAlgebra.e]⟩
  simp only [MatrixVectorAlgebra.e, MatrixVectorAlgebra.mk_y, Matrix.single_apply]
  exact if_neg fun e => h (by rw [e.1, e.2]; exact hac)

theorem hasZeroBlockPart_z_edgeIndex : HasZeroBlockPart C (MatrixVectorAlgebra.z (edgeIndex C) : MatrixVectorAlgebra n k) :=
  ⟨fun _ _ _ => rfl, fun j hj => by
    simp only [MatrixVectorAlgebra.z, MatrixVectorAlgebra.mk_u, Pi.single_apply]
    exact if_neg fun e => hj (by rw [e]; rfl)⟩

theorem basisH_mem (b : IxH C) : basisH C (k := k) b ∈ hMod C k := by
  rcases b with il | u | u
  · exact (mem_hMod_iff_hasZeroBlockPart C).2 (hasZeroBlockPart_e C il.2)
  · exact (mem_hMod_iff_hasZeroBlockPart C).2 (hasZeroBlockPart_z_edgeIndex C)
  · rw [mem_hMod]
    show HasZeroBlockPart C (U C - (1 : k) • U C)
    simp [HasZeroBlockPart]

theorem coordH_basisH (b : IxH C) : coordH C (basisH C (k := k) b) = Pi.single b 1 := by
  funext a
  rcases a with a | u | u <;> rcases b with b | u' | u' <;>
    simp only [coordH, basisH, Pi.single_apply, reduceCtorEq, if_false, Sum.inl.injEq, Sum.inr.injEq]
  · simp [MatrixVectorAlgebra.e, Matrix.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]
  · rfl
  · have := U_y (k := k) C a.1.1 a.1.2
    simp only [U, basisH] at this
    rw [this, if_neg]
    rintro ⟨e, -⟩
    exact a.2 (by rw [e])
  · simp [MatrixVectorAlgebra.e]
  · simp [MatrixVectorAlgebra.z]
  · have := congrFun (U_u (k := k) C) (edgeIndex C)
    simpa only [U, basisH, Pi.zero_apply] using this
  · rfl

def coordL : (MatrixVectorAlgebra n k × k) →ₗ[k] (IxH C → k) where
  toFun := coordH C
  map_add' a b := by funext h; rcases h with il | u | u <;> simp [coordH]
  map_smul' r a := by funext h; rcases h with il | u | u <;> simp [coordH]

@[simp] theorem coordL_apply (q) : coordL C (k := k) q = coordH C q := rfl

theorem coordH_sum (v : IxH C → k) : coordH C (∑ b, v b • basisH C b) = v := by
  rw [← coordL_apply, map_sum]
  simp only [map_smul, coordL_apply, coordH_basisH]
  exact (pi_eq_sum_univ' v).symm

theorem sum_mem_hMod (v : IxH C → k) : ∑ b, v b • basisH C b ∈ hMod C k :=
  sum_mem fun b _ => Submodule.smul_mem _ _ (basisH_mem C b)

theorem eq_zero {q : MatrixVectorAlgebra n k × k} (hq : q ∈ hMod C k) (h : coordH C q = 0) : q = 0 := by
  have h0 : q.2 = 0 := congrFun h (.inr (.inr ()))
  have hz := (mem_hMod C).1 hq
  rw [h0, zero_smul, sub_zero] at hz
  refine Prod.ext (MatrixVectorAlgebra.ext (Matrix.ext fun i l => ?_) fun j => ?_) h0
  · by_cases hs : InCutBlock C i ↔ InCutBlock C l
    · exact hz.1 i l hs
    · exact congrFun h (.inl ⟨(i, l), hs⟩)
  · by_cases hj : j.1 = C.edge
    · rw [show j = edgeIndex C from Fin.ext hj]; exact congrFun h (.inr (.inl ()))
    · exact hz.2 j hj

theorem eq_expand {q : MatrixVectorAlgebra n k × k} (hq : q ∈ hMod C k) : q = ∑ b, coordH C q b • basisH C b := by
  refine sub_eq_zero.1 (eq_zero C (sub_mem hq (sum_mem_hMod C _)) ?_)
  rw [← coordL_apply, map_sub, coordL_apply, coordL_apply, coordH_sum, sub_self]

def adjointLinearMap₂ (x : MatrixVectorAlgebra n k) : (MatrixVectorAlgebra n k × k) →ₗ[k] (MatrixVectorAlgebra n k × k) where
  toFun := adL x
  map_add' a b := by simp [adL, mul_add, add_mul]
  map_smul' r a := by simp [adL]

@[simp] theorem adLL_apply_eq_adL (x : MatrixVectorAlgebra n k) (q) : adjointLinearMap₂ x q = adL x q := rfl

theorem hMat_coordH (x : MatrixVectorAlgebra n k) {q : MatrixVectorAlgebra n k × k} (hq : q ∈ hMod C k) :
    hMat C x *ᵥ coordH C q = coordH C (adL x q) := by
  conv_rhs => rw [eq_expand C hq, ← adLL_apply_eq_adL, map_sum, ← coordL_apply, map_sum]
  funext a
  simp [Matrix.mulVec, dotProduct, hMat, Finset.sum_apply, mul_comm]

theorem adL_mem_hMod (x : (MatrixVectorAlgebra n k)ˣ) {q : MatrixVectorAlgebra n k × k} (hq : q ∈ hMod C k) : adL (x : MatrixVectorAlgebra n k) q ∈ hMod C k := by
  rw [mem_hMod] at hq ⊢
  have e : (adL (x : MatrixVectorAlgebra n k) q).1 - (adL (x : MatrixVectorAlgebra n k) q).2 • U C =
      (x : MatrixVectorAlgebra n k) * (q.1 - q.2 • U C) * (↑x⁻¹ : MatrixVectorAlgebra n k) +
        q.2 • (((x : MatrixVectorAlgebra n k) * U C - U C * (x : MatrixVectorAlgebra n k)) * (↑x⁻¹ : MatrixVectorAlgebra n k)) := by
    simp only [adL, Ring.inverse_unit, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      mul_assoc, Units.mul_inv, mul_one]
    abel
  rw [e]
  exact ((hq.mul _).1.mul _).2.add (((Zr_commutator C _).mul _).2.smul _)

theorem adL_adL_eq_adL_mul (x y : (MatrixVectorAlgebra n k)ˣ) (q : MatrixVectorAlgebra n k × k) :
    adL (x : MatrixVectorAlgebra n k) (adL (y : MatrixVectorAlgebra n k) q) = adL (↑(x * y) : MatrixVectorAlgebra n k) q := by
  simp only [adL, Ring.inverse_unit]
  simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]

theorem adL_one (q : MatrixVectorAlgebra n k × k) : adL (1 : MatrixVectorAlgebra n k) q = q := by simp [adL]

section rep
variable {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k)

theorem inverse_rep (g : G) : Ring.inverse (X g) = X g⁻¹ :=
  Ring.inverse_unit (⟨X g, X g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩ : (MatrixVectorAlgebra n k)ˣ)

theorem adH_eq_adL_inv (g : G) (q : MatrixVectorAlgebra n k × k) : adH (X g) q = adL (X g⁻¹) q := by
  simp [adH, adL, inverse_rep]

theorem dual_coord (g : G) (v : IxH C → k) {q : MatrixVectorAlgebra n k × k} (hq : q ∈ hMod C k) :
    ((hMat C (X g⁻¹))ᵀ *ᵥ v) ⬝ᵥ coordH C q = v ⬝ᵥ coordH C (adH (X g) q) := by
  rw [adH_eq_adL_inv, ← hMat_coordH C _ hq, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

end rep

def fn (v : IxH C → k) : (MatrixVectorAlgebra n k × k) →ₗ[k] k where
  toFun q := v ⬝ᵥ coordH C q
  map_add' a b := by rw [← coordL_apply, map_add, dotProduct_add]; rfl
  map_smul' r a := by rw [← coordL_apply, map_smul, dotProduct_smul]; rfl

@[simp] theorem fn_apply (v : IxH C → k) (q) : fn C v q = v ⬝ᵥ coordH C q := rfl

theorem dual_ext {v w : IxH C → k} (h : ∀ q ∈ hMod C k, v ⬝ᵥ coordH C q = w ⬝ᵥ coordH C q) : v = w := by
  funext b
  have := h _ (basisH_mem C b)
  simpa [coordH_basisH] using this

theorem sq_zero {a b : MatrixVectorAlgebra n k} (ha : a.y = 0) (hb : b.y = 0) : a * b = 0 :=
  MatrixVectorAlgebra.ext (by simp [ha]) fun j => by simp [ha, hb]

theorem charpoly_eq (a : MatrixVectorAlgebra n k) : (toMat 0 a.y).charpoly = ∏ i, (X - Polynomial.C (a.y i i)) := by
  rw [Matrix.charpoly_of_upperTriangular]
  · simp only [toMat_apply, wt_self, one_mul]
  · intro i l (x : l < i)
    rw [toMat_apply, show wt (0 : Fin n → k) i l = 0 from
      Finset.prod_eq_zero (Finset.mem_univ ⟨l, by omega⟩) (if_pos ⟨le_rfl, x⟩), zero_mul]

theorem aeval_y_zero (a : MatrixVectorAlgebra n k) {P : k[X]} (h : (toMat 0 a.y).charpoly ∣ P) : (aeval a P).y = 0 := by
  have e := aeval_eq_zero_of_dvd_aeval_eq_zero h (Ot.aeval_charpoly 0 a.y)
  rw [← MatrixVectorAlgebra.toOt_eq_of, Polynomial.aeval_algHom_apply, MatrixVectorAlgebra.toOt_eq_of] at e
  exact (Ot.of (0 : Fin n → k)).injective (e.trans (map_zero _).symm)

def dg (i : Fin (n + 1)) : MatrixVectorAlgebra n k →ₐ[k] k :=
  .ofLinearMap ⟨⟨fun a => a.y i i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (Matrix.one_apply_eq i)
    fun a b => by show (a * b).y i i = a.y i i * b.y i i; rw [MatrixVectorAlgebra.mul_y, triangularAlgebraMul_zero_apply_diag]

@[simp] theorem diagEntry_apply (i : Fin (n + 1)) (a : MatrixVectorAlgebra n k) : dg i a = a.y i i := rfl

theorem diag_conj (c : (MatrixVectorAlgebra n k)ˣ) (a : MatrixVectorAlgebra n k) (i : Fin (n + 1)) :
    ((↑c⁻¹ : MatrixVectorAlgebra n k) * a * ↑c).y i i = a.y i i := by
  rw [← diagEntry_apply, map_mul, map_mul, mul_right_comm, ← map_mul, Units.inv_mul, map_one, one_mul, diagEntry_apply]

theorem pow_diag (a : MatrixVectorAlgebra n k) (m : ℕ) (i : Fin (n + 1)) : (a ^ m).y i i = a.y i i ^ m := by
  rw [← diagEntry_apply, map_pow, diagEntry_apply]

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem pow_inj (m : ℕ) : Function.Injective fun z : k => z ^ p ^ m := by
  have := iterateFrobenius_inj k p m
  intro x y h
  exact this (by simpa [iterateFrobenius_def] using h)

theorem exists_diag (a : MatrixVectorAlgebra n k) (h : Function.Injective fun i => a.y i i) :
    ∃ c : (MatrixVectorAlgebra n k)ˣ, (∀ i l, i ≠ l → ((↑c⁻¹ : MatrixVectorAlgebra n k) * a ^ p * ↑c).y i l = 0) ∧
      ∀ j, ((↑c⁻¹ : MatrixVectorAlgebra n k) * a ^ p * ↑c).u j = 0 := by
  classical
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set μ : Fin (n + 1) → k := fun i => a.y i i ^ p with hμ
  have hinj : Function.Injective μ := (pow_one p ▸ pow_inj (p := p) 1).comp h
  set P : k[X] := ∏ i, (X - Polynomial.C (a.y i i)) with hP
  set Q : k[X] := ∏ i, (X - Polynomial.C (μ i)) with hQ
  have hQ0 : aeval (a ^ p) Q = 0 := by
    have e : Q.comp (X ^ p) = P ^ p := by
      simp only [hQ, hP, Polynomial.prod_comp, sub_comp, X_comp, C_comp, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [sub_pow_char, ← Polynomial.C_pow]
    have e' : aeval (a ^ p) Q = aeval a P ^ p := by
      rw [← map_pow, ← e, Polynomial.aeval_comp, map_pow, aeval_X]
    have hN : (aeval a P).y = 0 := aeval_y_zero a (charpoly_eq a).dvd
    rw [e', show p = (p - 2) + 2 by omega, pow_add, pow_two, sq_zero hN hN, mul_zero]
  let E : Fin (n + 1) → MatrixVectorAlgebra n k := fun i => aeval (a ^ p) (Lagrange.basis Finset.univ μ i)
  have hs : Set.InjOn μ (Finset.univ : Finset (Fin (n + 1))) := hinj.injOn
  have hbE : ∀ i, a ^ p * E i = μ i • E i := by
    intro i
    have hd : Q ∣ (X - Polynomial.C (μ i)) * Lagrange.basis Finset.univ μ i := by
      refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj) fun l => dvd_iff_isRoot.2 ?_
      rcases eq_or_ne i l with rfl | hl
      · simp
      · simp [Lagrange.eval_basis_of_ne hl (Finset.mem_univ _)]
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hd hQ0
    rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at this
    exact this
  have hdE : ∀ i l, (E i).y l l = if i = l then 1 else 0 := by
    intro i l
    rw [← diagEntry_apply, ← Polynomial.aeval_algHom_apply, diagEntry_apply, pow_diag, Polynomial.coe_aeval_eq_eval]
    rcases eq_or_ne i l with rfl | hl
    · rw [if_pos rfl]; exact Lagrange.eval_basis_self hs (Finset.mem_univ i)
    · rw [if_neg hl]; exact Lagrange.eval_basis_of_ne (v := μ) hl (Finset.mem_univ l)
  let c : MatrixVectorAlgebra n k := ∑ i, E i * MatrixVectorAlgebra.e i i
  have hc : ∀ l, c.y l l = 1 := by
    intro l
    rw [← diagEntry_apply, map_sum]
    simp only [map_mul, diagEntry_apply, hdE]
    simp [MatrixVectorAlgebra.e, Matrix.single_apply]
  have hu : IsUnit c := by
    have hN : IsNilpotent (c - 1) := by
      have hP1 : (aeval (c - 1) ((X : k[X]) ^ (n + 1))).y = 0 := aeval_y_zero _ (by
        rw [charpoly_eq]; simp [hc])
      refine ⟨(n + 1) + (n + 1), ?_⟩
      rw [map_pow, aeval_X] at hP1
      rw [pow_add]; exact sq_zero hP1 hP1
    simpa using hN.isUnit_one_add
  obtain ⟨c', hc'⟩ := hu
  refine ⟨c', ?_⟩
  let d : MatrixVectorAlgebra n k := ∑ l, μ l • MatrixVectorAlgebra.e l l
  have key : a ^ p * c = c * d := by
    simp only [c, d, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, hbE, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_assoc]
    · intro l _ hl; simp [mul_assoc, MatrixVectorAlgebra.e_mul_ne hl]
    · simp
  have e : (↑c'⁻¹ : MatrixVectorAlgebra n k) * a ^ p * ↑c' = d := by
    rw [mul_assoc, hc', key, ← hc', ← mul_assoc, Units.inv_mul, one_mul]
  rw [e]
  refine ⟨fun i l hil => ?_, fun j => by simp [d, MatrixVectorAlgebra.e]⟩
  simp [d, MatrixVectorAlgebra.e, Matrix.single_apply, Matrix.sum_apply, hil]
  exact Finset.sum_eq_zero fun c _ => if_neg fun e => hil (e.1.symm.trans e.2)

theorem exists_root (a : MatrixVectorAlgebra n k) (N : ℕ) (hN : ¬ p ∣ N) (h0 : ∀ i, a.y i i ≠ 0)
    (h : ∀ i l, a.y i i ^ N = a.y l l ^ N → a.y i i = a.y l l) : ∃ F : k[X], (aeval (a ^ N) F).y = a.y := by
  classical
  have hp : p.Prime := Fact.out
  set q := p ^ (n + 1) with hq
  have hq1 : 1 < q := one_lt_pow₀ hp.one_lt (by omega)
  have hqn : n + 1 ≤ q := (Nat.lt_pow_self hp.one_lt).le
  have hco : N.Coprime q := ((hp.coprime_iff_not_dvd.2 hN).symm).pow_right _
  obtain ⟨M, -, hM⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hq1
  obtain ⟨j, hj⟩ : ∃ j, N * M = 1 + j * q := ⟨N * M / q, by
    have := Nat.mod_add_div (N * M) q
    rw [hM] at this; rw [mul_comm _ q]; exact this.symm⟩
  set s : Finset k := Finset.univ.image fun i => a.y i i with hs
  have hinj : Set.InjOn (fun z : k => (z ^ q) ^ N) s := by
    intro x hx y hy e
    simp only [hs, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    refine h i l (pow_inj (k := k) (p := p) (n + 1) ?_)
    simpa [← pow_mul, mul_comm N, hq] using e
  let R : k[X] := Lagrange.interpolate s (fun z => (z ^ q) ^ N) fun z => ((z ^ q) ^ j)⁻¹
  let S : k[X] := X ^ j * R.comp (X ^ N) - 1
  let F : k[X] := X ^ M * R.comp (X ^ q)
  let T : k[X] := ∏ z ∈ s, (X - Polynomial.C (z ^ q))
  have hroot : ∀ z ∈ s, S.IsRoot (z ^ q) := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [S, R, IsRoot, eval_sub, eval_mul, eval_pow, eval_X, eval_comp, eval_one]
    rw [Lagrange.eval_interpolate_at_node _ hinj hz, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (h0 i))), sub_self]
  have hTS : T ∣ S := by
    refine Finset.prod_dvd_of_coprime (fun x hx y hy hxy => ?_) fun z hz => dvd_iff_isRoot.2 (hroot z hz)
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun e => hxy (pow_inj (k := k) (p := p) (n + 1) e)).isUnit
  have hFG : F.comp (X ^ N) - X = X * S.comp (X ^ q) := by
    simp only [F, S, mul_comp, pow_comp, X_comp, sub_comp, one_comp, Polynomial.comp_assoc, ← pow_mul]
    rw [hj, mul_comm q N, mul_comm q j]
    ring
  have hT : T.comp (X ^ q) = (∏ z ∈ s, (X - Polynomial.C z)) ^ q := by
    simp only [T, Polynomial.prod_comp, sub_comp, X_comp, C_comp, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun z _ => by rw [hq, sub_pow_char_pow, ← Polynomial.C_pow]
  have hd : (toMat 0 a.y).charpoly ∣ F.comp (X ^ N) - X := by
    rw [charpoly_eq, hFG]
    have hd' := map_dvd (compRingHom (X ^ q)) hTS
    simp only [coe_compRingHom_apply] at hd'
    rw [hT] at hd'
    refine Dvd.dvd.mul_left (Dvd.dvd.trans ?_ hd') _
    refine Dvd.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Finset.dvd_prod_of_mem (fun z => X - Polynomial.C z)
      (Finset.mem_image_of_mem (fun i => a.y i i) (Finset.mem_univ i))) ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_dvd_pow _ hqn
  refine ⟨F, ?_⟩
  have := aeval_y_zero a hd
  rw [map_sub, Polynomial.aeval_comp, map_pow, aeval_X, MatrixVectorAlgebra.sub_y, sub_eq_zero] at this
  exact this

end ArtinAllFieldsProofs.CoboundaryInflationAlgebra
