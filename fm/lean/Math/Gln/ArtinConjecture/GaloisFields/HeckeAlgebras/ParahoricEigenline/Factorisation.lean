import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.CongruenceSubgroup
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem firstBlockProjection_mul_secondBlockProjection (i : ℕ) : FirstBlockProjection i * SecondBlockProjection i = (0 : Matrix (Fin n) (Fin n) x.K) := by
  refine Matrix.ext fun a b => ?_; rw [firstBlockProjection_mul_apply]; simp only [SecondBlockProjection, Matrix.diagonal_apply]; split_ifs <;> simp_all
theorem secondBlockProjection_mul_firstBlockProjection (i : ℕ) : SecondBlockProjection i * FirstBlockProjection i = (0 : Matrix (Fin n) (Fin n) x.K) := by
  refine Matrix.ext fun a b => ?_; rw [secondBlockProjection_mul_apply]; simp only [FirstBlockProjection, Matrix.diagonal_apply]; split_ifs <;> simp_all
theorem PP (i : ℕ) : FirstBlockProjection i * FirstBlockProjection i = (FirstBlockProjection i : Matrix (Fin n) (Fin n) x.K) := by
  refine Matrix.ext fun a b => ?_; rw [firstBlockProjection_mul_apply]; simp only [FirstBlockProjection, Matrix.diagonal_apply]; split_ifs <;> simp_all
theorem secondBlockProjection_mul_self (i : ℕ) : SecondBlockProjection i * SecondBlockProjection i = (SecondBlockProjection i : Matrix (Fin n) (Fin n) x.K) := by
  refine Matrix.ext fun a b => ?_; rw [secondBlockProjection_mul_apply]; simp only [SecondBlockProjection, Matrix.diagonal_apply]; split_ifs <;> simp_all
theorem firstBlockProjection_add_secondBlockProjection (i : ℕ) : FirstBlockProjection i + SecondBlockProjection i = (1 : Matrix (Fin n) (Fin n) x.K) := by
  refine Matrix.ext fun a b => ?_; simp only [FirstBlockProjection, SecondBlockProjection, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp_all
theorem PQ' (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) : FirstBlockProjection i * (SecondBlockProjection i * M) = 0 := by rw [← mul_assoc, firstBlockProjection_mul_secondBlockProjection, zero_mul]
theorem QP' (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) : SecondBlockProjection i * (FirstBlockProjection i * M) = 0 := by rw [← mul_assoc, secondBlockProjection_mul_firstBlockProjection, zero_mul]
theorem PP' (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) : FirstBlockProjection i * (FirstBlockProjection i * M) = FirstBlockProjection i * M := by rw [← mul_assoc, PP]
theorem QQ' (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) : SecondBlockProjection i * (SecondBlockProjection i * M) = SecondBlockProjection i * M := by rw [← mul_assoc, secondBlockProjection_mul_self]

theorem valuation_mul_entry_le {M N : Matrix (Fin n) (Fin n) x.K} {ε : WithZero (Multiplicative ℤ)}
    (hM : ∀ a b, Valued.v (M a b) ≤ ε) (hN : HasIntegralEntries₃ N) (a b : Fin n) :
    Valued.v ((M * N) a b) ≤ ε ∧ Valued.v ((N * M) a b) ≤ ε := by
  constructor <;> rw [Matrix.mul_apply] <;> refine Valuation.map_sum_le _ fun c _ => ?_ <;> rw [map_mul]
  · exact le_trans (mul_le_of_le_one_right' (hN c b)) (hM a c)
  · exact le_trans (mul_le_of_le_one_left' (hN a c)) (hM c b)

def Low (i : ℕ) (ε : WithZero (Multiplicative ℤ)) (g : GL (Fin n) x.K) : Prop :=
  SecondBlockProjection i * (g.val - 1) * FirstBlockProjection i = g.val - 1 ∧ ∀ a b, Valued.v ((g.val - 1) a b) ≤ ε

theorem low_apply {i : ℕ} {ε : WithZero (Multiplicative ℤ)} {g : GL (Fin n) x.K} (h : Low i ε g) {a b : Fin n}
    (hab : ¬ (i ≤ a.val ∧ b.val < i)) : (g.val - 1) a b = 0 := by
  rw [← h.1, mul_firstBlockProjection_apply]
  split_ifs with hb
  · rw [secondBlockProjection_mul_apply, if_pos (by omega)]
  · rfl

theorem low_inv {i : ℕ} {ε : WithZero (Multiplicative ℤ)} {g : GL (Fin n) x.K} (h : Low i ε g) :
    (g⁻¹).val = 1 - (g.val - 1) ∧ Low i ε g⁻¹ := by
  have e : (g⁻¹).val = 1 - (g.val - 1) := by
    have h2 : (g.val - 1) * (g.val - 1) = 0 := by
      rw [← h.1]; simp only [mul_assoc, PQ', mul_zero]
    have : g.val * (1 - (g.val - 1)) = 1 := by
      calc g.val * (1 - (g.val - 1)) = 1 - (g.val - 1) * (g.val - 1) := by noncomm_ring
        _ = 1 := by rw [h2, sub_zero]
    calc (g⁻¹).val = (g⁻¹).val * (g.val * (1 - (g.val - 1))) := by rw [this, mul_one]
      _ = 1 - (g.val - 1) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨e, ?_, fun a b => ?_⟩
  · rw [e, sub_sub_cancel_left, mul_neg, neg_mul, h.1]
  · rw [e, sub_sub_cancel_left, Matrix.neg_apply, Valuation.map_neg]; exact h.2 a b

theorem mem_parahoricCongruence_of_lower {i c : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {g : GL (Fin n) x.K}
    (h : Low i (Valued.v ((ϖ : x.K) ^ c)) g) : g ∈ ParahoricCongruenceSubgroup i c ϖ := by
  have hε : Valued.v ((ϖ : x.K) ^ c) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le (v_unif hu).le
  have hX : HasIntegralEntries₃ (g.val - 1) := fun a b => le_trans (h.2 a b) hε
  refine mem_parahoricCongruence_iff.2 ⟨mem_integralGL_iff_hasIntegralEntries.2 ⟨?_, ?_⟩, fun a b ha hb => ?_⟩
  · have := HasIntegralEntries₃.one.add hX; rwa [add_sub_cancel] at this
  · rw [(low_inv h).1, sub_eq_add_neg]; exact HasIntegralEntries₃.one.add hX.neg
  · have := h.2 a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (fun e => by subst e; omega), sub_zero] at this

theorem secondBlockDet_of_lower {i : ℕ} {ε : WithZero (Multiplicative ℤ)} {g : GL (Fin n) x.K} (h : Low i ε g) : secondBlockDet i g = 1 := by
  rw [← secondBlockDet_one (x := x) (n := n) (i := i)]; simp only [secondBlockDet]; congr 1
  refine Matrix.ext fun a b => ?_
  have := low_apply h (a := a.1) (b := b.1) (fun e => absurd e.2 (not_lt.2 b.2))
  rw [Matrix.sub_apply, sub_eq_zero] at this
  simpa using this

theorem secondBlockDet_blockUnipotent_mul {i : ℕ} (u : RamanujanSelberg.Blk n i → x.K) (g : GL (Fin n) x.K) : secondBlockDet i (RamanujanSelberg.uni u * g) = secondBlockDet i g := by
  have h1 : secondBlockDet i (RamanujanSelberg.uni u) = 1 := by
    rw [← secondBlockDet_one (x := x) (n := n) (i := i)]; simp only [secondBlockDet]; congr 1
    refine Matrix.ext fun a b => ?_
    simp [uni_val, RamanujanSelberg.blk, not_lt.2 a.2, Matrix.one_apply, Subtype.ext_iff]
  rw [secondBlockDet_mul _ _ (fun a c b ha hc _ => ?_), h1, one_mul]
  have : a ≠ c := fun e => by subst e; omega
  simp [uni_val, RamanujanSelberg.blk, not_lt.2 ha, this]

theorem secondBlockDet_levi_mul {i : ℕ} {g : GL (Fin n) x.K} (hg : IsLev i g) (h : GL (Fin n) x.K) :
    secondBlockDet i (g * h) = secondBlockDet i g * secondBlockDet i h :=
  secondBlockDet_mul _ _ fun a c b ha hc _ => by rw [hg a c (by omega), zero_mul]

theorem factor {i c : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {g : GL (Fin n) x.K} (hg : g ∈ ParahoricCongruenceSubgroup i c ϖ) :
    ∃ (u : RamanujanSelberg.Blk n i → x.K) (m L : GL (Fin n) x.K), (∀ p, Valued.v (u p) ≤ 1) ∧ m ∈ IntegralLeviSubgroup i ∧
      Low i (Valued.v ((ϖ : x.K) ^ c)) L ∧ g = RamanujanSelberg.uni u * m * L := by
  set P : Matrix (Fin n) (Fin n) x.K := FirstBlockProjection i with hP
  set Q : Matrix (Fin n) (Fin n) x.K := SecondBlockProjection i with hQ
  let O := x.v.adicCompletionIntegers x.F
  have hgK := mem_integralGL_iff_hasIntegralEntries.1 (mem_parahoricCongruence_iff.1 hg).1
  set D : Matrix (Fin n) (Fin n) x.K := P + Q * g.val * Q with hD
  have hDi : HasIntegralEntries₃ D := fun a b => by
    rw [hD, Matrix.add_apply, hQ, mul_secondBlockProjection_apply, secondBlockProjection_mul_apply, hP, FirstBlockProjection, Matrix.diagonal_apply]
    refine Valuation.map_add_le _ ?_ ?_ <;> split_ifs <;> first | exact hgK.1 a b | simp
  have hdet : D.det = secondBlockDet i g := by
    rw [Matrix.twoBlockTriangular_det D (fun a : Fin n => a.val < i) (fun a ha b hb => by
      rw [hD, Matrix.add_apply, hQ, mul_secondBlockProjection_apply, if_pos hb, add_zero, hP, FirstBlockProjection, Matrix.diagonal_apply_ne _ (fun e => ha (by rw [e]; exact hb))])]
    have h1 : D.toSquareBlockProp (fun a : Fin n => a.val < i) = 1 := Matrix.ext fun a b => by
      show D a.1 b.1 = _
      rw [hD, Matrix.add_apply, hQ, mul_secondBlockProjection_apply, if_pos b.2, add_zero, hP, FirstBlockProjection]
      simp [Matrix.diagonal_apply, Matrix.one_apply, a.2, Subtype.ext_iff]
    rw [h1, Matrix.det_one, one_mul, secondBlockDet]
    let e : {a : Fin n // i ≤ a.val} ≃ {a : Fin n // ¬ a.val < i} := Equiv.subtypeEquivRight fun a => not_lt.symm
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    refine Matrix.ext fun a b => ?_
    show D a.1 b.1 = g.val a.1 b.1
    rw [hD, Matrix.add_apply, hQ, mul_secondBlockProjection_apply, if_neg (not_lt.2 b.2), secondBlockProjection_mul_apply, if_neg (not_lt.2 a.2), hP, FirstBlockProjection,
      Matrix.diagonal_apply, if_neg (not_lt.2 a.2)]
    simp
  let D' : Matrix (Fin n) (Fin n) O := Matrix.of fun a b => ⟨D a b, hDi a b⟩
  have hD' : O.subtype.mapMatrix D' = D := rfl
  have hdu : IsUnit D'.det := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    show Valued.v (O.subtype D'.det) = 1
    rw [RingHom.map_det, hD', hdet]; exact valuation_secondBlockDet_eq_one hu hc hg
  set W := O.subtype.mapMatrix D'⁻¹ with hW
  have hWi : HasIntegralEntries₃ W := fun a b => (D'⁻¹ a b).2
  have hWD : W * D = 1 := by rw [hW, ← hD', ← map_mul, Matrix.nonsing_inv_mul _ hdu, map_one]
  have hDW : D * W = 1 := by rw [hW, ← hD', ← map_mul, Matrix.mul_nonsing_inv _ hdu, map_one]
  have hPD : P * D = P := by simp only [hD, hP, hQ, mul_add, PP, PQ', mul_assoc, add_zero]
  have hDP : D * P = P := by simp only [hD, hP, hQ, add_mul, PP, mul_assoc, secondBlockProjection_mul_firstBlockProjection, mul_zero, add_zero]
  have hPW : P * W = P := by rw [← hPD, mul_assoc, hDW, mul_one, hPD]
  have hWP : W * P = P := by rw [← hDP, ← mul_assoc, hWD, one_mul, hDP]
  have hQ1 : Q = 1 - P := by rw [hP, hQ, eq_sub_iff_add_eq, add_comm, firstBlockProjection_add_secondBlockProjection]
  have hR : Q * (g.val * (Q * W)) = Q := by
    calc Q * (g.val * (Q * W)) = (D - P) * W := by rw [hD]; simp only [mul_assoc, add_sub_cancel_left]
      _ = Q := by rw [sub_mul, hDW, hPW, hQ1]
  have hL : W * (Q * (g.val * Q)) = Q := by
    calc W * (Q * (g.val * Q)) = W * (D - P) := by rw [hD]; simp only [mul_assoc, add_sub_cancel_left]
      _ = Q := by rw [mul_sub, hWD, hWP, hQ1]
  set X0 := P * g.val * Q * W * Q with hX0
  let u : RamanujanSelberg.Blk n i → x.K := fun p => X0 p.1.1 p.1.2
  have hX0i : HasIntegralEntries₃ X0 := by
    have hP1 : HasIntegralEntries₃ P := fun a b => by rw [hP, FirstBlockProjection, Matrix.diagonal_apply]; split_ifs <;> simp
    have hQ1 : HasIntegralEntries₃ Q := fun a b => by rw [hQ, SecondBlockProjection, Matrix.diagonal_apply]; split_ifs <;> simp
    exact (((hP1.mul hgK.1).mul hQ1).mul hWi).mul hQ1
  have hblk : RamanujanSelberg.blk u = X0 := Matrix.ext fun a b => by
    have e1 : X0 = P * X0 * Q := by simp only [hX0, hP, hQ, mul_assoc, PP', secondBlockProjection_mul_self]
    conv_rhs => rw [e1, hQ, hP, mul_secondBlockProjection_apply, firstBlockProjection_mul_apply]
    simp only [RamanujanSelberg.blk, Matrix.of_apply, u]
    split_ifs with h h1 h2 h2 <;> first | rfl | omega
  have hu1 : ∀ p, Valued.v (u p) ≤ 1 := fun p => hX0i _ _
  set g' := (RamanujanSelberg.uni u)⁻¹ * g with hg'
  have hg'v : g'.val = g.val - X0 * g.val := by
    rw [hg', ← uni_neg, Units.val_mul, uni_val]
    have : RamanujanSelberg.blk (-u) = -X0 := Matrix.ext fun a b => by
      rw [← hblk]; simp only [RamanujanSelberg.blk, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp
    rw [this, add_mul, one_mul, neg_mul, ← sub_eq_add_neg]
  have hup : P * (g'.val * Q) = 0 := by
    rw [hg'v, sub_mul, mul_sub, sub_eq_zero]
    calc P * (g.val * Q) = P * g.val * Q * (W * (Q * (g.val * Q))) := by
          rw [hL]; simp only [hP, hQ, mul_assoc, secondBlockProjection_mul_self]
      _ = P * (X0 * g.val * Q) := by simp only [hX0, hP, hQ, mul_assoc, PP']
  have hQg : Q * g'.val = Q * g.val := by
    rw [hg'v, mul_sub]; simp only [hX0, hP, hQ, mul_assoc, QP', sub_zero]
  set X := Q * W * Q * g.val * P with hX
  have hXX : X * X = 0 := by simp only [hX, hP, hQ, mul_assoc, PQ', mul_zero]
  let L : GL (Fin n) x.K := ⟨1 + X, 1 - X,
    by rw [add_mul, one_mul, mul_sub, mul_one, hXX]; abel, by rw [sub_mul, one_mul, mul_add, mul_one, hXX]; abel⟩
  have hLX : L.val - 1 = X := add_sub_cancel_left 1 X
  have hLow : Low i (Valued.v ((ϖ : x.K) ^ c)) L := by
    refine ⟨by rw [hLX]; simp only [hX, hP, hQ, mul_assoc, QQ', PP], fun a b => ?_⟩
    rw [hLX, hX, mul_assoc, mul_assoc]
    refine (valuation_mul_entry_le (fun a b => ?_) ?_ a b).2
    · rw [hQ, hP, secondBlockProjection_mul_apply]; split_ifs with ha
      · simp
      · rw [mul_firstBlockProjection_apply]; split_ifs with hb
        · exact (mem_parahoricCongruence_iff.1 hg).2 a b (not_lt.1 ha) hb
        · simp
    · exact HasIntegralEntries₃.mul (fun a b => by rw [hQ, SecondBlockProjection, Matrix.diagonal_apply]; split_ifs <;> simp) hWi
  set m := g' * L⁻¹ with hm
  have hmJ : m ∈ ParahoricCongruenceSubgroup i c ϖ := mul_mem (mul_mem (inv_mem (blockUnipotent_mem_parahoricCongruence hu1)) hg) (inv_mem (mem_parahoricCongruence_of_lower hu hLow))
  have hg'X : g'.val * X = Q * g.val * P := by
    calc g'.val * X = P * (g'.val * X) + Q * g'.val * X := by rw [mul_assoc Q, ← add_mul, hP, hQ, firstBlockProjection_add_secondBlockProjection, one_mul]
      _ = P * (g'.val * Q) * (W * (Q * (g.val * P))) + Q * (g.val * (Q * W)) * (Q * (g.val * P)) := by
        rw [hQg]; simp only [hX, mul_assoc]
      _ = _ := by rw [hup, hR, zero_mul, zero_add, hQ, QQ', mul_assoc]
  have hmv : m.val = g'.val - Q * g.val * P := by
    rw [hm, Units.val_mul]; show g'.val * (1 - X) = _
    rw [mul_sub, mul_one, hg'X]
  have hLev : IsLev i m := lev_iff.2 (show P * m.val = m.val * P by
    have e1 : g'.val = P * g'.val * P + (Q * g'.val * P + Q * g'.val * Q) := by
      calc g'.val = (P + Q) * g'.val * (P + Q) := by rw [hP, hQ, firstBlockProjection_add_secondBlockProjection, one_mul, mul_one]
        _ = _ := by simp only [add_mul, mul_add, mul_assoc, hup]; abel
    rw [hmv, ← hQg, e1]
    simp only [hP, hQ, add_mul, mul_add, mul_assoc, sub_mul, mul_sub, PP, PP', firstBlockProjection_mul_secondBlockProjection, PQ', secondBlockProjection_mul_firstBlockProjection, QP', secondBlockProjection_mul_self, QQ',
      mul_zero, add_zero, zero_add, sub_zero]
    abel)
  refine ⟨u, m, L, hu1, mem_integralLevi_iff.2 ⟨hLev, (mem_parahoricCongruence_iff.1 hmJ).1⟩, hLow, ?_⟩
  rw [hm, hg']; group
