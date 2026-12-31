import Mathlib
section
open Polynomial
namespace UnitaryBaseChange
def UnitDet : Prop := ∀ (K : Type) [Field K] (c : K →+* K), (∀ x, c (c x) = x) → (∃ θ, c θ ≠ θ) →
  ∀ (N : ℕ) (g : (Matrix (Fin N) (Fin N) K)ˣ), 0 < N →
  (∀ X : Matrix (Fin N) (Fin N) K, g.val * ((g.val * (X.map c).transpose * g⁻¹.val).map c).transpose * g⁻¹.val = X) →
  ∀ d : K, c d * d = 1 → ∃ u : Matrix (Fin N) (Fin N) K,
    g.val * (u.map c).transpose * g⁻¹.val * u = 1 ∧ u.det = d
def ExistsEisensteinCompanion : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] (N : ℕ), 2 ≤ N → ∀ ϖ : R, Irreducible ϖ →
  ∃ C : Matrix (Fin N) (Fin N) R, (1 + C).det = 1 ∧ ∀ A : Matrix (Fin N) (Fin N) R,
    (∀ i j, A i j - C i j ∈ (IsLocalRing.maximalIdeal R) ^ 2) →
    Irreducible (((1 + A).map (algebraMap R K)).charpoly)
end UnitaryBaseChange
end
section
open Polynomial
namespace UnitaryBaseChange.EisensteinCompanionMatrix

theorem exists_charpoly_eq {R : Type} [CommRing R] [Nontrivial R] (e : R[X]) (he : e.Monic) (N : ℕ)
    (hN : e.natDegree = N) : ∃ C : Matrix (Fin N) (Fin N) R, C.charpoly = e := by
  subst hN
  have hd : (AdjoinRoot.powerBasis' he).dim = e.natDegree := AdjoinRoot.powerBasis'_dim he
  let b := (AdjoinRoot.powerBasis' he).basis.reindex (finCongr hd)
  refine ⟨Algebra.leftMulMatrix b (AdjoinRoot.root e), ?_⟩
  set C := Algebra.leftMulMatrix b (AdjoinRoot.root e) with hCdef
  have h0 : aeval C C.charpoly = 0 := Matrix.aeval_self_charpoly C
  have h1 : Algebra.leftMulMatrix b (aeval (AdjoinRoot.root e) C.charpoly) = 0 := by
    rw [← aeval_algHom_apply]; exact h0
  have h2 : aeval (AdjoinRoot.root e) C.charpoly = 0 :=
    Algebra.leftMulMatrix_injective b (by simpa using h1)
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h2
  exact eq_of_monic_of_dvd_of_natDegree_le he (Matrix.charpoly_monic C) h2 (by simp)

noncomputable def eis {R : Type} [CommRing R] (N : ℕ) (p : R) : R[X] := X ^ N + C p * (X + 1)

section
variable {R : Type} [CommRing R] {N : ℕ} (p : R)

theorem eis_deg [Nontrivial R] (hN : 2 ≤ N) : (C p * (X + 1) : R[X]).degree < (N : WithBot ℕ) := by
  have h1 : (C p * (X + 1) : R[X]).degree ≤ 1 := by
    have h : (C p * (X + 1) : R[X]) = C p * X + C p := by ring
    rw [h]; exact degree_linear_le
  refine h1.trans_lt ?_
  exact_mod_cast (by omega : 1 < N)

theorem eis_monic [Nontrivial R] (hN : 2 ≤ N) : (eis N p).Monic := monic_X_pow_add (eis_deg p hN)

theorem eis_natDegree [Nontrivial R] (hN : 2 ≤ N) : (eis N p).natDegree = N :=
  natDegree_eq_of_degree_eq_some (by
    rw [eis, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact eis_deg p hN), degree_X_pow])

theorem eis_coeff_zero (hN : 2 ≤ N) : (eis N p).coeff 0 = p := by
  have : N ≠ 0 := by omega
  simp [eis, coeff_X_pow, this.symm, coeff_one]

theorem eis_coeff_lt {n : ℕ} (hn : n < N) : ∃ b, (eis N p).coeff n = p * b :=
  ⟨(X + 1 : R[X]).coeff n, by simp [eis, coeff_X_pow, hn.ne]⟩

theorem eis_eval : (eis N p).eval (-1) = (-1) ^ N := by simp [eis]
end

theorem irr_shift {K : Type} [Field K] (f : K[X]) (hf : Irreducible f) (r : K) :
    Irreducible (f.comp (X + C r)) := by
  have := (MulEquiv.irreducible_iff (taylorEquiv r) (x := f)).2 hf
  have h : (taylorEquiv r) f = f.comp (X + C r) := taylor_apply r f
  rwa [h] at this

theorem eisCp_aux : UnitaryBaseChange.ExistsEisensteinCompanion := by
  intro R K _ _ _ _ _ _ N hN p hp
  obtain ⟨C₀, hC⟩ := exists_charpoly_eq (eis N p) (eis_monic p hN) N (eis_natDegree p hN)
  refine ⟨C₀, ?_, fun A hA => ?_⟩
  · have h1 : (eis N p).eval (-1) = ((Matrix.scalar (Fin N) (-1 : R)) - C₀).det := by
      rw [← hC, Matrix.eval_charpoly]
    have h2 : (Matrix.scalar (Fin N) (-1 : R)) - C₀ = -(1 + C₀) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, Matrix.diagonal] <;> ring
    rw [h2, Matrix.det_neg, eis_eval] at h1
    simp only [Fintype.card_fin] at h1
    have h3 : ((-1 : R) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
    calc (1 + C₀).det = ((-1 : R) ^ N * (-1) ^ N) * (1 + C₀).det := by rw [h3, one_mul]
      _ = (-1) ^ N * ((-1) ^ N * (1 + C₀).det) := by ring
      _ = 1 := by rw [← h1, h3]
  · set m := IsLocalRing.maximalIdeal R with hm
    have hmp : m = Ideal.span {p} := hp.maximalIdeal_eq
    have hpm : p ∈ m := by rw [hmp]; exact Ideal.mem_span_singleton_self p
    have hp2 : p ∉ m ^ 2 := by
      rw [hmp, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨b, hb⟩
      have h0 : p ≠ 0 := hp.ne_zero
      have h1 : p * (p * b) = p * 1 := by rw [mul_one]; nth_rw 3 [hb]; ring
      exact hp.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ h0 h1))
    have hle : m ^ 2 ≤ m := Ideal.pow_le_self (by norm_num)
    have hAC : A.map (Ideal.Quotient.mk (m ^ 2)) = C₀.map (Ideal.Quotient.mk (m ^ 2)) := by
      ext i j; exact Ideal.Quotient.eq.2 (hA i j)
    have hcp : A.charpoly.map (Ideal.Quotient.mk (m ^ 2)) = (eis N p).map (Ideal.Quotient.mk (m ^ 2)) := by
      rw [← Matrix.charpoly_map, hAC, Matrix.charpoly_map, hC]
    have hco : ∀ i, A.charpoly.coeff i - (eis N p).coeff i ∈ m ^ 2 := fun i => by
      have := congrArg (fun f => f.coeff i) hcp
      simp only [coeff_map] at this
      exact Ideal.Quotient.eq.1 this
    have hmon := Matrix.charpoly_monic A
    have hdeg : A.charpoly.natDegree = N := by simp
    have hE : A.charpoly.IsEisensteinAt m := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hmon.leadingCoeff]; exact fun h => (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 h)
      · intro n hn
        rw [hdeg] at hn
        obtain ⟨b, hb⟩ := eis_coeff_lt (N := N) p hn
        have h1 := hle (hco n)
        have h2 : (eis N p).coeff n ∈ m := by rw [hb]; exact m.mul_mem_right _ hpm
        simpa using m.add_mem h1 h2
      · intro h
        have h1 := hco 0
        rw [eis_coeff_zero p hN] at h1
        exact hp2 (by simpa using (m ^ 2).sub_mem h h1)
    have hirr : Irreducible A.charpoly :=
      hE.irreducible inferInstance hmon.isPrimitive (by rw [hdeg]; omega)
    have hK : Irreducible (A.charpoly.map (algebraMap R K)) :=
      hmon.irreducible_iff_irreducible_map_fraction_map.1 hirr
    rw [← Matrix.charpoly_map] at hK
    have h3 : (1 + A).map (algebraMap R K) = A.map (algebraMap R K) - Matrix.scalar (Fin N) (-1 : K) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, Matrix.diagonal, add_comm]
    rw [h3, Matrix.charpoly_sub_scalar]
    exact irr_shift _ hK _

end UnitaryBaseChange.EisensteinCompanionMatrix
end
section
open Matrix
namespace UnitaryBaseChange.EisensteinCompanionMatrix

section
variable {K : Type} [Field K] {N : ℕ} (c : K →+* K)

def st (M : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K := (M.map c).transpose

theorem st_mul (A B : Matrix (Fin N) (Fin N) K) : st c (A * B) = st c B * st c A := by
  simp [st, Matrix.map_mul, Matrix.transpose_mul]

theorem st_one : st c (1 : Matrix (Fin N) (Fin N) K) = 1 := by
  ext i j; by_cases h : i = j
  · subst h; simp [st]
  · simp [st, Matrix.one_apply, h, Ne.symm h]

theorem st_add (A B : Matrix (Fin N) (Fin N) K) : st c (A + B) = st c A + st c B := by
  ext i j; simp [st]

theorem st_smul (a : K) (A : Matrix (Fin N) (Fin N) K) : st c (a • A) = c a • st c A := by
  ext i j; simp [st]

theorem st_st (hc : ∀ x, c (c x) = x) (A : Matrix (Fin N) (Fin N) K) : st c (st c A) = A := by
  ext i j; simp [st, hc]

theorem st_inv_scalar (hc : ∀ x, c (c x) = x) (G H : Matrix (Fin N) (Fin N) K)
    (hHG : H * G = 1)
    (hyp : ∀ X, G * st c (G * st c X * H) * H = X) : ∃ s : K, st c H = s • H := by
  have hX : ∀ X, (G * st c H) * X * (st c G * H) = X := fun X => by
    have := hyp X
    rw [st_mul, st_mul, st_st c hc] at this
    simpa [Matrix.mul_assoc] using this
  have hQP : (st c G * H) * (G * st c H) = 1 := by
    have : st c G * st c H = 1 := by rw [← st_mul, hHG, st_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H, hHG, Matrix.one_mul, this]
  have hcomm : ∀ X, (G * st c H) * X = X * (G * st c H) := fun X => by
    calc (G * st c H) * X = (G * st c H) * X * ((st c G * H) * (G * st c H)) := by
          rw [hQP, Matrix.mul_one]
      _ = ((G * st c H) * X * (st c G * H)) * (G * st c H) := by simp only [Matrix.mul_assoc]
      _ = X * (G * st c H) := by rw [hX]
  obtain ⟨s, hs⟩ := (Matrix.mem_range_scalar_iff_commute_single' (M := G * st c H)).2
    (fun i j => (hcomm _).symm)
  refine ⟨s, ?_⟩
  have h1 : H * (G * st c H) = st c H := by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  rw [← h1, ← hs]
  ext i j
  simp [Matrix.scalar_apply, mul_comm]

theorem exists_q_ne (H : Matrix (Fin N) (Fin N) K) (hH : H ≠ 0) (θ : K) (hθ : c θ ≠ θ) :
    ∃ v : Fin N → K, (fun i => c (v i)) ⬝ᵥ (H *ᵥ v) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hH
  ext i j
  have hs : ∀ a b : Fin N, (fun k => c ((Pi.single a (1 : K) : Fin N → K) k)) = Pi.single a 1 := fun a b => by
    funext k; by_cases h : k = a
    · subst h; simp
    · simp [Pi.single_apply, h]
  have he : ∀ a b : Fin N, (Pi.single a (1 : K) : Fin N → K) ⬝ᵥ (H *ᵥ Pi.single b 1) = H a b := fun a b => by
    simp
  have hii : ∀ a, H a a = 0 := fun a => by
    have := hcon (Pi.single a 1)
    rw [hs a a, he] at this; exact this
  have exp : ∀ t : K, c t * H i j + t * H j i = 0 := fun t => by
    have h := hcon (t • Pi.single i 1 + Pi.single j 1)
    have h2 : (fun k => c ((t • (Pi.single i (1 : K) : Fin N → K) + Pi.single j 1 : Fin N → K) k))
        = c t • Pi.single i 1 + Pi.single j 1 := by
      funext k
      have := congrFun (hs i i) k
      have h' := congrFun (hs j j) k
      simp only at this h'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, this, h']
    rw [h2] at h
    simp only [add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, he, hii, smul_eq_mul] at h
    linear_combination h
  have h1 := exp 1
  have h2 := exp θ
  simp only [map_one, one_mul] at h1
  have h3 : (c θ - θ) * H i j = 0 := by linear_combination h2 - θ * h1
  simpa [sub_ne_zero.2 hθ] using h3

end

theorem unitDet_aux : UnitaryBaseChange.UnitDet := by
  intro K _ c hc ⟨θ, hθ⟩ N g hN hyp d hd
  set G := g.val with hG
  set H := g⁻¹.val with hHd
  have hHG : H * G = 1 := by simp [hG, hHd]
  have hGH : G * H = 1 := by simp [hG, hHd]
  have hyp' : ∀ X, G * st c (G * st c X * H) * H = X := hyp
  obtain ⟨s, hs⟩ := st_inv_scalar c hc G H hHG hyp'
  have hH0 : H ≠ 0 := by
    intro h0
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [h0, Matrix.zero_mul] at hHG
    exact zero_ne_one hHG
  obtain ⟨v, hv⟩ := exists_q_ne c H hH0 θ hθ
  set vb : Fin N → K := fun i => c (v i) with hvb
  set q := vb ⬝ᵥ (H *ᵥ v) with hq
  have hcq : c q = s * q := by
    have h1 : c q = v ⬝ᵥ ((H.map c) *ᵥ vb) := by
      have h0 : (⇑c ∘ (H *ᵥ v)) = (H.map c) *ᵥ vb := by
        funext i; exact RingHom.map_mulVec c H v i
      have h00 : (⇑c ∘ vb) = v := by funext i; simp [hvb, hc]
      rw [hq, RingHom.map_dotProduct, h0, h00]
    have h2 : v ⬝ᵥ ((H.map c) *ᵥ vb) = vb ⬝ᵥ (st c H *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, st, Matrix.mulVec_transpose]
    rw [h1, h2, hs, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  set W := vecMulVec v vb with hW
  have hWst : st c W = W := by
    ext i j
    simp [st, hW, vecMulVec_apply, hvb, hc, mul_comm]
  have hWHW : W * H * W = q • W := by
    rw [hW, vecMulVec_mul, vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec]
    rw [← hq]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    ring
  set l := (d - 1) / q with hl
  have e1 : l * q = d - 1 := div_mul_cancel₀ _ hv
  set m := c l * s with hm
  have e2 : m * q = c d - 1 := by
    have := congrArg c e1
    rw [map_mul, hcq, map_sub, map_one] at this
    rw [hm, ← this]; ring
  have hz : l + m + m * l * q = 0 := by
    apply mul_right_cancel₀ hv
    linear_combination (c d) * e1 + (1 + l * q) * e2 + hd
  clear_value m l
  have hstu : st c (1 + l • (W * H)) = 1 + m • (H * W) := by
    rw [st_add, st_one, st_smul, st_mul, hWst, hs, smul_mul_assoc, smul_smul, ← hm]
  have hexp : (1 + m • (H * W)) * H * (1 + l • (W * H))
      = H + (l + m + m * l * q) • (H * W * H) := by
    have h1 : H * W * H * (W * H) = q • (H * W * H) := by
      calc H * W * H * (W * H) = H * (W * H * W) * H := by simp only [Matrix.mul_assoc]
        _ = q • (H * W * H) := by rw [hWHW]; simp [Matrix.mul_assoc]
    have h2 : H * (W * H) = H * W * H := (Matrix.mul_assoc _ _ _).symm
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, add_smul, smul_smul, h1, h2,
      Matrix.one_mul, Matrix.mul_one]
    module
  refine ⟨1 + l • (W * H), ?_, ?_⟩
  · change G * st c (1 + l • (W * H)) * H * (1 + l • (W * H)) = 1
    rw [hstu, Matrix.mul_assoc G, Matrix.mul_assoc G, hexp, hz, zero_smul, add_zero, hGH]
  · have h1 : l • (W * H) = replicateCol Unit (l • v) * replicateRow Unit (vb ᵥ* H) := by
      rw [hW, vecMulVec_mul, ← vecMulVec_eq, smul_vecMulVec]
    rw [h1, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, ← Matrix.dotProduct_mulVec, smul_eq_mul]
    change 1 + l * q = d
    linear_combination e1

end UnitaryBaseChange.EisensteinCompanionMatrix
end
section
namespace UnitaryBaseChange

theorem unitDet : UnitaryBaseChange.UnitDet := EisensteinCompanionMatrix.unitDet_aux

theorem eisCp : UnitaryBaseChange.ExistsEisensteinCompanion := EisensteinCompanionMatrix.eisCp_aux

end UnitaryBaseChange
end
