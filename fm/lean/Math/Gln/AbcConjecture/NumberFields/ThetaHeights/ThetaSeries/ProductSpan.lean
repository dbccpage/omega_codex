module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Summable
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Shift

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private theorem hasSum_prod_fin {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, ihs⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 ihs]
      exact (summable_mul_of_summable_norm h0 ihs).hasSum
    have hs := Summable.mul_norm h0 ihs
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have hprod : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have hfun : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext hprod
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (hprod p)
    exact ⟨e.hasSum_iff.mp (hfun ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

private def productExponent {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c V : Fin m → Fin g → ℂ) : ℂ :=
  Real.pi * I * ∑ i, V i ⬝ᵥ τ *ᵥ V i + 2 * Real.pi * I * ∑ i, V i ⬝ᵥ c i -
    Real.pi * I * ((m : ℂ)⁻¹ * ((∑ i, V i) ⬝ᵥ τ *ᵥ ∑ i, V i))

private theorem prod_thetaTerm_eq {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Fin m → Fin g → ℂ) (v : Fin m → Fin g → ℝ) :
    ∏ i, thetaTerm τ (fun j => z j + c i j) (v i) =
      exp (productExponent τ c fun i j => (v i j : ℂ)) *
        thetaTerm ((m : ℂ)⁻¹ • τ) z fun j => ∑ i, v i j := by
  have hW : (fun j => ((∑ i, v i j : ℝ) : ℂ)) = ∑ i, fun j => (v i j : ℂ) := by
    funext j
    simp [Finset.sum_apply]
  have hz : ∀ i, (fun j => z j + c i j) = z + c i := fun i => rfl
  simp only [thetaTerm, ← Complex.exp_sum, ← Complex.exp_add, hW, hz]
  congr 1
  unfold productExponent
  simp only [dotProduct_add, mul_add, Finset.sum_add_distrib, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sum_dotProduct, ← Finset.mul_sum]
  ring

private theorem productExponent_of_add {m : ℕ} (hm : m ≠ 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c V W : Fin m → Fin g → ℂ) (P : Fin g → ℂ) (hW : ∀ i, W i = V i + P) :
    productExponent τ c W = productExponent τ c V + 2 * Real.pi * I * ∑ i, P ⬝ᵥ c i := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hS : ∑ i, W i = ∑ i, V i + (m : ℂ) • P := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hQ : ∑ i, W i ⬝ᵥ τ *ᵥ W i = ∑ i, V i ⬝ᵥ τ *ᵥ V i + (∑ i, V i) ⬝ᵥ τ *ᵥ P +
      P ⬝ᵥ τ *ᵥ (∑ i, V i) + (m : ℂ) * (P ⬝ᵥ τ *ᵥ P) := by
    simp only [hW, add_dotProduct, dotProduct_add, mulVec_add, Finset.sum_add_distrib, sum_dotProduct,
      dotProduct_sum, mulVec_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hC : ∑ i, W i ⬝ᵥ c i = ∑ i, V i ⬝ᵥ c i + ∑ i, P ⬝ᵥ c i := by
    simp only [hW, add_dotProduct, Finset.sum_add_distrib]
  unfold productExponent
  rw [hS, hQ, hC]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  field_simp
  ring

private def levelKey {m M : ℕ} (β : Fin m → Characteristic g M) (x : Fin m → Fin g → ℤ) : Fin g → ℤ :=
  fun j => ∑ i, ((M : ℤ) * x i j + ((β i).1 j : ℕ))

private def diagShift {m : ℕ} (M : ℕ) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) : Fin m → Fin g → ℤ :=
  fun i j => x i j + M * k j

private def tupleVec {m M : ℕ} (β : Fin m → Characteristic g M) (x : Fin m → Fin g → ℤ) (i : Fin m) :
    Fin g → ℝ :=
  fun j => (x i j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M

private def argShift {m M : ℕ} (β : Fin m → Characteristic g M) (i : Fin m) : Fin g → ℂ :=
  fun j => (((β i).2 j : ℕ) : ℂ) / M

private def tupleCoeff {m M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (β : Fin m → Characteristic g M)
    (x : Fin m → Fin g → ℤ) : ℂ :=
  exp (productExponent τ (argShift β) fun i j => (tupleVec β x i j : ℂ))

private theorem sum_tupleVec {m M : ℕ} (hM : 0 < M) (β : Fin m → Characteristic g M)
    (x : Fin m → Fin g → ℤ) (j : Fin g) : ∑ i, tupleVec β x i j = (levelKey β x j : ℝ) / M := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  simp only [tupleVec, levelKey]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem levelKey_diagShift {m M : ℕ} (β : Fin m → Characteristic g M) (x : Fin m → Fin g → ℤ)
    (k : Fin g → ℤ) (j : Fin g) :
    levelKey β (diagShift M x k) j = levelKey β x j + ((m * M ^ 2 : ℕ) : ℤ) * k j := by
  have h : ∀ i, (M : ℤ) * (x i j + M * k j) + ((β i).1 j : ℕ) =
      ((M : ℤ) * x i j + ((β i).1 j : ℕ)) + M * M * k j := fun i => by ring
  simp only [levelKey, diagShift, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem tupleCoeff_diagShift {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (β : Fin m → Characteristic g M) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) :
    tupleCoeff τ β (diagShift M x k) = tupleCoeff τ β x := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hint : ∑ i, (fun j => (M : ℂ) * k j) ⬝ᵥ argShift β i =
      ((∑ i, ∑ j, k j * ((β i).2 j : ℕ) : ℤ) : ℂ) := by
    simp only [dotProduct, argShift]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  unfold tupleCoeff
  rw [productExponent_of_add hm.ne' τ (argShift β) (fun i j => (tupleVec β x i j : ℂ)) _
    (fun j => (M : ℂ) * k j) fun i => ?_]
  · rw [hint, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * I), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · funext j
    simp only [tupleVec, diagShift, Pi.add_apply]
    push_cast
    ring

private def residueFin {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private theorem residueFin_cast {N : ℕ} (hN : 0 < N) (x : ℤ) : ((residueFin hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private theorem emod_eq_of_fin {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) % N = (u : ℕ) := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.2)]

private theorem ediv_eq_of_fin {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) / N = k := by
  have hN : (N : ℤ) ≠ 0 := by
    have := u.pos
    omega
  rw [Int.add_mul_ediv_left _ _ hN, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast u.2), zero_add]

private def fibreEquiv {m M : ℕ} (hN : 0 < m * M ^ 2) (β : Fin m → Characteristic g M)
    (u : Fin g → Fin (m * M ^ 2)) :
    {x // levelKey β x = fun j => ((u j : ℕ) : ℤ)} × (Fin g → ℤ) ≃
      ((fun x j => residueFin hN (levelKey β x j)) ⁻¹' {u} : Set (Fin m → Fin g → ℤ)) where
  toFun p := ⟨diagShift M p.1.1 p.2, by
    refine Set.mem_preimage.2 (Set.mem_singleton_iff.2 (funext fun j => Fin.ext ?_))
    have h : ((residueFin hN (levelKey β (diagShift M p.1.1 p.2) j) : ℕ) : ℤ) = ((u j : ℕ) : ℤ) := by
      rw [residueFin_cast, levelKey_diagShift, congrFun p.1.2 j]
      exact emod_eq_of_fin (u j) (p.2 j)
    exact_mod_cast h⟩
  invFun x := (⟨diagShift M x.1 (fun j => -(levelKey β x.1 j / (m * M ^ 2 : ℕ))), by
      funext j
      have hx : (fun j => residueFin hN (levelKey β x.1 j)) = u := x.2
      rw [levelKey_diagShift, ← congrFun hx j, residueFin_cast, Int.emod_def]
      ring⟩,
    fun j => levelKey β x.1 j / (m * M ^ 2 : ℕ))
  left_inv p := by
    obtain ⟨⟨x, hx⟩, k⟩ := p
    have hq : ∀ j, levelKey β (diagShift M x k) j / (m * M ^ 2 : ℕ) = k j := fun j => by
      rw [levelKey_diagShift, congrFun hx j]
      exact ediv_eq_of_fin (u j) (k j)
    refine Prod.ext (Subtype.ext ?_) (funext hq)
    funext i j
    simp only [diagShift, hq]
    ring
  right_inv x := Subtype.ext (by
    funext i j
    simp only [diagShift]
    ring)

private theorem siegel_inv_smul {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Siegel ((m : ℂ)⁻¹ • τ) := by
  have hc : (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hmap : ((m : ℂ)⁻¹ • τ).map Complex.im = (m : ℝ)⁻¹ • τ.map Complex.im := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hc, smul_eq_mul,
      Complex.im_ofReal_mul, smul_eq_mul]
  refine ⟨hτ.1.smul _, ?_⟩
  rw [hmap]
  exact hτ.2.smul (by positivity)

theorem exists_prod_levelMoment_eq_sum {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (β : Fin m → Characteristic g M) :
    ∃ l : (Fin g → Fin (m * M ^ 2)) → ℂ, ∀ z : Fin g → ℂ, ∏ i, levelMoment 0 M τ z (β i) =
      ∑ u, l u * classMoment 0 (m * M) ((m : ℂ)⁻¹ • τ) (fun j => ((u j : ℕ) : ℝ) / M) z := by
  classical
  have hN : 0 < m * M ^ 2 := by positivity
  refine ⟨fun u => ∑' x : {x // levelKey β x = fun j => ((u j : ℕ) : ℤ)}, tupleCoeff τ β x.1, fun z => ?_⟩
  have hτm := siegel_inv_smul hm hτ
  obtain ⟨hsum, hnorm⟩ := hasSum_prod_fin m
    (fun i (n : Fin g → ℤ) => thetaTerm τ (fun j => z j + argShift β i j)
      fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M)
    fun i => (summable_norm_thetaMoment 0 hτ (fun j => (((β i).1 j : ℕ) : ℝ) / M)
      (fun j => z j + argShift β i j)).congr fun n => by simp [monomialWeight]
  have hsum' : HasSum (fun x => ∏ i, thetaTerm τ (fun j => z j + argShift β i j) (tupleVec β x i))
      (∏ i, ∑' n : Fin g → ℤ, thetaTerm τ (fun j => z j + argShift β i j)
        fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M) := hsum
  have hnorm' : Summable fun x =>
      ‖∏ i, thetaTerm τ (fun j => z j + argShift β i j) (tupleVec β x i)‖ := hnorm
  have hA : ∀ x, ∏ i, thetaTerm τ (fun j => z j + argShift β i j) (tupleVec β x i) =
      tupleCoeff τ β x * thetaTerm ((m : ℂ)⁻¹ • τ) z fun j => (levelKey β x j : ℝ) / M := fun x => by
    rw [prod_thetaTerm_eq]
    congr 2
    funext j
    exact sum_tupleVec hM β x j
  have hL : ∏ i, levelMoment 0 M τ z (β i) = ∏ i, ∑' n : Fin g → ℤ,
      thetaTerm τ (fun j => z j + argShift β i j) fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M := by
    simp only [levelMoment, thetaMoment, monomialWeight, Multiset.map_zero, Multiset.prod_zero, one_mul,
      argShift]
  rw [hL, (hsum'.tsum_fiberwise fun x j => residueFin hN (levelKey β x j)).unique (hasSum_fintype _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (fibreEquiv hN β u).tsum_eq]
  have hT : Summable fun k : Fin g → ℤ =>
      ‖thetaTerm ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M + ((m * M : ℕ) : ℝ) * k j‖ :=
    (summable_norm_classMoment 0 (by positivity : 0 < m * M) hτm (fun j => ((u j : ℕ) : ℝ) / M) z).congr fun k => by
      simp [monomialWeight]
  have hne : thetaTerm ((m : ℂ)⁻¹ • τ) z (fun j => ((u j : ℕ) : ℝ) / M) ≠ 0 := Complex.exp_ne_zero _
  have hG : Summable fun x : {x // levelKey β x = fun j => ((u j : ℕ) : ℤ)} => ‖tupleCoeff τ β x.1‖ := by
    refine ((hnorm'.comp_injective Subtype.val_injective).div_const
      ‖thetaTerm ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M‖).congr fun x => ?_
    have hx : (fun j => (levelKey β x.1 j : ℝ) / M) = fun j => ((u j : ℕ) : ℝ) / M := by
      funext j
      rw [congrFun x.2 j]
      push_cast
      rfl
    simp only [Function.comp_apply, hA, hx, norm_mul]
    rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 hne), mul_one]
  unfold classMoment
  simp only [monomialWeight, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [tsum_mul_tsum_of_summable_norm hG hT]
  refine tsum_congr fun p => ?_
  show ∏ i, thetaTerm τ (fun j => z j + argShift β i j) (tupleVec β (diagShift M p.1.1 p.2) i) = _
  rw [hA, tupleCoeff_diagShift hm hM]
  congr 2
  funext j
  rw [levelKey_diagShift, congrFun p.1.2 j]
  have hMr : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end AbcNumberFields.ThetaHeights
