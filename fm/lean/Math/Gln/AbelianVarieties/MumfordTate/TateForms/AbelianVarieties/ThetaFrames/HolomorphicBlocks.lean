import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.ThetaJetDifferentiable
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.DerivationBaseChange

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

namespace Je

theorem blk_mul (a b c d a' b' c' d' : Mat ℂ g) : blk a b c d * blk a' b' c' d'
    = blk (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  simp only [blk, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
theorem blk_smul (t : ℂ) (a b c d : Mat ℂ g) : t • blk a b c d = blk (t • a) (t • b) (t • c) (t • d) := by
  rw [blk, blk, ← fromBlocks_smul]; rfl
theorem blk_one : blk 1 0 0 1 = (1 : Mat ℂ (g + g)) := by simp [blk]
theorem blk_tr (a b c d : Mat ℂ g) : (blk a b c d)ᵀ = blk aᵀ cᵀ bᵀ dᵀ := by
  rw [blk, blk, transpose_reindex, fromBlocks_transpose]
theorem blk_inj {a b c d a' b' c' d' : Mat ℂ g} (h : blk a b c d = blk a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := fromBlocks_inj.1 ((reindex _ _).injective h)
theorem blk_ex (T : Mat ℂ (g + g)) : ∃ a b c d, T = blk a b c d :=
  ⟨_, _, _, _, (Equiv.symm_apply_eq _).1 (fromBlocks_toBlocks _).symm⟩
theorem two_mul_pi_mul_I_ne_zero₃ : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
theorem frame_mul_inverseFrame (Ω : Mat ℂ g) : O₀ Ω * InversePeriodBlockMatrix Ω = 1 := by
  rw [O₀, InversePeriodBlockMatrix, blk_mul, ← blk_one]
  generalize_proofs
  have := two_mul_pi_mul_I_ne_zero₃
  generalize (2 * Real.pi * I : ℂ) = t at this
  simp [smul_smul, this]
theorem periodMatrix_mulVec (Ω : Mat ℂ g) (x : Fin (g + g) → ℂ) : NormalizedPeriodMatrix Ω *ᵥ x = Ω *ᵥ fs x + sn x := by
  ext i
  simp [-Fin.natAdd_eq_addNat, NormalizedPeriodMatrix, mulVec, dotProduct, Fin.sum_univ_add, Pi.single_apply, fs, sn]
theorem blk_vec (a b c d : Mat ℂ g) (x : Fin (g + g) → ℂ) :
    fs (blk a b c d *ᵥ x) = a *ᵥ fs x + b *ᵥ sn x ∧ sn (blk a b c d *ᵥ x) = c *ᵥ fs x + d *ᵥ sn x := by
  constructor <;> ext i <;> simp [-Fin.natAdd_eq_addNat, blk, mulVec, dotProduct, Fin.sum_univ_add, fs, sn]

theorem act_eq (h : Act β Ω u A) : NormalizedPeriodMatrix Ω * β.map ((↑) : ℤ → ℂ) = A * NormalizedPeriodMatrix u := h.2.2.2
theorem act_blk (hβ : IsSymplecticMatrix β) (h : Act β Ω u A) : ∃ b D : Mat ℂ g, (Aᵀ * b).IsSymm ∧ D * Aᵀ = 1 ∧
    β.map (↑) * InversePeriodBlockMatrix u = InversePeriodBlockMatrix Ω * blk A 0 (-(2 * Real.pi * I) • b) D ∧
    ∀ x, fs (β.map (↑) *ᵥ x) = D *ᵥ fs x + b *ᵥ NormalizedPeriodMatrix u *ᵥ x := by
  obtain ⟨hΩ, hu⟩ := And.intro h.1 h.2.1
  have e := act_eq h
  have s : IsSymplecticMatrix (β.map ((↑) : ℤ → ℂ)) := hβ.map (Int.castRingHom ℂ)
  obtain ⟨a, b, c, d, hb⟩ := blk_ex (β.map (↑))
  rw [hb] at s e ⊢
  have v : ∀ x y, (Ω * a + c) *ᵥ x + (Ω * b + d) *ᵥ y = (A * u) *ᵥ x + A *ᵥ y := fun x y => by
    have := congrArg (· *ᵥ Fin.append x y) e
    simp only [← mulVec_mulVec, periodMatrix_mulVec, blk_vec, mulVec_add, add_mulVec,
      show fs (Fin.append x y) = x from funext (Fin.append_left _ _),
      show sn (Fin.append x y) = y from funext (Fin.append_right _ _)] at this ⊢
    rw [← this]; abel
  have e1 : Ω * a + c = A * u := ext_iff_mulVec.2 fun x => by simpa using v x 0
  have e2 : Ω * b + d = A := ext_iff_mulVec.2 fun x => by simpa using v 0 x
  rw [IsSymplecticMatrix, blk_tr, show StandardAlternatingMatrix₂ ℂ g = blk 0 1 (-1) 0 from rfl, blk_mul, blk_mul] at s
  obtain ⟨-, s1, -, s2⟩ := blk_inj s
  simp only [mul_zero, mul_one, mul_neg, zero_add, add_zero, neg_mul] at s1 s2
  have t : Aᵀ = bᵀ * Ω + dᵀ := by rw [← e2, transpose_add, transpose_mul, hΩ.1.eq]
  have sy : Aᵀ * b = bᵀ * A := by
    rw [t, ← e2, add_mul, mul_add, mul_assoc, neg_add_eq_zero.1 s2]
  have i : Aᵀ * (a - b * u) = 1 := by
    have := congrArg transpose s1
    simp only [transpose_add, transpose_neg, transpose_mul, transpose_transpose, transpose_one] at this
    rw [mul_sub, ← mul_assoc, sy, mul_assoc, ← e1, t, ← this]; noncomm_ring
  refine ⟨b, a - b * u, by rw [IsSymm, transpose_mul, transpose_transpose, sy], mul_eq_one_comm.1 i,
    ?_, fun x => ?_⟩
  · rw [InversePeriodBlockMatrix, InversePeriodBlockMatrix, blk_mul, blk_mul, eq_sub_of_add_eq' e1, eq_sub_of_add_eq' e2]
    have := two_mul_pi_mul_I_ne_zero₃
    generalize (2 * Real.pi * I : ℂ) = t at this
    congr 1 <;> simp [smul_smul, this, smul_sub, mul_sub, sub_mul, mul_assoc] <;> abel
  · simp only [blk_vec, periodMatrix_mulVec, sub_mulVec, mulVec_add, mulVec_mulVec]; abel

theorem partialDeriv_comp_mulVec {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (A : Mat ℂ g) :
    Differentiable ℂ (fun v => f (A *ᵥ v)) ∧
      ∀ k z, pd k (fun v => f (A *ᵥ v)) z = ∑ j, pd j f (A *ᵥ z) * A j k := by
  have := fun z => (hf (A *ᵥ z)).hasFDerivAt.comp z
    (LinearMap.toContinuousLinearMap A.mulVecLin).hasFDerivAt
  refine ⟨fun z => (this z).differentiableAt, fun k z => ?_⟩
  refine (congrArg (· (Pi.single k 1)) (this z).fderiv).trans ?_
  simp only [pd, mul_comm _ (A _ k), ← smul_eq_mul, ← map_smul, ← map_sum]
  refine congrArg (fderiv ℂ f (A *ᵥ z)) (funext fun i => ?_)
  simp [Pi.single_apply]
theorem partialDeriv_sum_mul_const {G : Fin g → (Fin g → ℂ) → ℂ} (hG : ∀ j, Differentiable ℂ (G j)) (B : Fin g → ℂ) (k z) :
    pd k (fun v => ∑ j, G j v * B j) z = ∑ j, pd k (G j) z * B j := by
  rw [pd, (HasFDerivAt.fun_sum fun j _ => (hG j z).hasFDerivAt.mul_const (B j)).fderiv]
  simp [pd, mul_comm]
theorem partialDeriv_const_mul_of_differentiable (c : ℂ) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (k) :
    pd k (fun v => c * f v) = fun v => c * pd k f v := funext fun z => by
  rw [pd, fderiv_const_mul (hf z)]; rfl

theorem jets_move {Q : Mat ℂ g} (hQ : Q.IsSymm) (hΩ : Sieg Ω) (hu : Sieg u) {p p' : FactorCharacteristic g} {c : ℂ}
    (e : ∀ v, c * p'.1 * hth u p'.2 v = p.1 * (exp (v ⬝ᵥ Q *ᵥ v) * hth Ω p.2 (A *ᵥ v))) :
    c * jt u p' [] = jt Ω p [] ∧ (∀ k, c * jt u p' [k] = ∑ j, jt Ω p [j] * A j k) ∧
      ∀ l k, c * jt u p' [l, k] = ∑ j, (∑ i, jt Ω p [i, j] * A i l) * A j k + 2 * Q l k * jt Ω p [] := by
  have f0 := partialDeriv_comp_mulVec (f := hth Ω p.2) (fold_diff hΩ _ []) A
  have f1 := fun j => partialDeriv_comp_mulVec (f := pd j (hth Ω p.2)) (fold_diff hΩ _ [j]) A
  have E : Differentiable ℂ fun v => exp (v ⬝ᵥ Q *ᵥ v) := fun v =>
    (analyticEverywhere_quadraticForm Q v).differentiableAt.cexp
  have Li : ∀ k, Differentiable ℂ fun v => (Q *ᵥ v) k := fun k v => (analyticEverywhere_mulVec Q k v).differentiableAt
  have e1 : ∀ k v, c * p'.1 * pd k (hth u p'.2) v = p.1 * (exp (v ⬝ᵥ Q *ᵥ v) * (((Q *ᵥ v) k + (Q *ᵥ v) k)
      * hth Ω p.2 (A *ᵥ v) + ∑ j, pd j (hth Ω p.2) (A *ᵥ v) * A j k)) := fun k v => by
    have := congrArg (pd k · v) (funext e)
    simp only [partialDeriv_const_mul_of_differentiable _ (f := hth u p'.2) (fold_diff hu _ []), partialDeriv_const_mul_of_differentiable _ (E.fun_mul f0.1),
      partialDeriv_mul (E v) (f0.1 v), partialDeriv_exp_quadraticForm hQ, f0.2] at this
    rw [this]; ring
  refine ⟨by simpa [jt, mul_assoc] using e 0,
    fun k => by simpa [jt, mul_assoc, Finset.mul_sum] using e1 k 0, fun l k => ?_⟩
  have := congrArg (pd l · 0) (funext (e1 k))
  have a := ((Li k).fun_add (Li k)).fun_mul f0.1
  have b : Differentiable ℂ fun v => ∑ j, pd j (hth Ω p.2) (A *ᵥ v) * A j k :=
    .fun_sum fun j _ => (f1 j).1.mul_const _
  simp only [partialDeriv_const_mul_of_differentiable _ (f := pd k (hth u p'.2)) (fold_diff hu _ [k]), partialDeriv_const_mul_of_differentiable _ (E.fun_mul (a.fun_add b)),
    partialDeriv_mul (E 0) (a.fun_add b 0), partialDeriv_add (a 0) (b 0), partialDeriv_exp_quadraticForm hQ,
    partialDeriv_mul ((Li k).fun_add (Li k) 0) (f0.1 0), partialDeriv_add (Li k 0) (Li k 0), partialDeriv_mulVec,
    partialDeriv_sum_mul_const (fun j => (f1 j).1), fun j => (f1 j).2, hQ.apply l k] at this
  simp only [jt, List.foldr_cons, List.foldr_nil, ← mul_assoc c, this, mul_assoc p.1, ← Finset.mul_sum]
  simp; ring

theorem eval_smul {σ : Type} {κ : ℕ} {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous κ) (t : ℂ) (x) :
    MvPolynomial.eval (fun i => t * x i) P = t ^ κ * MvPolynomial.eval x P := by
  simp only [MvPolynomial.eval_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i ∈ m.support, m i = κ := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.1 hm)
  rw [this]; ring

theorem hc (c : ℂ) : HolS fun _ : Mat ℂ g => c := fun _ _ _ _ _ _ => differentiableOn_const _
theorem hm {F G : Mat ℂ g → ℂ} (h : HolS F) (h' : HolS G) : HolS fun Ω => F Ω * G Ω :=
  fun d X Φ o s t => (h d X Φ o s t).mul (h' d X Φ o s t)
theorem hs {F G : Mat ℂ g → ℂ} (h : HolS F) (h' : HolS G) : HolS fun Ω => F Ω - G Ω :=
  fun d X Φ o s t => (h d X Φ o s t).sub (h' d X Φ o s t)
theorem hp {F : Mat ℂ g → ℂ} (h : HolS F) (n : ℕ) : HolS fun Ω => F Ω ^ n :=
  fun d X Φ o s t => (h d X Φ o s t).pow n
theorem hS {ι : Type} [Fintype ι] {F : ι → Mat ℂ g → ℂ} (h : ∀ i, HolS (F i)) :
    HolS fun Ω => ∑ i, F i Ω := fun d X Φ o s t => .fun_sum fun i _ => h i d X Φ o s t
theorem hP {ι : Type} (S : Finset ι) {F : ι → Mat ℂ g → ℂ} (h : ∀ i, HolS (F i)) :
    HolS fun Ω => ∏ i ∈ S, F i Ω := by
  simpa only [Finset.prod_fn] using
    Finset.prod_induction (s := S) F HolS (fun _ _ => hm) (hc 1) fun i _ => h i
theorem hD {F : Mat ℂ g → Mat ℂ g} (h : ∀ i j, HolS (F · i j)) : HolS fun Ω => (F Ω).det := by
  simp only [det_apply']
  exact hS fun σ => hm (hc _) (hP _ fun i => h _ _)
theorem hB {a b c d : Mat ℂ g → Mat ℂ g} (ha : ∀ i j, HolS (a · i j)) (hb : ∀ i j, HolS (b · i j))
    (hc : ∀ i j, HolS (c · i j)) (hd : ∀ i j, HolS (d · i j)) (i j) :
    HolS fun Ω => blk (a Ω) (b Ω) (c Ω) (d Ω) i j := by
  simp only [blk, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
  exacts [ha i j, hb i j, hc i j, hd i j]

end Je
end MumfordTateTateForms.AH
