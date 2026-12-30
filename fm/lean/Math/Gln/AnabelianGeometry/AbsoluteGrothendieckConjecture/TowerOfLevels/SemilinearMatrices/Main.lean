import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FormDecomposition.GaloisAction

namespace AbsoluteGrothendieck.W77.SemilinearMatrices
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
open AbsoluteGrothendieck.W77.FormDecomposition
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ α β : Type} [Group Γ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (σ : Γ →* padicAbsGaloisGroup p)

abbrev matrixGaloisTwist {m n : Type} (e : Γ) (M : Matrix m n ℂ_[p]) : Matrix m n ℂ_[p] := M.map (σ e • ·)

theorem matrixGaloisTwist_mul {l m n : Type} [Fintype m] (e : Γ) (M : Matrix l m ℂ_[p]) (N : Matrix m n ℂ_[p]) :
    matrixGaloisTwist σ e (M * N) = matrixGaloisTwist σ e M * matrixGaloisTwist σ e N :=
  Matrix.map_mul (f := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ e))

theorem semilinearMatrix_ss {m n : Type} (e e' : Γ) (M : Matrix m n ℂ_[p]) : matrixGaloisTwist σ e (matrixGaloisTwist σ e' M) = matrixGaloisTwist σ (e * e') M := by
  ext i j
  simp [galois_mul_smul]

theorem matrixGaloisTwist_one {m n : Type} (M : Matrix m n ℂ_[p]) : matrixGaloisTwist σ 1 M = M := by
  ext i j
  simp [galois_one_smul₂]

theorem semilinearMatrix_id (e : Γ) : matrixGaloisTwist σ e (1 : Matrix α α ℂ_[p]) = 1 := Matrix.map_one _ (galois_smul_zero _) (galois_smul_one _)

theorem exists_splitting_of_block_cocycle (Γ' : Subgroup Γ) [Γ'.Normal] [Γ'.FiniteIndex]
    (A : Γ → Matrix α α ℂ_[p]) (C : Γ → Matrix β α ℂ_[p]) (B : Γ → Matrix β β ℂ_[p])
    (hA : ∀ e e', A (e * e') = A e * matrixGaloisTwist σ e (A e'))
    (hC : ∀ e e', C (e * e') = C e * matrixGaloisTwist σ e (A e') + B e * matrixGaloisTwist σ e (C e'))
    (h1 : ∀ e ∈ Γ', A e = 1 ∧ B e = 1 ∧ C e = 0) :
    ∃ S : Matrix β α ℂ_[p], ∀ e, S * A e = C e + B e * matrixGaloisTwist σ e S := by
  let D : Γ → Matrix β α ℂ_[p] := fun e => C e * matrixGaloisTwist σ e (A e⁻¹)
  have hinv : ∀ e, matrixGaloisTwist σ e (A e⁻¹) * A e = 1 := fun e => by
    have := hA e e⁻¹
    rw [mul_inv_cancel, (h1 1 (one_mem _)).1] at this
    exact mul_eq_one_comm.1 this.symm
  have hD : ∀ e e', D (e * e') * A e = C e + B e * matrixGaloisTwist σ e (D e') := fun e e' => by
    have a1 : matrixGaloisTwist σ (e * e') (A (e * e')⁻¹) * A e = matrixGaloisTwist σ (e * e') (A e'⁻¹) := by
      have := congrArg (matrixGaloisTwist σ (e * e')) (hA (e * e')⁻¹ e)
      rw [matrixGaloisTwist_mul, semilinearMatrix_ss, mul_inv_cancel, matrixGaloisTwist_one] at this
      rw [← this]
      congr 2
      group
    have a2 : matrixGaloisTwist σ e (A e') * matrixGaloisTwist σ (e * e') (A e'⁻¹) = 1 := by
      rw [← semilinearMatrix_ss, ← matrixGaloisTwist_mul, ← hA, mul_inv_cancel, (h1 1 (one_mem _)).1, semilinearMatrix_id]
    simp only [D]
    rw [Matrix.mul_assoc, a1, hC, Matrix.add_mul, Matrix.mul_assoc, a2, Matrix.mul_one, matrixGaloisTwist_mul, semilinearMatrix_ss,
      Matrix.mul_assoc]
  have hq : ∀ e, ∀ g ∈ Γ', D (e * g) = D e := fun e g hg => by
    have a1 := hD e g
    have a2 := hD e 1
    simp only [D, (h1 g hg).2.2, (h1 1 (one_mem _)).2.2, Matrix.zero_mul, mul_one] at a1 a2
    have a3 := congrArg (· * matrixGaloisTwist σ e (A e⁻¹)) (a1.trans a2.symm)
    simp only [Matrix.mul_assoc, mul_eq_one_comm.1 (hinv e), Matrix.mul_one] at a3
    exact a3
  let Dq : Γ ⧸ Γ' → Matrix β α ℂ_[p] := Quotient.lift D fun a b h => by
    have := hq a _ (QuotientGroup.leftRel_apply.1 h)
    rw [mul_inv_cancel_left] at this
    exact this.symm
  haveI := Fintype.ofFinite (Γ ⧸ Γ')
  have hn : ((Fintype.card (Γ ⧸ Γ') : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨((Fintype.card (Γ ⧸ Γ') : ℕ) : ℂ_[p])⁻¹ • ∑ x, Dq x, fun e => ?_⟩
  have s1 : (∑ x, Dq x) * A e = Fintype.card (Γ ⧸ Γ') • C e + B e * matrixGaloisTwist σ e (∑ x, Dq x) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (e : Γ ⧸ Γ')) Dq, Matrix.sum_mul]
    have s2 : matrixGaloisTwist σ e (∑ x, Dq x) = ∑ x, matrixGaloisTwist σ e (Dq x) := by
      ext i j
      simp [Matrix.sum_apply, galois_smul_sum₃]
    rw [Equiv.sum_comp (Equiv.mulLeft (e : Γ ⧸ Γ')) Dq, s2, Matrix.mul_sum, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => QuotientGroup.induction_on x fun x => hD e x
  have s3 : matrixGaloisTwist σ e (((Fintype.card (Γ ⧸ Γ') : ℕ) : ℂ_[p])⁻¹ • ∑ x, Dq x) =
      ((Fintype.card (Γ ⧸ Γ') : ℕ) : ℂ_[p])⁻¹ • matrixGaloisTwist σ e (∑ x, Dq x) := by
    ext i j
    have : σ e • ((Fintype.card (Γ ⧸ Γ') : ℕ) : ℂ_[p]) = Fintype.card (Γ ⧸ Γ') :=
      map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ e)) _
    simp [galois_smul_inv, galois_smul_mul₂, this]
  rw [s3, Matrix.smul_mul, s1, Matrix.mul_smul, smul_add, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul,
    inv_mul_cancel₀ hn, one_smul]

theorem semilinearMatrix_int (Γ' : Subgroup Γ) [Γ'.Normal] [Γ'.FiniteIndex] (B : Γ → Matrix β β ℂ_[p])
    (hB : ∀ e e', B (e * e') = B e * matrixGaloisTwist σ e (B e')) (h1 : ∀ e ∈ Γ', B e = 1) :
    ∃ (Q : Matrix β β ℂ_[p]) (B' : Γ → Matrix β β ℂ_[p]), IsUnit Q.det ∧ (∀ e ∈ Γ', matrixGaloisTwist σ e Q = Q) ∧
      (∀ e i j, ‖B' e i j‖ ≤ 1) ∧ ∀ e, Q * B e = B' e * matrixGaloisTwist σ e Q := by
  obtain ⟨R, hRd⟩ : ∃ R : Γ → Matrix β β ℂ_[p], ∀ e, R e = matrixGaloisTwist σ e⁻¹ (B e) := ⟨_, fun _ => rfl⟩
  have hR : ∀ f e, matrixGaloisTwist σ e⁻¹ (R f * B e) = R (f * e) := fun f e => by
    rw [hRd, hRd, hB, matrixGaloisTwist_mul, matrixGaloisTwist_mul, semilinearMatrix_ss, semilinearMatrix_ss, _root_.mul_inv_rev, inv_mul_cancel_right]
  have hl : ∀ g ∈ Γ', ∀ e, R (g * e) = R e := fun g hg e => by
    have : R g = 1 := by rw [hRd, h1 g hg, semilinearMatrix_id]
    rw [← hR, this, Matrix.one_mul, hRd]
  have hr : ∀ g ∈ Γ', ∀ e, R (e * g) = R e := fun g hg e => by
    have := hl _ (‹Γ'.Normal›.conj_mem g hg e) e
    rwa [inv_mul_cancel_right] at this
  have hfix : ∀ g ∈ Γ', ∀ e, matrixGaloisTwist σ g (R e) = R e := fun g hg e => by
    have := hR e g⁻¹
    rwa [inv_inv, h1 _ (inv_mem hg), Matrix.mul_one, hr _ (inv_mem hg)] at this
  obtain ⟨mk, hmk⟩ : ∃ mk : (β → Γ × β) → Matrix β β ℂ_[p], ∀ s i j, mk s i j = R (s i).1 (s i).2 j :=
    ⟨fun s => Matrix.of fun i => R (s i).1 (s i).2, fun _ _ _ => rfl⟩
  have hfin : (Set.range mk).Finite := by
    refine (Set.finite_range fun s : β → (Γ ⧸ Γ') × β => mk fun i => ((s i).1.out, (s i).2)).subset ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨fun i => ((s i).1, (s i).2), Matrix.ext fun i j => ?_⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul Γ' (s i).1
    simp only [hmk]
    rw [hg, hr g g.2]
  obtain ⟨_, ⟨s, rfl⟩, hmax⟩ := Set.exists_max_image _ (fun M : Matrix β β ℂ_[p] => ‖M.det‖) hfin
    ⟨mk fun i => (1, i), Set.mem_range_self _⟩
  have hdet : (mk s).det ≠ 0 := by
    have := hmax _ (Set.mem_range_self fun i => (1, i))
    have e : mk (fun i => (1, i)) = 1 := by
      ext i j
      rw [hmk, hRd, h1 1 (one_mem _), semilinearMatrix_id]
    rw [e, Matrix.det_one, norm_one] at this
    exact norm_pos_iff.1 (zero_lt_one.trans_le this)
  have hu : IsUnit (mk s).det := hdet.isUnit
  have hco : ∀ (f : Γ) (b j : β), ‖(R f * (mk s)⁻¹) b j‖ ≤ 1 := fun f b j => by
    have e1 : (mk s).det * (R f * (mk s)⁻¹) b j = (mk (Function.update s j (f, b))).det := by
      have e2 : mk (Function.update s j (f, b)) = (mk s).updateRow j (R f b) := by
        ext i k
        by_cases h : i = j
        · subst h; simp [hmk]
        · simp [hmk, h]
      have e3 : R f b = ∑ k, (R f * (mk s)⁻¹) b k • mk s k := by
        funext k
        have := congrFun (congrFun (Matrix.nonsing_inv_mul_cancel_right (mk s) (R f) hu) b) k
        rw [← this, Matrix.mul_apply]
        simp
      rw [e2]
      conv_rhs => rw [e3]
      rw [Matrix.det_updateRow_sum, smul_eq_mul, mul_comm]
    have e4 := hmax _ (Set.mem_range_self (Function.update s j (f, b)))
    rw [← e1, norm_mul] at e4
    exact (mul_le_iff_le_one_right (norm_pos_iff.2 hdet)).1 e4
  refine ⟨mk s, fun e => matrixGaloisTwist σ e (matrixGaloisTwist σ e⁻¹ (mk s * B e) * (mk s)⁻¹), hu, fun g hg => ?_, fun e i j => ?_,
    fun e => ?_⟩
  · ext i j
    change σ g • mk s i j = _
    rw [hmk]
    exact congrFun (congrFun (hfix g hg _) _) _
  · have : (matrixGaloisTwist σ e⁻¹ (mk s * B e) * (mk s)⁻¹) i j = (R ((s i).1 * e) * (mk s)⁻¹) (s i).2 j := by
      rw [← hR, matrixGaloisTwist_mul, matrixGaloisTwist_mul]
      simp only [Matrix.mul_apply, Matrix.map_apply, hmk]
    exact ((norm_padicAbsGalois_smul _ _).trans (congrArg _ this)).trans_le (hco _ _ _)
  · rw [← matrixGaloisTwist_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hu, semilinearMatrix_ss, mul_inv_cancel, matrixGaloisTwist_one]
end

theorem exists_integral_block_cocycle_form {Γ α β : Type} [Group Γ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : Γ →* padicAbsGaloisGroup p) (Γ' : Subgroup Γ) [Γ'.Normal] [Γ'.FiniteIndex]
    (A : Γ → Matrix α α ℂ_[p]) (C : Γ → Matrix β α ℂ_[p]) (B : Γ → Matrix β β ℂ_[p])
    (hA : ∀ e e', A (e * e') = A e * (A e').map (σ e • ·)) (hB : ∀ e e', B (e * e') = B e * (B e').map (σ e • ·))
    (hC : ∀ e e', C (e * e') = C e * (A e').map (σ e • ·) + B e * (C e').map (σ e • ·))
    (h1 : ∀ e ∈ Γ', A e = 1 ∧ B e = 1 ∧ C e = 0) :
    ∃ (Y : Matrix β α ℂ_[p]) (Q : Matrix β β ℂ_[p]) (B' : Γ → Matrix β β ℂ_[p]), IsUnit Q.det ∧
      (∀ e ∈ Γ', Y.map (σ e • ·) = Y ∧ Q.map (σ e • ·) = Q) ∧ (∀ e i j, ‖B' e i j‖ ≤ 1) ∧
      ∀ e, Y * A e + Q * C e = B' e * Y.map (σ e • ·) ∧ Q * B e = B' e * Q.map (σ e • ·) := by
  obtain ⟨S, hS⟩ := exists_splitting_of_block_cocycle σ Γ' A C B hA hC h1
  obtain ⟨Q, B', h2, h3, h4, h5⟩ := semilinearMatrix_int σ Γ' B hB fun e he => (h1 e he).2.1
  have hn : ∀ e, (-(Q * S)).map (σ e • ·) = -(matrixGaloisTwist σ e Q * matrixGaloisTwist σ e S) := fun e => by
    rw [← matrixGaloisTwist_mul]
    ext i j
    simp [galois_smul_neg]
  refine ⟨-(Q * S), Q, B', h2, fun e he => ⟨?_, h3 e he⟩, h4, fun e => ⟨?_, h5 e⟩⟩
  · have := hS e
    rw [(h1 e he).1, (h1 e he).2.1, (h1 e he).2.2, Matrix.mul_one, Matrix.one_mul, zero_add] at this
    rw [hn, h3 e he, ← this]
  · rw [hn, Matrix.neg_mul, Matrix.mul_assoc, hS, Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc (B' e), ← h5,
      Matrix.mul_assoc]
    abel

end
end AbsoluteGrothendieck.W77.SemilinearMatrices
