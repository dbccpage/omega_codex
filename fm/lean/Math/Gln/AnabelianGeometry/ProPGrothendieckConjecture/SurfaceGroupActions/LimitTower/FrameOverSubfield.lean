import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TranslationOverSubfield

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial Classical
open scoped Matrix

section
variable {K σ τ : Type} [Field K]
theorem ord_lin [Fintype σ] (L : (σ → K) → (τ → K)) (hL : IsLinearMap K L) (F : MvPolynomial τ K) (R : ℕ) (hF : F.IsHomogeneous R) :
    ∃ Q : MvPolynomial σ K, Q.IsHomogeneous R ∧ ∀ v, eval v Q = eval (L v) F := by
  refine ⟨aeval (fun j => ∑ i, MvPolynomial.C (L (Pi.single i 1) j) * X i) F, ?_, fun v => ?_⟩
  · have := hF.aeval (n := 1) (fun j => ∑ i, (MvPolynomial.C (L (Pi.single i 1) j) * X i : MvPolynomial σ K))
      fun j => IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _
    simpa using this
  · rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    congr 2
    ext j
    have : L v = ∑ i, v i • L (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' v]
      change hL.mk' L _ = ∑ i, v i • hL.mk' L (Pi.single i 1)
      simp only [map_sum, map_smul]
    simp [this, mul_comm]

theorem ord_smul (F : MvPolynomial τ K) (R : ℕ) (hF : F.IsHomogeneous R) (t : K) (v : τ → K) :
    eval (t • v) F = t ^ R * eval v F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = R := by
    by_contra h
    exact mem_support_iff.mp hd (hF.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem ord_comp [Infinite K] (f : MvPolynomial τ K) (v : τ → K) (h : ∀ s : K, eval (s • v) f = 0) (n : ℕ) :
    eval v (homogeneousComponent n f) = 0 := by
  by_cases hn : f.totalDegree < n
  · rw [homogeneousComponent_eq_zero _ _ hn, map_zero]
  have : (∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (eval v (homogeneousComponent i f))) = 0 := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_zero, ← h s, Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ord_smul _ i (homogeneousComponent_isHomogeneous i f), Polynomial.eval_monomial, mul_comm]
  have h2 := congrArg (fun p => Polynomial.coeff p n) this
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.mp hn] using h2

theorem exists_eval_eq_sum_prod_of_isHomogeneous [Fintype τ] (f : MvPolynomial τ K) (n : ℕ) (hf : f.IsHomogeneous n) :
    ∃ v : (Fin n → τ) → K, ∀ y, eval y f = ∑ μ, v μ * ∏ i, y (μ i) := by
  have : ∀ d : f.support, ∃ μ : Fin n → τ, ∀ y : τ → K, ∏ i, y (μ i) = ∏ i ∈ d.1.support, y i ^ d.1 i := by
    intro ⟨d, hd⟩
    have h1 : ∑ i ∈ d.support, d i = n := by
      by_contra h
      exact mem_support_iff.mp hd (hf.coeff_eq_zero h)
    have h2 : Fintype.card (Σ i : d.support, Fin (d i)) = n := by
      rw [Fintype.card_sigma, ← h1, ← Finset.sum_coe_sort d.support]; simp
    let e := (Fintype.equivFinOfCardEq h2).symm
    refine ⟨fun i => (e i).1, fun y => ?_⟩
    rw [Equiv.prod_comp e (fun z => y z.1), Fintype.prod_sigma, ← Finset.prod_coe_sort d.support]
    simp
  choose μ hμ using this
  refine ⟨∑ d : f.support, Pi.single (μ d) (f.coeff d), fun y => ?_⟩
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm, eval_eq, ← Finset.sum_coe_sort f.support]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Pi.single_apply, hμ]
end

theorem sum_mul_prod_pb_eq_zero_of_mem_gridRelations {k G m : Type} [Field k] [Fintype G] [Fintype m] (h R : ℕ) (ρ : G → Matrix m m k) (F : MvPolynomial (m ⊕ m) k) (n : ℕ)
    (v) (hv : v ∈ GridRelations h R ρ F n) (g : Fin h → m → k) : ∑ μ, v μ * ∏ i, pb ρ F g (fun x => (μ i x : ℕ)) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact hv g
  | zero => simp
  | add u w _ _ h1 h2 => simp [add_mul, Finset.sum_add_distrib, h1, h2]
  | smul c u _ h1 => simp [mul_assoc, ← Finset.mul_sum, h1]

theorem ord_frame {k K G : Type} [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K] [Algebra k K] [Fintype G] (h R : ℕ)
    (ρ : G → Matrix (Fin h) (Fin h) K) (F : MvPolynomial (Fin h ⊕ Fin h) K) (hF : F.IsHomogeneous R) (hR : 1 ≤ R)
    (hD : ∀ n, IsDefinedOverRange (algebraMap k K) (GridRelations h R ρ F n)) : ∃ g : Fin h → Fin h → K, (Matrix.of g).det ≠ 0 ∧
      ∀ μ : GridIndex G h → Fin (R + 1), pb ρ F g (fun x => (μ x : ℕ)) ∈ (algebraMap k K).range := by
  have h1 : ∀ μ : GridIndex G h → Fin (R + 1), ∃ Q : MvPolynomial (Fin h × Fin h) K, Q.IsHomogeneous R ∧
      ∀ v, eval v Q = pb ρ F (Function.curry v) (fun x => (μ x : ℕ)) := by
    intro μ
    refine ord_lin _ ⟨fun a b => ?_, fun c a => ?_⟩ F R hF
    · ext (i | i) <;> simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    · ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  choose φ hφ hφ2 using h1
  have hev : ∀ p v, eval v (aeval φ p) = eval (fun μ => eval v (φ μ)) p := by
    intro p v
    rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
  have hdet : ∀ v : Fin h × Fin h → K, eval v (Matrix.of fun i j => X (i, j)).det = (Matrix.of (Function.curry v)).det := by
    intro v
    rw [RingHom.map_det]
    congr 1
    ext i j; simp
  obtain ⟨f, hf, hf2⟩ := ord_lift φ (Matrix.of fun i j => X (i, j)).det (by
    intro h0
    have := hdet fun z => (1 : Matrix (Fin h) (Fin h) K) z.1 z.2
    rw [h0, map_zero] at this
    exact zero_ne_one (this.trans Matrix.det_one))
  have := RingHom.ker_isPrime (aeval (R := K) φ)
  obtain ⟨y, hy, hy2⟩ := exists_subfield_point_eval_ne_zero (k := k) (RingHom.ker (aeval (R := K) φ)) f hf
  suffices H : ∀ p, aeval φ p = 0 → eval (algebraMap k K ∘ y) p = 0 by
    obtain ⟨g, hg, hg2⟩ := hf2 _ H hy2
    exact ⟨Function.curry g, hdet g ▸ hg, fun μ => ⟨y μ, by rw [← hφ2, hg2]; rfl⟩⟩
  intro p hp
  rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  obtain ⟨v, hv⟩ := exists_eval_eq_sum_prod_of_isHomogeneous _ n (homogeneousComponent_isHomogeneous n p)
  have hJ : v ∈ GridRelations h R ρ F n := by
    refine Submodule.subset_span fun g => ?_
    have := ord_comp p (fun μ => eval (Function.uncurry g) (φ μ)) (fun s => by
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s hR
      have := hev p (t • Function.uncurry g)
      rw [hp, map_zero] at this
      rw [this]
      congr 2
      ext μ
      simp [ord_smul _ _ (hφ μ)]) n
    rw [hv] at this
    simpa [hφ2] using this
  rw [hv]
  have h2 := hD n hJ
  clear hv hJ
  induction h2 using Submodule.span_induction with
  | mem u hu =>
    choose u0 hu0 using hu.2
    have := hy (∑ μ, MvPolynomial.C (u0 μ) * ∏ i, X (μ i)) (by
      rw [RingHom.mem_ker]
      apply MvPolynomial.funext
      intro w
      rw [hev]
      simpa [hu0, hφ2] using sum_mul_prod_pb_eq_zero_of_mem_gridRelations h R ρ F n u hu.1 (Function.curry w))
    have := congrArg (algebraMap k K) this
    simpa [hu0] using this
  | zero => simp
  | add u w _ _ h1 h2 => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
  | smul c u _ h1 => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1, mul_zero]

theorem ord_val {k K G : Type} [Field k] [CharZero k] [Field K] [IsAlgClosed k] [IsAlgClosed K] [Algebra k K] [Group G] [Fintype G] (h R : ℕ)
    (ρ : G →* Matrix (Fin h) (Fin h) K) (F : MvPolynomial (Fin h ⊕ Fin h) K) (hF : IsFormWithoutRadical R F)
    (hD : ∀ n, IsDefinedOverRange (algebraMap k K) (GridRelations h R ρ F n)) : ∃ B : Matrix (Fin h) (Fin h) K, IsUnit B.det ∧
    ∀ (q : G) (a b c : Fin h → k), eval (Sum.elim (B *ᵥ (algebraMap k K ∘ a) + ρ q *ᵥ B *ᵥ (algebraMap k K ∘ c))
      (B *ᵥ (algebraMap k K ∘ b))) F ∈ (algebraMap k K).range := by
  obtain ⟨g, hg, hg2⟩ := ord_frame h R ρ F hF.1 hF.2.1 hD
  obtain ⟨Q, hQ, hQ2⟩ : ∃ Q : MvPolynomial (GridIndex G h) K, Q.IsHomogeneous R ∧ ∀ u, eval u Q = pb ρ F g u := by
    refine ord_lin _ ⟨fun a b => ?_, fun c a => ?_⟩ F R hF.1
    · ext (i | i) <;> simp [add_mul, Finset.sum_add_distrib]
    · ext (i | i) <;> simp [Finset.mul_sum, mul_assoc]
  obtain ⟨Q0, rfl⟩ := ord_grid (k := k) Q R hQ.totalDegree_le fun μ => hQ2 _ ▸ hg2 μ
  set B : Matrix (Fin h) (Fin h) K := (Matrix.of g)ᵀ with hB
  have hBu : IsUnit B.det := by rw [hB, Matrix.det_transpose]; exact hg.isUnit
  refine ⟨B, hBu, ?_⟩
  · intro q a b c
    have hs : ∀ (r : G) (a : Fin h → k), ∑ z : G × Fin h, algebraMap k K (if z.1 = r then a z.2 else 0) • ρ z.1 *ᵥ g z.2
        = ρ r *ᵥ B *ᵥ (algebraMap k K ∘ a) := by
      intro r a
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp)]
      simp only [if_true, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
      congr 1
      ext i
      simp [hB, Matrix.mulVec, dotProduct, mul_comm, Algebra.smul_def]
    refine ⟨eval (Sum.elim (fun z => (if z.1 = 1 then a z.2 else 0) + if z.1 = q then c z.2 else 0)
      fun z => if z.1 = 1 then b z.2 else 0) Q0, ?_⟩
    rw [← eval_algebraMap_comp_map, hQ2, pb]
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, map_add, add_smul, Finset.sum_add_distrib, hs, map_one,
      Matrix.one_mulVec]

theorem ord_main : ModelOverSubfieldOfRelations := by
  intro k G _ _ _ _ _ h R _ K _ _ x ρ F hF hD
  let _ : Algebra k K := x.toAlgebra
  have hx : x = algebraMap k K := rfl
  rw [hx] at hD ⊢
  obtain ⟨B, hBu, hval⟩ := ord_val h R ρ F hF hD
  obtain ⟨P, hP, hP2⟩ : ∃ P : MvPolynomial (Fin h ⊕ Fin h) K, P.IsHomogeneous R ∧
      ∀ u, eval u P = eval (Sum.elim (B *ᵥ (u ∘ Sum.inl)) (B *ᵥ (u ∘ Sum.inr))) F := by
    refine ord_lin _ ⟨fun a b => ?_, fun c a => ?_⟩ F R hF.1
    · ext (i | i) <;> simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    · ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have hP3 : ∀ a b, eval (Sum.elim a b) P = eval (Sum.elim (B *ᵥ a) (B *ᵥ b)) F := fun a b => hP2 _
  have hBB : ∀ a, B *ᵥ B⁻¹ *ᵥ a = a := fun a => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mulVec]
  obtain ⟨F0, rfl⟩ := ord_grid (k := k) P R hP.totalDegree_le fun μ => by
    have := hval 1 (fun i => (μ (.inl i) : ℕ)) (fun i => (μ (.inr i) : ℕ)) 0
    rw [hP2]
    have e : (algebraMap k K ∘ (0 : Fin h → k)) = 0 := by ext i; simp
    rw [e, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at this
    simpa only [Function.comp_def, map_natCast] using this
  have hc : ∀ q i, ∃ c0 : Fin h → k, (fun j => (B⁻¹ * ρ q * B) j i) = algebraMap k K ∘ c0 := by
    intro q i
    refine ord_rad F0 _ (fun w hw => ?_) fun a b => ?_
    · have := hF.2.2.2 (B *ᵥ w) fun a b => by
        have := hw (B⁻¹ *ᵥ a) (B⁻¹ *ᵥ b)
        simpa only [hP3, Matrix.mulVec_add, hBB] using this
      rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul _ hBu, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero]
    · have e : (fun j => (B⁻¹ * ρ q * B) j i) = B⁻¹ *ᵥ ρ q *ᵥ B *ᵥ (algebraMap k K ∘ Pi.single i 1) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        ext j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite]
      rw [hP3, Matrix.mulVec_add, e, hBB]
      exact hval _ _ _ _
  choose c hc using hc
  have hm : ∀ q, (Matrix.of fun j i => c q i j).map (algebraMap k K) = B⁻¹ * ρ q * B := fun q => by
    ext j i; exact (congrFun (hc q i) j).symm
  have hinj := Matrix.map_injective (m := Fin h) (n := Fin h) (algebraMap k K).injective
  refine ⟨⟨⟨fun q => Matrix.of fun j i => c q i j, hinj ?_⟩, fun q r => hinj ?_⟩, F0, B⁻¹, ?_, fun q => ?_, fun a b => ?_⟩
  · simp [hm, Matrix.nonsing_inv_mul _ hBu]
  · simp only [Matrix.map_mul, hm, map_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hBu]
  · refine (@Matrix.mulVec_surjective_iff_isUnit _ (fun a b => propDecidable (a = b)) _ _ _ _).mp fun a => ⟨B *ᵥ a, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBu, Matrix.one_mulVec]
  · change _ = (Matrix.of fun j i => c q i j).map (algebraMap k K) * _
    rw [hm, Matrix.mul_nonsing_inv_cancel_right _ _ hBu]
  · rw [hP3, hBB, hBB]

theorem ord_of : GridRelationsBaseChange → EqualRelationsEqualOrbits → ModelOverSubfieldOfRelations := fun _ _ => ord_main
end ProPGrothendieck.SurfaceActionLimitTower.C
