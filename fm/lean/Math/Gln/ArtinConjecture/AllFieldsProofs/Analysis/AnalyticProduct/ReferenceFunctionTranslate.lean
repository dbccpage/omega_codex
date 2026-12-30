import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRowDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]
open ArtinSoluble.C.Rec (Pole)

open Classical in
theorem referenceValue_eq_ite_norm {n : ℕ} [NeZero n] (V : Fin n → ℤ) (g : GL (Fin n) K) :
    rr V g = if g ∈ iwahoriSubgroup₈ K n then ClassicalWeights.NormToPadicComplex (ClassicalWeights.hwf (av V) ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) else 0 := by
  classical
  unfold rr ref
  by_cases hg : g ∈ iwahoriSubgroup₈ K n
  · rw [if_pos hg, if_pos hg, Algebra.algebraMap_self, RingHom.id_apply, map_prod, ClassicalWeights.hwf, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : ‖(((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det‖ = 1 := by
      rw [ClassicalWeights.det_submatrix_eq_leadingMinor]; exact ClassicalWeights.norm_leadingMinor_of_mem_iwahori (inv_mem hg) _
    rw [ClassicalWeights.inc_cycPow hi]
    congr 2
    unfold av; split_ifs <;> push_cast <;> ring
  · rw [if_neg hg, if_neg hg, map_zero]

theorem eval_leadingMinor_mvPolynomialX_submatrix {R : Type} [CommRing R] {n : ℕ} (j : Fin n) (r c : Fin n → Fin n) (v : Fin n × Fin n → R) :
    MvPolynomial.eval v (tl j ((Matrix.mvPolynomialX (Fin n) (Fin n) R).submatrix r c)) =
      tl j ((Matrix.of fun a b => v (a, b)).submatrix r c) := by
  unfold tl
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [Matrix.mvPolynomialX]

theorem leadingMinor_eq_det_of_last {R : Type} [CommRing R] {n : ℕ} (j : Fin n) (hj : j.1 + 1 = n) (M : Matrix (Fin n) (Fin n) R) :
    tl j M = M.det := by
  unfold tl
  have e : (Fin.castLE j.2 : Fin (j.1 + 1) → Fin n) = finCongr hj := funext fun _ => rfl
  rw [e]
  exact Matrix.det_submatrix_equiv_self _ _

theorem map_highestWeightFunction {L L' : Type} [Field L] [Field L'] {n : ℕ} [NeZero n] (f : L →+* L') (a : Fin n → ℤ)
    (y : Matrix (Fin n) (Fin n) L) : f (ClassicalWeights.hwf a y) = ClassicalWeights.hwf a (y.map f) := by
  simp only [ClassicalWeights.hwf, map_prod, map_zpow₀, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]

theorem highestWeightFunction_eq_prod_minors {L : Type} [Field L] {n : ℕ} [NeZero n] (a : Fin n → ℤ) (ha : ∀ (j : Fin n) (h : j.1 + 1 < n), a ⟨_, h⟩ ≤ a j)
    (lst : Fin n) (hl : lst.1 + 1 = n) (M : Matrix (Fin n) (Fin n) L) :
    ClassicalWeights.hwf a M = (∏ j, tl j M ^ (if h : j.1 + 1 < n then (a j - a ⟨_, h⟩).toNat else 0)) * M.det ^ a lst := by
  classical
  rw [← leadingMinor_eq_det_of_last lst hl M, ← Fintype.prod_ite_eq' lst (fun j => tl j M ^ a j), ← Finset.prod_mul_distrib, ClassicalWeights.hwf]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j.1 + 1 < n
  · have hne : j ≠ lst := fun e => by subst e; omega
    rw [dif_pos h, dif_pos h, if_neg hne, mul_one, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [ha j h])]; rfl
  · have he : j = lst := Fin.ext (by omega)
    subst he
    rw [dif_neg h, dif_neg h, if_pos rfl, pow_zero, one_mul, sub_zero]; rfl

theorem chi_eq (χ : Kˣ →ₜ* ℂ_[p]ˣ) (u : Kˣ) : (χ u : ℂ_[p]) = (sm χ u : ℂ_[p]) * (algHom (integerWeights χ) u : ℂ_[p]) := by
  have e : χ = sm χ * algHom (integerWeights χ) := by rw [sm, div_mul_cancel]
  conv_lhs => rw [e]
  rfl

open Classical in
theorem isCc_ind {n : ℕ} {χ : Kˣ →ₜ* ℂ_[p]ˣ} (alg : IsAlg χ) (a : GL (Fin n) K) (c : ℂ_[p]) :
    IsCc fun g : GL (Fin n) K => if a * g ∈ iwahoriSubgroup₈ K n then c * ((sm χ (Matrix.GeneralLinearGroup.det (a * g)) : ℂ_[p]))⁻¹ else 0 := by
  have ho : IsOpen (iwahoriSubgroup₈ K n : Set (GL (Fin n) K)) := isOpen_iwahori₇
  have hc : IsClosed (iwahoriSubgroup₈ K n : Set (GL (Fin n) K)) := Subgroup.isClosed_of_isOpen _ ho
  have hU : IsOpen {g : GL (Fin n) K | a * g ∈ iwahoriSubgroup₈ K n} := ho.preimage (continuous_const_mul _)
  have hC : IsClosed {g : GL (Fin n) K | a * g ∈ iwahoriSubgroup₈ K n} := hc.preimage (continuous_const_mul _)
  have hdet : Continuous fun g : GL (Fin n) K => Matrix.GeneralLinearGroup.det g := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · have e : (Units.val ∘ fun g : GL (Fin n) K => Matrix.GeneralLinearGroup.det g) = fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K).det :=
        funext fun g => Matrix.GeneralLinearGroup.val_det_apply g
      rw [e]; exact Units.continuous_val.matrix_det
    · have e : (fun g : GL (Fin n) K => (((Matrix.GeneralLinearGroup.det g)⁻¹ : Kˣ) : K)) =
          fun g : GL (Fin n) K => ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det :=
        funext fun g => by rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply]
      rw [e]; exact Units.continuous_coe_inv.matrix_det
  have hsm : IsLocallyConstant fun g : GL (Fin n) K => sm χ (Matrix.GeneralLinearGroup.det (a * g)) :=
    alg.smooth.comp_continuous (hdet.comp (continuous_const_mul _))
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, ?_⟩
  · by_cases hg : a * g ∈ iwahoriSubgroup₈ K n
    · filter_upwards [hU.mem_nhds hg, hsm.eventually_eq g] with y hy e
      have hy' : a * y ∈ iwahoriSubgroup₈ K n := hy
      rw [if_pos hy', if_pos hg, e]
    · filter_upwards [hC.isOpen_compl.mem_nhds hg] with y hy
      have hy' : a * y ∉ iwahoriSubgroup₈ K n := hy
      rw [if_neg hy', if_neg hg]
  · refine HasCompactSupport.intro' ((Homeomorph.mulLeft a).isCompact_preimage.2 isCompact_iwahori₅) hC fun g hg => ?_
    have hg' : a * g ∉ iwahoriSubgroup₈ K n := hg
    exact if_neg hg'

theorem zpow_sum' {L : Type} [Field L] {ι : Type} [DecidableEq ι] (s : Finset ι) (c : L) (hc : c ≠ 0) (f : ι → ℤ) :
    c ^ (∑ i ∈ s, f i) = ∏ i ∈ s, c ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add₀ hc, ih]

theorem sum_exp {n : ℕ} [NeZero n] (a : Fin n → ℤ) :
    ∑ i : Fin n, ((i : ℕ) + 1 : ℤ) * (a i - if h : i.1 + 1 < n then a ⟨_, h⟩ else 0) = ∑ i, a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have h1 : ∑ i : Fin (m + 1), ((i : ℕ) + 1 : ℤ) * (if h : i.1 + 1 < m + 1 then a ⟨_, h⟩ else 0) =
      ∑ i : Fin m, ((i : ℕ) + 1 : ℤ) * a i.succ := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true, mul_zero, add_zero, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dif_pos (by omega)]; rfl
  have h2 : ∑ i : Fin (m + 1), ((i : ℕ) : ℤ) * a i = ∑ i : Fin m, ((i : ℕ) + 1 : ℤ) * a i.succ := by
    rw [Fin.sum_univ_succ]; simp
  have e : ∀ i : Fin (m + 1), ((i : ℕ) + 1 : ℤ) * (a i - if h : i.1 + 1 < m + 1 then a ⟨_, h⟩ else 0) =
      ((i : ℕ) : ℤ) * a i + a i - ((i : ℕ) + 1 : ℤ) * (if h : i.1 + 1 < m + 1 then a ⟨_, h⟩ else 0) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]
  ring

theorem highestWeightFunction_smul {L : Type} [Field L] {n : ℕ} [NeZero n] (a : Fin n → ℤ) {c : L} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) L) :
    ClassicalWeights.hwf a (c • M) = c ^ (∑ i, a i) * ClassicalWeights.hwf a M := by
  rw [← sum_exp a, zpow_sum' _ _ hc, ClassicalWeights.hwf, ClassicalWeights.hwf, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hs : (c • M).submatrix (Fin.castLE i.2) (Fin.castLE i.2) = c • M.submatrix (Fin.castLE i.2) (Fin.castLE i.2) := by
    ext; simp
  rw [hs, Matrix.det_smul, Fintype.card_fin, mul_zpow, ← zpow_natCast, ← zpow_mul]
  push_cast; ring_nf

theorem prod_leadingMinor_pow_eq_hwf_mul_det_zpow {L : Type} [Field L] {n : ℕ} [NeZero n] (a : Fin n → ℤ) (ha : ∀ (j : Fin n) (h : j.1 + 1 < n), a ⟨_, h⟩ ≤ a j)
    (E : Fin n → ℕ) (hE : ∀ (j : Fin n) (h : j.1 + 1 < n), E j = (a j - a ⟨_, h⟩).toNat)
    (lst : Fin n) (hl : lst.1 + 1 = n) (M : Matrix (Fin n) (Fin n) L) (hM : M.det ≠ 0) :
    ∏ j, tl j M ^ E j = ClassicalWeights.hwf a M * M.det ^ ((E lst : ℤ) - a lst) := by
  classical
  rw [highestWeightFunction_eq_prod_minors a ha lst hl M, zpow_sub₀ hM, zpow_natCast, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (zpow_ne_zero _ hM),
    ← leadingMinor_eq_det_of_last lst hl M, ← Fintype.prod_ite_eq' lst (fun j => tl j M ^ E j), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j.1 + 1 < n
  · have hne : j ≠ lst := fun e => by subst e; omega
    rw [dif_pos h, if_neg hne, mul_one, hE j h]
  · have he : j = lst := Fin.ext (by omega)
    subst he
    rw [dif_neg h, if_pos rfl, pow_zero, one_mul]

variable {𝔈 : Curve p}

theorem prod_cm (F : Model 𝔈 K) (s : Bool) {R : Type} [CommMonoid R] (f : Emb p K → R) :
    ∏ σ ∈ cmType K s, f σ = ∏ i, f (F.emb (s, i)) := by
  classical
  rw [cmType, Finset.prod_filter, F.prod_sides s]
  simp

theorem scalePole_scalePole {ι : Type} (l m : ℤ) (a : Pole p ι) : scalePole l (scalePole m a) = scalePole (l + m) a := by
  apply Pole.ext; funext i
  show C.Rec.ppow p l * (C.Rec.ppow p m * a.e i) = C.Rec.ppow p (l + m) * a.e i
  rw [← mul_assoc]; congr 1
  apply Subtype.ext
  simp [C.Rec.ppow]
  exact (zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero) _ _).symm

theorem scalePole_zero {ι : Type} (a : Pole p ι) : scalePole 0 a = a := by
  apply Pole.ext; funext i
  show C.Rec.ppow p 0 * a.e i = a.e i
  have : C.Rec.ppow p 0 = 1 := Subtype.ext (by simp [C.Rec.ppow])
  rw [this, one_mul]

theorem val_primePowScalar {n : ℕ} (k : ℕ) : ((pc n k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (p : K) ^ k • (1 : Matrix (Fin n) (Fin n) K) := by
  ext i j
  simp [pc, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply]

theorem eval_leadingMinor_mvPolynomialX {R : Type} [CommRing R] {n : ℕ} (j : Fin n) (v : Fin n × Fin n → R) :
    MvPolynomial.eval v (tl j (Matrix.mvPolynomialX (Fin n) (Fin n) R)) = tl j (Matrix.of fun a b => v (a, b)) := by
  unfold tl
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [Matrix.mvPolynomialX]

theorem minor_map_ringHom₂ {L L' : Type} [Field L] [Field L'] {n : ℕ} (f : L →+* L') (m : ℕ) (M : Matrix (Fin n) (Fin n) L) :
    ClassicalWeights.mn m (M.map f) = f (ClassicalWeights.mn m M) := by
  unfold ClassicalWeights.mn
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem av_succ_le_of_strictAnti {n : ℕ} {V : Fin n → ℤ} (anti : StrictAnti V) (j : Fin n) (h : j.1 + 1 < n) : av V ⟨_, h⟩ ≤ av V j := by
  have := anti (a := j) (b := ⟨_, h⟩) j.1.lt_succ_self
  simp only [av]
  push_cast
  omega

theorem rig_eq {n : ℕ} [NeZero n] {V : Fin n → ℤ} (anti : StrictAnti V) (w : ℤ) (hw : ∀ i, 1 ≤ w + V i)
    (M : Matrix (Fin n) (Fin n) ℂ_[p]) (hM : M.det ≠ 0) :
    MvPolynomial.eval (fun e => M e.2 e.1) (pP (p := p) V w) = ClassicalWeights.hwf (av V) M * M.det ^ (w - n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let lst : Fin n := ⟨n - 1, by omega⟩
  have hl : lst.1 + 1 = n := by simp only [lst]; omega
  have hT : M.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  simp only [pP, map_prod, map_pow, eval_leadingMinor_mvPolynomialX]
  have e : (Matrix.of fun a b => M (a, b).2 (a, b).1) = M.transpose := by ext; simp
  rw [e, prod_leadingMinor_pow_eq_hwf_mul_det_zpow (av V) (fun j h => av_succ_le_of_strictAnti anti j h) (eP V w) (fun j h => by simp only [eP, dif_pos h]) lst hl _ hT,
    ClassicalWeights.highestWeightFunction_transpose, Matrix.det_transpose]
  congr 2
  have := hw ⟨n - 1, by omega⟩
  have h2 : ¬ (lst.1 + 1 < n) := by omega
  simp only [eP, dif_neg h2, av, lst]
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem eval_movingPolynomial_eq {n : ℕ} [NeZero n] {V : Fin n → ℤ} (anti : StrictAnti V) (w : ℤ) (hw : w + V 0 ≤ 0)
    (M : Matrix (Fin n) (Fin n) ℂ_[p]) (hM : M.det ≠ 0) :
    MvPolynomial.eval (fun e => M e.1 e.2) (pR (p := p) V w) =
      ClassicalWeights.hwf (fun i => -av V i.rev) (M.submatrix Fin.rev Fin.rev) * M.det ^ (-w) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let lst : Fin n := ⟨n - 1, by omega⟩
  have hl : lst.1 + 1 = n := by simp only [lst]; omega
  have hd : (M.submatrix Fin.rev Fin.rev).det = M.det := by
    rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm (n := n)) M]
    rfl
  have hR : (M.submatrix Fin.rev Fin.rev).det ≠ 0 := by rwa [hd]
  simp only [pR, map_prod, map_pow, eval_leadingMinor_mvPolynomialX_submatrix]
  have e : (Matrix.of fun a b => M (a, b).1 (a, b).2) = M := by ext; simp
  have ha : ∀ (j : Fin n) (h : j.1 + 1 < n), (fun i : Fin n => -av V i.rev) ⟨_, h⟩ ≤ (fun i : Fin n => -av V i.rev) j := by
    intro j h
    have h' : (Fin.rev ⟨j.1 + 1, h⟩).1 + 1 < n := by simp [Fin.val_rev]; omega
    have := av_succ_le_of_strictAnti anti _ h'
    have e2 : (⟨(Fin.rev ⟨j.1 + 1, h⟩).1 + 1, h'⟩ : Fin n) = j.rev := Fin.ext (by simp [Fin.val_rev]; omega)
    rw [e2] at this
    simp only
    omega
  rw [e, prod_leadingMinor_pow_eq_hwf_mul_det_zpow (fun i : Fin n => -av V i.rev) ha (eR V w) (fun j h => by simp only [eR, dif_pos h]; congr 1; ring) lst hl _ hR, hd]
  congr 2
  have h2 : ¬ (lst.1 + 1 < n) := by omega
  have h0 : lst.rev = (⟨0, hn⟩ : Fin n) := Fin.ext (by simp [Fin.val_rev, lst]; omega)
  simp only [eR, dif_neg h2, h0]
  have : av V ⟨0, hn⟩ = V ⟨0, hn⟩ := by simp [av]
  have hv : V ⟨0, hn⟩ = V 0 := rfl
  rw [this, Int.toNat_of_nonneg (by omega)]
  omega

theorem highestWeightFunction_neg_rev_eq {L : Type} [Field L] {n : ℕ} [NeZero n] (a : Fin n → ℤ) {t : L} (ht : t ≠ 0) (G M : Matrix (Fin n) (Fin n) L)
    (e : (t⁻¹ • G) * (t • M) = 1) (h : ∀ m, ClassicalWeights.mn m (t⁻¹ • G) ≠ 0) :
    ClassicalWeights.hwf (fun i => -a i.rev) (M.submatrix Fin.rev Fin.rev) = ClassicalWeights.hwf a G := by
  have H := ClassicalWeights.highestWeightFunction_inv e h a
  have es : (t • M).submatrix Fin.rev Fin.rev = t • M.submatrix Fin.rev Fin.rev := by ext; simp
  rw [es, highestWeightFunction_smul _ ht, highestWeightFunction_smul _ (inv_ne_zero ht)] at H
  have hs : ∑ i : Fin n, -a i.rev = -∑ i, a i := by
    rw [Finset.sum_neg_distrib]
    congr 1
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  rw [hs, inv_zpow'] at H
  exact mul_left_cancel₀ (zpow_ne_zero _ ht) H

theorem emb_mem (F : Model 𝔈 K) (s : Bool) (i : Fin F.a) : F.emb (s, i) ∈ cmType K s := by
  simp [cmType]

theorem under_rr' (F : Model 𝔈 K) (s : Bool) {n : ℕ} [NeZero n] {V : Fin n → ℤ} (anti : StrictAnti V) {χ : Kˣ →ₜ* ℂ_[p]ˣ}
    (alg : IsAlg χ) (hk : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights χ σ + V i) :
    ∃ h c, Under (doms n K s h) c (fun g : GL (Fin n) K => (χ g.det : ℂ_[p])⁻¹ • rr V g) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let lst : Fin n := ⟨n - 1, by omega⟩
  have hl : lst.1 + 1 = n := by simp only [lst]; omega
  let E : Fin n → ℕ := fun j => if h : j.1 + 1 < n then (av V j - av V ⟨_, h⟩).toNat else 0
  let f : Emb p K → MvPolynomial (Fin n × Fin n) ℂ_[p] := fun _ => ∏ j, tl j (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ_[p]) ^ E j
  refine (tt_pol F (isCc_ind alg (1 : GL (Fin n) K) 1) f (k := fun σ => integerWeights χ σ + av V lst) (fun σ hσ => ?_) fun g => ?_).1
  · have := hk σ hσ ⟨n - 1, by omega⟩
    simp only [av, lst]
    omega
  · simp only [one_mul]
    rw [referenceValue_eq_ite_norm]
    by_cases hg : g ∈ iwahoriSubgroup₈ K n
    · rw [if_pos hg, if_pos hg, smul_eq_mul, chi_eq, algHom_apply, algHom_apply, ClassicalWeights.Nm_eq_prod_embIn]
      have hd : ∀ σ : Emb p K, embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K) ≠ 0 := fun σ => (map_ne_zero _).2 (Units.ne_zero _)
      have hG : ∀ σ : Emb p K, (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)).det =
          (embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K))⁻¹ := fun σ => by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val, map_inv₀]
      have hS : ∀ σ : Emb p K, embIn ℂ_[p] σ (ClassicalWeights.hwf (av V) ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) =
          (∏ j, tl j (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)) ^ E j) *
            ((embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K)) ^ av V lst)⁻¹ := fun σ => by
        rw [map_highestWeightFunction, highestWeightFunction_eq_prod_minors (av V) (fun j h => av_succ_le_of_strictAnti anti j h) lst hl, hG, inv_zpow]
      have hf : ∀ σ, MvPolynomial.eval (fun i : Fin n × Fin n => embIn ℂ_[p] σ (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i.1 i.2)) (f σ) =
          ∏ j, tl j (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)) ^ E j := fun σ => by
        simp only [f, map_prod, map_pow, eval_leadingMinor_mvPolynomialX]
        rfl
      have hz : ∀ σ : Emb p K, embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K) ^ (integerWeights χ σ + av V lst) =
          embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K) ^ integerWeights χ σ * embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K) ^ av V lst :=
        fun σ => zpow_add₀ (hd σ) _ _
      simp only [hS, hf, hz, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      ring
    · rw [if_neg hg, if_neg hg, smul_zero, zero_mul, zero_div]

set_option maxHeartbeats 1600000 in
theorem twistedReference_translate_eq_classical (F : Model 𝔈 K) (s : Bool) {n : ℕ} [NeZero n] {V : Fin n → ℤ} (anti : StrictAnti V) (x : Vec.Pt K)
    (hk : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + V i) (hm : ∀ σ ∈ cmType K (!s), integerWeights x.χ σ + V 0 ≤ 0) (g : GL (Fin n) K) :
    (x.χ (Matrix.GeneralLinearGroup.det (pc n (x.n / 2) * g * 1)) : ℂ_[p])⁻¹ • rr V (pc n (x.n / 2) * g * 1) =
      cfn F s (ext0 (Psi V x)) (RR F s V x.χ) (PP F s V x.χ) g := by
  classical
  rw [mul_one, referenceValue_eq_ite_norm]
  simp only [cfn, LocalModelProperties.extendByZeroFromUnits_val]
  unfold Psi
  obtain ⟨k, hk2⟩ : ∃ k, k = x.n / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = pc n k * g := ⟨_, rfl⟩
  rw [← hk2, ← hy]
  by_cases hyi : y ∈ iwahoriSubgroup₈ K n
  swap
  · rw [if_neg hyi, if_neg hyi]; simp
  rw [if_pos hyi, if_pos hyi, smul_eq_mul, chi_eq, algHom_apply, ClassicalWeights.Nm_eq_prod_embIn]
  have p0 : (p : K) ≠ 0 := p_ne
  have P0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨c, hc⟩ : ∃ c : K, c = (p : K) ^ k := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hc ▸ pow_ne_zero _ p0
  have hσc : ∀ σ : Emb p K, embIn ℂ_[p] σ c = (p : ℂ_[p]) ^ k := fun σ => by rw [hc, map_pow, map_natCast]
  have hpc : ((pc n k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = c • 1 := by rw [hc, val_primePowScalar]
  have hpci : (((pc n k)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = c⁻¹ • 1 :=
    Units.inv_eq_of_mul_eq_one_left (by rw [hpc, smul_mul_smul, inv_mul_cancel₀ c0, one_smul, mul_one])
  have hyv : (y : Matrix (Fin n) (Fin n) K) = c • (g : Matrix (Fin n) (Fin n) K) := by
    rw [hy, Units.val_mul, hpc, Matrix.smul_mul, Matrix.one_mul]
  have hyinv : ((y⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = c⁻¹ • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [hy, mul_inv_rev, Units.val_mul, hpci, Matrix.mul_smul, Matrix.mul_one]
  have hdet : (Matrix.GeneralLinearGroup.det y : K) = c ^ n * (Matrix.GeneralLinearGroup.det g : K) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hyv, Matrix.det_smul, Fintype.card_fin, ← Matrix.GeneralLinearGroup.val_det_apply]
  have hd : ∀ σ : Emb p K, embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K) ≠ 0 := fun σ => (map_ne_zero _).2 (Units.ne_zero _)
  have hGdet : ∀ σ : Emb p K, (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)).det =
      (embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K))⁻¹ := fun σ => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val, map_inv₀]
  have hgdet : ∀ σ : Emb p K, ((g : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)).det = embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K) :=
    fun σ => by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.GeneralLinearGroup.val_det_apply]
  have hrev : ∀ σ : Emb p K, ClassicalWeights.hwf (fun i => -av V i.rev) (((g : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)).submatrix Fin.rev Fin.rev) =
      ClassicalWeights.hwf (av V) (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)) := fun σ => by
    have t0 : embIn ℂ_[p] σ c ≠ 0 := (map_ne_zero _).2 c0
    have eY : (((y⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)) =
        (embIn ℂ_[p] σ c)⁻¹ • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ) := by
      rw [hyinv]; ext; simp
    have ey : ((y : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)) = embIn ℂ_[p] σ c • (g : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ) := by
      rw [hyv]; ext; simp
    refine highestWeightFunction_neg_rev_eq (av V) t0 _ _ ?_ fun m => ?_
    · rw [← eY, ← ey, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, map_one]
    · rw [← eY, minor_map_ringHom₂]
      refine (map_ne_zero _).2 fun z => ?_
      have := ClassicalWeights.norm_leadingMinor_of_mem_iwahori (inv_mem hyi) m
      rw [z, norm_zero] at this
      exact zero_ne_one this
  have hR : MvPolynomial.eval (fun i : F.Idx n => embIn ℂ_[p] (F.emb (!s, i.1)) ((g : Matrix (Fin n) (Fin n) K) i.2.1 i.2.2)) (RR F s V x.χ) =
      ∏ i, (embIn ℂ_[p] (F.emb (!s, i)) (Matrix.GeneralLinearGroup.det g : K) ^ integerWeights x.χ (F.emb (!s, i)))⁻¹ *
        ClassicalWeights.hwf (av V) (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] (F.emb (!s, i)))) := by
    simp only [RR, map_prod, MvPolynomial.eval_rename]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := eval_movingPolynomial_eq (p := p) anti (integerWeights x.χ (F.emb (!s, i))) (hm _ (emb_mem F (!s) i))
      ((g : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] (F.emb (!s, i)))) (by rw [hgdet]; exact hd _)
    rw [hgdet, hrev] at this
    rw [← zpow_neg, mul_comm]
    exact this
  have hP : MvPolynomial.eval (fun i : F.Idx n => embIn ℂ_[p] (F.emb (s, i.1)) (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i.2.2 i.2.1)) (PP F s V x.χ) =
      (∏ i, (embIn ℂ_[p] (F.emb (s, i)) (Matrix.GeneralLinearGroup.det g : K) ^ integerWeights x.χ (F.emb (s, i)))⁻¹ *
        ClassicalWeights.hwf (av V) (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] (F.emb (s, i))))) *
        ∏ i, embIn ℂ_[p] (F.emb (s, i)) (Matrix.GeneralLinearGroup.det g : K) ^ n := by
    rw [← Finset.prod_mul_distrib]
    simp only [PP, map_prod, MvPolynomial.eval_rename]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := rig_eq (p := p) anti (integerWeights x.χ (F.emb (s, i))) (hk _ (emb_mem F s i))
      (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] (F.emb (s, i)))) (by rw [hGdet]; exact inv_ne_zero (hd _))
    rw [hGdet] at this
    refine this.trans ?_
    rw [inv_zpow', neg_sub, zpow_sub₀ (hd _), zpow_natCast]
    ring
  have hL1 : ∀ σ : Emb p K, embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det y : K) =
      ((p : ℂ_[p]) ^ k) ^ n * embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K) := fun σ => by
    rw [hdet, map_mul, map_pow, hσc]
  have hL2 : ∀ σ : Emb p K, embIn ℂ_[p] σ (ClassicalWeights.hwf (av V) ((y⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) =
      ((p : ℂ_[p]) ^ k)⁻¹ ^ (∑ j, av V j) * ClassicalWeights.hwf (av V) (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)) := fun σ => by
    have e : (c⁻¹ • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map (embIn ℂ_[p] σ) =
        (embIn ℂ_[p] σ c)⁻¹ • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ) := by ext; simp
    rw [map_highestWeightFunction, hyinv, e, highestWeightFunction_smul _ (inv_ne_zero ((map_ne_zero _).2 c0)), hσc]
  have hX : ∀ σ : Emb p K, (((((p : ℂ_[p]) ^ k) ^ n * embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K)) ^ integerWeights x.χ σ)⁻¹ *
      (((p : ℂ_[p]) ^ k)⁻¹ ^ (∑ j, av V j) * ClassicalWeights.hwf (av V) (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ)))) =
      ((p : ℂ_[p]) ^ ((k : ℤ) * (n * integerWeights x.χ σ + ∑ j, av V j)))⁻¹ *
        ((embIn ℂ_[p] σ (Matrix.GeneralLinearGroup.det g : K) ^ integerWeights x.χ σ)⁻¹ *
          ClassicalWeights.hwf (av V) (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (embIn ℂ_[p] σ))) := fun σ => by
    have e1 : (((p : ℂ_[p]) ^ k) ^ n) ^ integerWeights x.χ σ = (p : ℂ_[p]) ^ ((k : ℤ) * n * integerWeights x.χ σ) := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_mul]; push_cast; ring_nf
    have e2 : ((p : ℂ_[p]) ^ k)⁻¹ ^ (∑ j, av V j) = ((p : ℂ_[p]) ^ ((k : ℤ) * ∑ j, av V j))⁻¹ := by
      rw [inv_zpow, ← zpow_natCast, ← zpow_mul]
    rw [mul_zpow, e1, e2, show (k : ℤ) * (n * integerWeights x.χ σ + ∑ j, av V j) = k * n * integerWeights x.χ σ + k * ∑ j, av V j by ring, zpow_add₀ P0]
    ring
  have hC : ∏ σ : Emb p K, ((p : ℂ_[p]) ^ ((k : ℤ) * (n * integerWeights x.χ σ + ∑ j, av V j)))⁻¹ = WeightPowerConstant V x := by
    rw [WeightPowerConstant, ← hk2, Finset.prod_inv_distrib, ← zpow_sum' _ _ P0]
    congr 2
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hDn : ∏ i, embIn ℂ_[p] (F.emb (s, i)) (Matrix.GeneralLinearGroup.det g : K) ^ n ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hd _)
  rw [hR, hP, prod_cm F s]
  simp only [hL1, hL2]
  rw [mul_inv, ← Finset.prod_inv_distrib, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hX]
  rw [Finset.prod_mul_distrib, hC, F.prod_sides s, mul_div_assoc, mul_div_cancel_right₀ _ hDn]
  ring

end ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
