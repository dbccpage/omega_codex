import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.Action
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TameCharactersFactor
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.DistributionProduct.ReferenceFunctionExponents
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology Matrix
variable {p N M a b n : ℕ} [Fact p.Prime] {K : PField p}

theorem coe_cyc (x : K) : (EF.Op.cyc x : ℚ_[p]) =
    Algebra.norm ℚ_[p] x / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] x).valuation := by
  refine Function.invFun_eq (f := fun z : ℤ_[p] => (z : ℚ_[p])) ⟨⟨_, ?_⟩, rfl⟩
  by_cases h : Algebra.norm ℚ_[p] x = 0
  · simp [h]
  · rw [norm_div, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation h, _root_.inv_zpow, ← _root_.zpow_neg]
    exact (div_self (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).le

theorem cyc_mul (x y : K) : EF.Op.cyc (x * y) = EF.Op.cyc x * EF.Op.cyc y := by
  refine PadicInt.ext ?_
  rw [PadicInt.coe_mul, coe_cyc, coe_cyc, coe_cyc, map_mul]
  by_cases hx : Algebra.norm ℚ_[p] x = 0
  · simp [hx]
  by_cases hy : Algebra.norm ℚ_[p] y = 0
  · simp [hy]
  rw [Padic.valuation_mul hx hy, zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), mul_div_mul_comm]

theorem cyc_one : EF.Op.cyc (1 : K) = 1 := PadicInt.ext (by rw [coe_cyc]; simp)

def cycHom : K →* ℤ_[p] where
  toFun := EF.Op.cyc
  map_one' := cyc_one
  map_mul' := cyc_mul

theorem cyc_add {z : K} (hz : z ≠ 0) (j k : ℤ) : EF.Op.cyc (z ^ (j + k)) = EF.Op.cyc (z ^ j) * EF.Op.cyc (z ^ k) := by
  rw [zpow_add₀ hz, cyc_mul]

theorem cyc_sum {ι : Type} (s : Finset ι) {z : K} (hz : z ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, EF.Op.cyc (z ^ f i) = EF.Op.cyc (z ^ ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cyc_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, cyc_add hz, ih]

theorem continuous_norm' [FiniteDimensional ℚ_[p] K] : Continuous fun x : K => Algebra.norm ℚ_[p] x := by
  let B := Module.finBasis ℚ_[p] K
  simp only [Algebra.norm_eq_matrix_det B]
  exact ((Algebra.leftMulMatrix B).toLinearMap.continuous_of_finiteDimensional).matrix_det

theorem continuousAt_cyc [FiniteDimensional ℚ_[p] K] {x : K} (hx : x ≠ 0) : ContinuousAt (EF.Op.cyc (K := K)) x := by
  have h0 : Algebra.norm ℚ_[p] x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx
  have hc := (continuous_norm' (p := p) (K := K)).continuousAt (x := x)
  have ev : ∀ᶠ y in 𝓝 x, (Algebra.norm ℚ_[p] y).valuation = (Algebra.norm ℚ_[p] x).valuation := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ (norm_pos_iff.2 h0))] with y hy
    replace hy : ‖Algebra.norm ℚ_[p] y - Algebra.norm ℚ_[p] x‖ < ‖Algebra.norm ℚ_[p] x‖ := (dist_eq_norm _ _).symm.trans_lt hy
    have e : ‖Algebra.norm ℚ_[p] y‖ = ‖Algebra.norm ℚ_[p] x‖ := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy.ne
      rwa [sub_add_cancel, max_eq_right hy.le] at this
    have hy0 : Algebra.norm ℚ_[p] y ≠ 0 := norm_ne_zero_iff.1 (e ▸ norm_ne_zero_iff.2 h0)
    rw [Padic.norm_eq_zpow_neg_valuation hy0, Padic.norm_eq_zpow_neg_valuation h0] at e
    have := zpow_right_injective₀ (by exact_mod_cast (Fact.out : p.Prime).pos)
      (by exact_mod_cast (Fact.out : p.Prime).ne_one) e
    omega
  refine (Topology.IsInducing.subtypeVal (t := {z : ℚ_[p] | ‖z‖ ≤ 1})).continuousAt_iff.2 ?_
  refine (hc.div_const ((p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] x).valuation)).congr ?_
  filter_upwards [ev] with y hy
  exact (congrArg (fun v : ℤ => Algebra.norm ℚ_[p] y / (p : ℚ_[p]) ^ v) hy.symm).trans (coe_cyc y).symm

theorem norm_det_le {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;>
    simpa using Finset.prod_le_one₀ (fun i _ => norm_nonneg (A (σ i) i)) fun i _ => h _ _

theorem norm_det_eq [FiniteDimensional ℚ_[p] K] {A : Matrix (Fin n) (Fin n) K} (h : ∀ i j, ‖A i j‖ ≤ 1) (hd : ∀ i, ‖A i i‖ = 1)
    (hl : ∀ i j, j < i → ‖A i j‖ < 1) : ‖A.det‖ = 1 := by
  classical
  have small : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
      ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ < 1 := fun σ hσ => by
    obtain ⟨i, hi⟩ : ∃ i, i < σ i := by
      by_contra! c
      refine Finset.ne_of_mem_erase hσ (Equiv.ext fun i => Fin.ext ?_)
      exact (Finset.sum_eq_sum_iff_of_le fun i _ => (Fin.le_def.1 (c i))).1
        (Equiv.sum_comp σ fun i : Fin n => i.1) i (Finset.mem_univ _)
    rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have e := Finset.prod_le_one₀ (s := Finset.univ.erase i) (fun j _ => norm_nonneg (A (σ j) j)) fun j _ => h _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s <;> rw [s] <;>
      simpa using mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hl _ _ hi) e
  have := IwAux.norm_sum_lt (K := K) one_pos small
  rw [Matrix.det_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ 1)]
  have e : ‖Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) • ∏ i, A ((1 : Equiv.Perm (Fin n)) i) i‖ = 1 := by
    simp [hd]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (this.trans_eq e.symm).ne, e, max_eq_right this.le]

def minor {R : Type} [CommRing R] (A : Matrix (Fin N) (Fin N) R) (i : Fin N) : R :=
  (A.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det

theorem minor_last {R : Type} [CommRing R] (A : Matrix (Fin N) (Fin N) R) {i : Fin N} (hi : i.1 + 1 = N) :
    minor A i = A.det := by
  suffices ∀ k (h : k ≤ N), k = N → (A.submatrix (Fin.castLE h) (Fin.castLE h)).det = A.det from this _ i.2 hi
  rintro k h rfl
  simp

theorem minor_one {R : Type} [CommRing R] (i : Fin N) : minor (1 : Matrix (Fin N) (Fin N) R) i = 1 := by
  rw [minor, Matrix.submatrix_one _ (Fin.castLE_injective _), Matrix.det_one]

theorem minor_mul {R : Type} [CommRing R] (A : Matrix (Fin N) (Fin N) R) {B : Matrix (Fin N) (Fin N) R}
    (hB : ∀ i j, j < i → B i j = 0) (i : Fin N) : minor (A * B) i = minor A i * minor B i := by
  rw [minor, minor, minor, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun r c => ?_
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective _ (Fin.castLE_injective (show i.1.succ ≤ N from i.2)) _ _ (fun k hk => ?_) fun k => rfl).symm
  rw [hB k _ ?_, mul_zero]
  simp only [Fin.range_castLE, Set.mem_ofPred_eq] at hk
  have := c.2
  simp only [Fin.lt_def, Fin.val_castLE]
  omega

variable [FiniteDimensional ℚ_[p] K]

theorem norm_minor {x : GL (Fin N) K} (hx : x ∈ iwahoriSubgroup₈ K N) (i : Fin N) : ‖minor x.val i‖ = 1 :=
  norm_det_eq (fun _ _ => (mem_iwahori_iff₆.1 hx).1.1 _ _) (fun _ => norm_diag hx _) fun _ _ h => (mem_iwahori_iff₆.1 hx).2 _ _ (Fin.lt_def.2 h)

theorem minor_ne {x : GL (Fin N) K} (hx : x ∈ iwahoriSubgroup₈ K N) (i : Fin N) : minor x.val i ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_minor hx i).trans_ne one_ne_zero)

def expo (w : Fin N → ℤ) (i : Fin N) : ℤ := w i + i - if h : i.1 + 1 < N then w ⟨_, h⟩ + i + 1 else 0

def val (w : Fin N → ℤ) (x : GL (Fin N) K) : ℤ_[p] := ∏ i, EF.Op.cyc (minor x⁻¹.val i ^ expo w i)

theorem val_one (w : Fin N → ℤ) : val w (1 : GL (Fin N) K) = 1 := by
  simp [val, minor_one, cyc_one]

theorem val_mul (w : Fin N → ℤ) {u : GL (Fin N) K} (hu : ∀ i j, j < i → u⁻¹.val i j = 0) (x : GL (Fin N) K) :
    val w (u * x) = val w u * val w x := by
  simp only [val, _root_.mul_inv_rev, Units.val_mul, minor_mul _ hu, mul_zpow, cyc_mul, Finset.prod_mul_distrib]
  rw [mul_comm]

theorem continuousAt_val (w : Fin N → ℤ) {x : GL (Fin N) K} (hx : x ∈ iwahoriSubgroup₈ K N) : ContinuousAt (val w) x := by
  refine tendsto_finsetProd _ fun i _ => ?_
  have hc : Continuous fun y : GL (Fin N) K => minor y⁻¹.val i :=
    (Units.continuous_coe_inv.matrix_submatrix _ _).matrix_det
  have h0 := minor_ne (inv_mem hx) i
  exact ContinuousAt.comp (g := EF.Op.cyc) (f := fun y : GL (Fin N) K => minor y⁻¹.val i ^ expo w i)
    (continuousAt_cyc (zpow_ne_zero _ h0)) (hc.continuousAt.zpow₀ _ (.inl h0))

variable (Λ : Type) [CommRing Λ] [Algebra (Z2 p) Λ]

def emb : ℤ_[p] →+* Λ := (algebraMap (Z2 p) Λ).comp Vec.toUnramifiedQuadraticIntegers

open Classical in
theorem referenceFunction_eq_ite (w : Fin N → ℤ) (x : GL (Fin N) K) : ref Λ w x = if x ∈ iwahoriSubgroup₈ K N then emb Λ (val w x) else 0 := by
  rw [ref, val, map_prod, ← map_prod]
  simp only [map_prod]
  rfl

theorem referenceFunction_of_mem (w : Fin N → ℤ) {x : GL (Fin N) K} (hx : x ∈ iwahoriSubgroup₈ K N) : ref Λ w x = emb Λ (val w x) := by
  rw [referenceFunction_eq_ite, if_pos hx]

theorem referenceFunction_of_notMem (w : Fin N → ℤ) {x : GL (Fin N) K} (hx : x ∉ iwahoriSubgroup₈ K N) : ref Λ w x = 0 := by
  rw [referenceFunction_eq_ite, if_neg hx]

theorem referenceFunction_one (w : Fin N → ℤ) : ref Λ w (1 : GL (Fin N) K) = 1 := by
  rw [referenceFunction_of_mem Λ w (one_mem _), val_one, map_one]

theorem referenceFunction_mul (w : Fin N → ℤ) {u : GL (Fin N) K} (hu : u ∈ iwahoriSubgroup₈ K N) (hu' : ∀ i j, j < i → u⁻¹.val i j = 0)
    (x : GL (Fin N) K) : ref Λ w (u * x) = ref Λ w u * ref Λ w x := by
  by_cases hx : x ∈ iwahoriSubgroup₈ K N
  · rw [referenceFunction_of_mem Λ w hx, referenceFunction_of_mem Λ w hu, referenceFunction_of_mem Λ w (mul_mem hu hx), val_mul w hu', map_mul]
  · rw [referenceFunction_of_notMem Λ w hx, referenceFunction_of_notMem Λ w fun h => hx ((Subgroup.mul_mem_cancel_left _ hu).1 h), mul_zero]

theorem support_referenceFunction (w : Fin N → ℤ) : (ref (K := K) Λ w).support ⊆ (iwahoriSubgroup₈ K N : Set (GL (Fin N) K)) := fun x hx => by
  by_contra c
  exact hx (referenceFunction_of_notMem Λ w c)

theorem reference_cen {𝔈 : Curve p} (F : Model 𝔈 K) (w : Fin N → ℤ) (z : (Z2 p)ˣ) (x : GL (Fin N) K) :
    ref Λ w (Vec.cen N F z * x) = ref Λ w (Vec.cen N F z) * ref Λ w x :=
  referenceFunction_mul Λ w (mem_iwahori_iff₆.2 ⟨Vec.GroupRingFactorisation.cen_mem F z, fun i j l => by
    rw [show Vec.cen N F z i j = 0 from Matrix.diagonal_apply_ne _ l.ne']; simp⟩) (fun i j l => by rw [← map_inv]; exact Matrix.diagonal_apply_ne _ l.ne') x

theorem p_mem [IsLocalRing Λ] [PComplete p Λ] : (p : Λ) ∈ IsLocalRing.maximalIdeal Λ := by
  have : IsAdicComplete (Ideal.span {(p : Λ)}) Λ := PComplete.out
  exact (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal Λ) bot_ne_top).le
    (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : Λ)}) (Ideal.mem_span_singleton_self _))

theorem isCont_referenceFunction [IsLocalRing Λ] [PComplete p Λ] (w : Fin N → ℤ) :
    EF.Op.IsCont (IsLocalRing.maximalIdeal Λ) (ref (K := K) Λ w) := by
  obtain ⟨ho, hc, -⟩ := IwAux.facts (F := K) (N := N) (ArtinSoluble.C.Rec.LF.proper p K) IwAux.tame (iwahoriSubgroup₈ K N) IwAux.iwahori_eq_local_iwahori
  have hcl := Subgroup.isClosed_of_isOpen _ ho
  refine ⟨IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (closure_minimal (support_referenceFunction Λ w) hcl),
    fun e => (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_⟩
  by_cases hx : x ∈ iwahoriSubgroup₈ K N
  · filter_upwards [ho.mem_nhds hx, (continuousAt_val w hx).eventually (Metric.closedBall_mem_nhds _
      (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-(e : ℤ))))] with y hy hd
    simp only [dist_eq_norm] at hd
    rw [Function.comp_apply, Function.comp_apply, referenceFunction_of_mem Λ w hy, referenceFunction_of_mem Λ w hx, Ideal.Quotient.eq, ← map_sub]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 hd)
    rw [← hc, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (p_mem Λ) e)
  · filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
    rw [Function.comp_apply, Function.comp_apply, referenceFunction_of_notMem Λ w hy, referenceFunction_of_notMem Λ w hx]

section tri
variable {R : Type} [CommRing R] (l : EF.Op.SquareMatrix₁₃ a R × EF.Op.SquareMatrix₁₃ b R) (y : Matrix (Fin a) (Fin b) R)

omit [Fact p.Prime] [FiniteDimensional ℚ_[p] K] in
theorem tri_cc (i j : Fin a) : EF.Op.tri l y (Fin.castAdd b i) (Fin.castAdd b j) = l.1 i j := by
  simp [EF.Op.tri, EF.Op.blk]

theorem blockTriangular_castAdd_natAdd₃ (i : Fin a) (j : Fin b) : EF.Op.tri l y (Fin.castAdd b i) (Fin.natAdd a j) = y i j := by
  simp [EF.Op.tri, EF.Op.blk]

theorem blockTriangular_natAdd_castAdd₄ (i : Fin b) (j : Fin a) : EF.Op.tri l y (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  simp [EF.Op.tri, EF.Op.blk]

theorem tri_nn (i j : Fin b) : EF.Op.tri l y (Fin.natAdd a i) (Fin.natAdd a j) = l.2 i j := by
  simp [EF.Op.tri, EF.Op.blk]

theorem det_tri : (EF.Op.tri l y).det = l.1.det * l.2.det := by
  simp [EF.Op.tri, EF.Op.blk, Matrix.det_fromBlocks_zero₂₁]

theorem minor_tri_left (i : Fin a) : minor (EF.Op.tri l y) (Fin.castAdd b i) = minor l.1 i := by
  refine congrArg Matrix.det (Matrix.ext fun r c => ?_)
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, ← tri_cc l y]
  exact congrArg₂ _ (Fin.ext rfl) (Fin.ext rfl)

theorem minor_tri_right (j : Fin b) : minor (EF.Op.tri l y) (Fin.natAdd a j) = l.1.det * minor l.2 j := by
  have h : a + j.1.succ ≤ a + b := Nat.add_le_add_left j.2 a
  let u := Fin.castLE (show j.1.succ ≤ b from j.2)
  have e : (EF.Op.tri l y).submatrix (Fin.castLE h) (Fin.castLE h) =
      EF.Op.tri (l.1, l.2.submatrix u u) (y.submatrix id u) := by
    have hl (i : Fin a) : Fin.castLE h (Fin.castAdd j.1.succ i) = Fin.castAdd b i := Fin.ext rfl
    have hr (i : Fin j.1.succ) : Fin.castLE h (Fin.natAdd a i) = Fin.natAdd a (u i) := Fin.ext rfl
    refine Matrix.ext fun r c => ?_
    rw [Matrix.submatrix_apply]
    induction r using Fin.addCases <;> induction c using Fin.addCases <;>
      simp only [hl, hr, tri_cc, blockTriangular_castAdd_natAdd₃, blockTriangular_natAdd_castAdd₄, tri_nn, Matrix.submatrix_apply, id_eq]
  refine Eq.trans ?_ ((congrArg Matrix.det e).trans (det_tri _ _))
  rfl

end tri

theorem mem_iwahori_iff_of_eq_blockTriangular {g : GL (Fin (a + b)) K} {l : GL (Fin a) K × GL (Fin b) K} {y : Matrix (Fin a) (Fin b) K}
    (hg : g.val = EF.Op.tri (l.1.val, l.2.val) y) :
    g ∈ iwahoriSubgroup₈ K (a + b) ↔ l.1 ∈ iwahoriSubgroup₈ K a ∧ l.2 ∈ iwahoriSubgroup₈ K b ∧ ∀ r c, ‖y r c‖ ≤ 1 := by
  have hdet : ‖g.val.det‖ = ‖l.1.val.det‖ * ‖l.2.val.det‖ := by rw [hg, det_tri, norm_mul]
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_iwahori_iff₆.1 h
    have i1 (i j) : ‖l.1.val i j‖ ≤ 1 := by have := h1 (Fin.castAdd b i) (Fin.castAdd b j); rwa [hg, tri_cc] at this
    have i2 (i j) : ‖l.2.val i j‖ ≤ 1 := by have := h1 (Fin.natAdd a i) (Fin.natAdd a j); rwa [hg, tri_nn] at this
    have hh : ‖l.1.val.det‖ * ‖l.2.val.det‖ = 1 := hdet.symm.trans h2
    have d1 := norm_det_le i1
    have d2 := norm_det_le i2
    refine ⟨mem_iwahori_iff₆.2 ⟨⟨i1, ?_⟩, fun i j l' => ?_⟩, mem_iwahori_iff₆.2 ⟨⟨i2, ?_⟩, fun i j l' => ?_⟩, fun r c => ?_⟩
    · change ‖l.1.val.det‖ = 1
      nlinarith [norm_nonneg l.1.val.det]
    · have := h3 (Fin.castAdd b i) (Fin.castAdd b j) l'
      rwa [hg, tri_cc] at this
    · change ‖l.2.val.det‖ = 1
      nlinarith [norm_nonneg l.2.val.det]
    · have := h3 (Fin.natAdd a i) (Fin.natAdd a j) (by simp only [Fin.lt_def, Fin.val_natAdd] at l' ⊢; omega)
      rwa [hg, tri_nn] at this
    · have := h1 (Fin.castAdd b r) (Fin.natAdd a c)
      rwa [hg, blockTriangular_castAdd_natAdd₃] at this
  · rintro ⟨h1, h2, hy⟩
    obtain ⟨⟨i1, d1⟩, l1⟩ := mem_iwahori_iff₆.1 h1
    obtain ⟨⟨i2, d2⟩, l2⟩ := mem_iwahori_iff₆.1 h2
    refine mem_iwahori_iff₆.2 ⟨⟨fun r c => ?_, ?_⟩, fun r c hrc => ?_⟩
    · rw [hg]
      induction r using Fin.addCases <;> induction c using Fin.addCases <;>
        simp only [tri_cc, blockTriangular_castAdd_natAdd₃, blockTriangular_natAdd_castAdd₄, tri_nn, norm_zero, zero_le_one, i1, i2, hy]
    · change ‖g.val.det‖ = 1
      rw [hdet, show ‖l.1.val.det‖ = 1 from d1, show ‖l.2.val.det‖ = 1 from d2, one_mul]
    · rw [hg]
      induction r using Fin.addCases with
      | left i =>
        induction c using Fin.addCases with
        | left j => rw [tri_cc]; exact l1 i j hrc
        | right j =>
          simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hrc
          omega
      | right i =>
        induction c using Fin.addCases with
        | left j => rw [blockTriangular_natAdd_castAdd₄, norm_zero]; exact one_pos
        | right j => rw [tri_nn]; exact l2 i j (by simp only [Fin.lt_def, Fin.val_natAdd] at hrc ⊢; omega)

omit [FiniteDimensional ℚ_[p] K] in
theorem rad_upper (m : Matrix (Fin a) (Fin b) K) (r c : Fin (a + b)) (h : c < r) :
    (EF.Op.rad m)⁻¹.val r c = 0 := by
  change EF.Op.tri 1 (-m) r c = 0
  induction r using Fin.addCases with
  | left i =>
    induction c using Fin.addCases with
    | left j => rw [tri_cc]; exact Matrix.one_apply_ne (fun e => h.ne (e ▸ rfl))
    | right j =>
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h
      omega
  | right i =>
    induction c using Fin.addCases with
    | left j => exact blockTriangular_natAdd_castAdd₄ ..
    | right j => rw [tri_nn]; exact Matrix.one_apply_ne (fun e => h.ne (e ▸ rfl))

theorem rad_mem {m : Matrix (Fin a) (Fin b) K} (hm : m ∈ EF.Op.radInt K a b) : EF.Op.rad m ∈ iwahoriSubgroup₈ K (a + b) :=
  (mem_iwahori_iff_of_eq_blockTriangular (l := 1) rfl).2 ⟨one_mem _, one_mem _, hm⟩

theorem val_rad (w : Fin (a + b) → ℤ) (m : Matrix (Fin a) (Fin b) K) : val w (EF.Op.rad m) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  suffices h : minor (EF.Op.rad m)⁻¹.val i = 1 by rw [h, _root_.one_zpow, cyc_one]
  change minor (EF.Op.tri 1 (-m)) i = 1
  induction i using Fin.addCases with
  | left i => rw [minor_tri_left]; exact minor_one i
  | right i => rw [minor_tri_right]; simp [minor_one]

theorem referenceFunction_radicalInvariant (w : Fin (a + b) → ℤ) : EF.Op.RadInv (ref (K := K) Λ w) := fun m hm g => by
  rw [referenceFunction_mul Λ w (rad_mem hm) (rad_upper m) g, referenceFunction_of_mem Λ w (rad_mem hm), val_rad, map_one, one_mul]

omit [Fact p.Prime] in
theorem sum_minorExponent [NeZero N] (w : Fin N → ℤ) : ∑ i, expo w i = w 0 := by
  let g : ℕ → ℤ := fun j => if h : j < N then w ⟨j, h⟩ + j else 0
  have e (i : Fin N) : expo w i = g i - g (i + 1) := by
    simp only [expo, g, dif_pos i.2, Fin.eta]
    split_ifs with h
    · push_cast; ring
    · rfl
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => g i - g (i + 1)), Finset.sum_range_sub']
  simp [g, NeZero.pos N]

omit [Fact p.Prime] in
theorem expo_append_castAdd [NeZero b] (w : Fin a → ℤ) (w' : Fin b → ℤ) (i : Fin a) :
    expo (Fin.append w w') (Fin.castAdd b i) = expo w i + if i.1 + 1 = a then -(w' 0 + a) else 0 := by
  have := i.2
  have := NeZero.pos b
  simp only [expo, Fin.append_left, Fin.val_castAdd]
  rw [dif_pos (show i.1 + 1 < a + b by omega)]
  by_cases h : i.1 + 1 < a
  · rw [dif_pos h, if_neg h.ne, show (⟨i.1 + 1, _⟩ : Fin (a + b)) = Fin.castAdd b ⟨i.1 + 1, h⟩ from rfl, Fin.append_left]
    ring
  · rw [dif_neg h, if_pos (by omega), show (⟨i.1 + 1, _⟩ : Fin (a + b)) = Fin.natAdd a (0 : Fin b) from
      Fin.ext (by simp; omega), Fin.append_right]
    have : (i.1 : ℤ) + 1 = a := by omega
    linarith

omit [Fact p.Prime] in
theorem expo_append_natAdd (w : Fin a → ℤ) (w' : Fin b → ℤ) (j : Fin b) :
    expo (Fin.append w w') (Fin.natAdd a j) = expo w' j + if j.1 + 1 = b then (a : ℤ) else 0 := by
  have := j.2
  simp only [expo, Fin.append_right, Fin.val_natAdd]
  by_cases h : j.1 + 1 < b
  · rw [dif_pos h, if_neg h.ne, dif_pos (show a + j.1 + 1 < a + b by omega),
      show (⟨a + j.1 + 1, _⟩ : Fin (a + b)) = Fin.natAdd a ⟨j.1 + 1, h⟩ from Fin.ext (Nat.add_assoc _ _ _), Fin.append_right]
    push_cast; ring
  · rw [dif_neg h, if_pos (by omega), dif_neg (show ¬ a + j.1 + 1 < a + b by omega)]
    push_cast; ring

omit [Fact p.Prime] in
theorem prod_last {G : Type} [CommMonoid G] [NeZero N] (f : Fin N → ℤ → G) (h0 : ∀ i, f i 0 = 1) (k : ℤ) :
    ∏ i : Fin N, f i (if i.1 + 1 = N then k else 0) = f ⟨N - 1, by have := NeZero.pos N; omega⟩ k := by
  have := NeZero.pos N
  rw [Finset.prod_eq_single (⟨N - 1, by omega⟩ : Fin N) (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [if_pos (show N - 1 + 1 = N by omega)]
  · rw [if_neg fun c => hi (Fin.ext (show i.1 = N - 1 by omega)), h0]

set_option maxHeartbeats 1600000 in
theorem val_levi [NeZero a] [NeZero b] (w : Fin a → ℤ) (w' : Fin b → ℤ) {l : GL (Fin a) K × GL (Fin b) K}
    (h1 : l.1 ∈ iwahoriSubgroup₈ K a) (h2 : l.2 ∈ iwahoriSubgroup₈ K b) :
    EF.Op.cyc l.2.val.det ^ a * val (Fin.append w w') (EF.Op.levi l) = val w l.1 * val w' l.2 := by
  have ha := NeZero.pos a
  have hb := NeZero.pos b
  set A := (l.1⁻¹).val with hA
  set B := (l.2⁻¹).val with hB
  have eA : ∀ i, minor A i ≠ 0 := minor_ne (inv_mem h1)
  have eB : ∀ i, minor B i ≠ 0 := minor_ne (inv_mem h2)
  have dA : minor A ⟨a - 1, by omega⟩ = A.det := minor_last _ (by simp; omega)
  have dB : minor B ⟨b - 1, by omega⟩ = B.det := minor_last _ (by simp; omega)
  have A0 : A.det ≠ 0 := dA ▸ eA _
  have e : (EF.Op.levi l)⁻¹.val = EF.Op.tri (A, B) 0 := by rw [← map_inv]; rfl
  have hl : ∏ i, EF.Op.cyc (minor A i ^ expo (Fin.append w w') (Fin.castAdd b i)) =
      val w l.1 * EF.Op.cyc (A.det ^ (-(w' 0 + a))) := by
    rw [Finset.prod_congr rfl fun i _ => by rw [expo_append_castAdd, cyc_add (eA i)], Finset.prod_mul_distrib,
      prod_last (fun i k => EF.Op.cyc (minor A i ^ k)) (fun i => by rw [zpow_zero, cyc_one]), dA]
    rfl
  have hr : ∏ j, EF.Op.cyc ((A.det * minor B j) ^ expo (Fin.append w w') (Fin.natAdd a j)) =
      EF.Op.cyc (A.det ^ (w' 0 + a)) * (val w' l.2 * EF.Op.cyc (B.det ^ (a : ℤ))) := by
    rw [Finset.prod_congr rfl fun j _ => by rw [mul_zpow, cyc_mul, expo_append_natAdd, cyc_add (eB j)],
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, cyc_sum _ A0, Finset.sum_add_distrib, sum_minorExponent,
      prod_last (fun j k => EF.Op.cyc (minor B j ^ k)) (fun j => by rw [zpow_zero, cyc_one]), dB]
    congr 3
    rw [Finset.sum_eq_single (⟨b - 1, by omega⟩ : Fin b) (fun i _ hi => if_neg fun c => hi (Fin.ext (show i.1 = b - 1 by omega)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos (show b - 1 + 1 = b by omega)]
  have c1 : EF.Op.cyc l.2.val.det ^ a * EF.Op.cyc (B.det ^ (a : ℤ)) = 1 := by
    rw [zpow_natCast]
    change cycHom (K := K) l.2.val.det ^ a * cycHom (B.det ^ a) = 1
    rw [map_pow, ← mul_pow, ← map_mul, ← Matrix.det_mul, hB, Units.mul_inv, Matrix.det_one, map_one, one_pow]
  have c2 : EF.Op.cyc (A.det ^ (-(w' 0 + a))) * EF.Op.cyc (A.det ^ (w' 0 + a)) = 1 := by
    rw [← cyc_add A0, neg_add_cancel, zpow_zero, cyc_one]
  rw [show val (Fin.append w w') (EF.Op.levi l) = _ from Fin.prod_univ_add _]
  simp only [e, minor_tri_left, minor_tri_right]
  rw [hl, hr]
  calc _ = (EF.Op.cyc l.2.val.det ^ a * EF.Op.cyc (B.det ^ (a : ℤ))) *
        (EF.Op.cyc (A.det ^ (-(w' 0 + a))) * EF.Op.cyc (A.det ^ (w' 0 + a))) * (val w l.1 * val w' l.2) := by ring
    _ = _ := by rw [c1, c2, one_mul, one_mul]

theorem constantTerm_referenceFunction_append [NeZero a] [NeZero b] (w : Fin a → ℤ) (w' : Fin b → ℤ) (l : GL (Fin a) K × GL (Fin b) K) :
    EF.Op.cterm (ref Λ (Fin.append w w')) l = ref Λ w l.1 * ref Λ w' l.2 := by
  have key (m : Matrix (Fin a) (Fin b) K) : EF.Op.rad m * EF.Op.levi l ∈ iwahoriSubgroup₈ K (a + b) ↔
      l.1 ∈ iwahoriSubgroup₈ K a ∧ l.2 ∈ iwahoriSubgroup₈ K b ∧ ∀ r c, ‖(m * l.2.val) r c‖ ≤ 1 :=
    mem_iwahori_iff_of_eq_blockTriangular (g := EF.Op.rad m * EF.Op.levi l) (by
      change EF.Op.tri 1 m * EF.Op.tri (l.1.val, l.2.val) 0 = _
      rw [EF.Op.tri_mul]; simp)
  simp only [EF.Op.cterm, EF.Op.cosetSum]
  by_cases h : l.1 ∈ iwahoriSubgroup₈ K a ∧ l.2 ∈ iwahoriSubgroup₈ K b
  swap
  · have z : ∀ m, ref Λ (Fin.append w w') (EF.Op.rad m * EF.Op.levi l) = 0 := fun m =>
      referenceFunction_of_notMem Λ _ fun c => h ⟨((key m).1 c).1, ((key m).1 c).2.1⟩
    simp only [z, finsum_zero, smul_zero]
    rcases not_and_or.1 h with c | c <;> rw [referenceFunction_of_notMem Λ _ c] <;> simp
  have lev : EF.Op.levi l ∈ iwahoriSubgroup₈ K (a + b) :=
    (mem_iwahori_iff_of_eq_blockTriangular (g := EF.Op.levi l) rfl).2 ⟨h.1, h.2, fun r c => by simp⟩
  have cl {m : Matrix (Fin a) (Fin b) K} (hm : m ∈ AddSubgroup.closure (EF.Op.radInt K a b)) :
      m ∈ EF.Op.radInt K a b := by
    induction hm using AddSubgroup.closure_induction with
    | mem x hx => exact hx
    | zero => exact fun r c => by simp
    | add x y _ _ hx hy => exact fun r c => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx r c) (hy r c))
    | neg x _ hx => exact fun r c => (norm_neg (x r c)).trans_le (hx r c)
  rw [finsum_eq_single _ (0 : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (EF.Op.radInt K a b)) fun q hq => ?_]
  · rw [referenceFunction_radicalInvariant Λ (Fin.append w w') _ (cl ((QuotientAddGroup.eq_zero_iff _).1 (QuotientAddGroup.out_eq' _))) _,
      referenceFunction_of_mem Λ _ lev, referenceFunction_of_mem Λ _ h.1, referenceFunction_of_mem Λ _ h.2, Algebra.smul_def, ← map_mul (emb Λ) (val w l.1)]
    change emb Λ (EF.Op.cyc l.2.val.det ^ a) * _ = _
    rw [← map_mul, val_levi w w' h.1 h.2]
  · refine referenceFunction_of_notMem Λ _ fun c => hq ?_
    rw [← QuotientAddGroup.out_eq' q]
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure fun r s => ?_)
    have hi := (mem_iwahori_iff₆.1 (inv_mem h.2)).1.1
    have := ((key _).1 c).2.2
    rw [← Matrix.mul_one q.out, ← Units.mul_inv l.2, ← Matrix.mul_assoc, Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ =>
      (norm_mul_le _ _).trans (mul_le_one₀ (this r k) (norm_nonneg _) (hi k s))

end ArtinAllFieldsProofs.DistributionProduct.ReferenceFunctionExponents
