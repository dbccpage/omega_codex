import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.LocalRestrictionInduction
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalParameterResInd
variable {x y : LF} {k l m n : ℕ}

theorem isTensor_iff_par_eq (V : WD x n) (V' : WD x m) (U : WD x l) :
    V.IsTensorProductWD V' U ↔ par U = SymmetricPowerDeduction.Loc.tenP (par V) (par V') := WeilDeligneDictionary.Fin1.parameterTensorCompat_holds x (chosenModel x) n m l V V' U
theorem exists_isTensor₃ (V : WD x n) (V' : WD x m) : ∃ U : WD x (n * m), V.IsTensorProductWD V' U :=
  ⟨WeilDeligneDictionary.WeilDeligneTensorProduct.U0 (chosenModel x) V V', (isTensor_iff_par_eq _ _ _).2 (WeilDeligneDictionary.WeilDeligneTensorProduct.par_U0 _ _ _)⟩
theorem isTensor_unique₂ {V : WD x n} {V' : WD x m} {U U' : WD x l} (h : V.IsTensorProductWD V' U) (h' : V.IsTensorProductWD V' U') : U.Iso U' :=
  (iso_iff _ _).2 (((isTensor_iff_par_eq _ _ _).1 h).trans ((isTensor_iff_par_eq _ _ _).1 h').symm)
theorem isTensor_congr {V W : WD x n} {V' : WD x m} {U U' : WD x l} (hV : V.Iso W) (hU : U.Iso U') (h : V.IsTensorProductWD V' U) :
    W.IsTensorProductWD V' U' := by
  rw [isTensor_iff_par_eq, ← (iso_iff _ _).1 hU, ← (iso_iff _ _).1 hV]
  exact (isTensor_iff_par_eq _ _ _).1 h
theorem isTensor_symm₂ {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U) : V'.IsTensorProductWD V U := by
  obtain ⟨hl, t, hs, ht⟩ := h
  refine ⟨hl.trans (mul_comm _ _), t.flip, ?_, fun a b => ⟨?_, fun w => (ht b a).2 w⟩⟩
  · rw [← hs]; congr 1; ext c; exact ⟨fun ⟨a, b, h⟩ => ⟨b, a, h⟩, fun ⟨a, b, h⟩ => ⟨b, a, h⟩⟩
  · simp only [LinearMap.flip_apply]
    rw [(ht b a).1, add_comm]

theorem dual_iff (V U : WD x n) : V.IsDual U ↔ par U = SymmetricPowerDeduction.Loc.dualP (par V) := WeilDeligneDictionary.Fin1.pDual x (chosenModel x) n V U
theorem dual_ex (V : WD x n) : ∃ U, V.IsDual U :=
  ⟨WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne V, (dual_iff _ _).2 (WeilDeligneDictionary.WeilDeligneDualParameter.par_dualWD_eq_dualP _ _)⟩
theorem dual_uniq {V U U' : WD x n} (h : V.IsDual U) (h' : V.IsDual U') : U.Iso U' :=
  (iso_iff _ _).2 (((dual_iff _ _).1 h).trans ((dual_iff _ _).1 h').symm)
theorem dual_cong {V U U' : WD x n} (hU : U.Iso U') (h : V.IsDual U) : V.IsDual U' := by
  rw [dual_iff, ← (iso_iff _ _).1 hU]
  exact (dual_iff _ _).1 h
theorem dual_symm {V U : WD x n} (h : V.IsDual U) : U.IsDual V := by
  obtain ⟨B, h1, h2⟩ := h
  have hB : IsUnit ((B.val)ᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact B.isUnit
  refine ⟨hB.unit, ?_, fun w => ?_⟩
  · have := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul] at this
    rw [IsUnit.unit_spec, this, neg_neg]
  · have := congrArg Matrix.transpose (h2 w)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← mul_assoc] at this
    rw [IsUnit.unit_spec]
    exact this

theorem sum_iff {ι : Type} [Fintype ι] {d : ι → ℕ} (V : ∀ i, WD x (d i)) (s : ι → ℝ) (U : WD x n) :
    WD.IsSum V (fun i => (s i : ℂ)) U ↔ par U = ∑ i, SymmetricPowerDeduction.Loc.shift (s i) (par (V i)) :=
  WeilDeligneDictionary.Fin1.pSum x (chosenModel x) ι d V s n U
theorem sum_ex {ι : Type} [Fintype ι] {d : ι → ℕ} (V : ∀ i, WD x (d i)) (hn : n = ∑ i, d i) :
    ∃ U : WD x n, WD.IsSum V 0 U := by
  obtain ⟨U, hU⟩ := par_ex (n := n) (∑ i, par (V i)) (by
    rw [WeilDeligneDictionary.WeilDeligneInductionTransport.parameterDim_sum, hn]
    exact Finset.sum_congr rfl fun i _ => dim_par _ _)
  refine ⟨U, ?_⟩
  have h : (0 : ι → ℂ) = fun i => (((0 : ι → ℝ) i : ℝ) : ℂ) := funext fun i => by simp
  rw [h, sum_iff, hU]
  simp

theorem iso_tr {V U : WD x n} (h : V.Iso U) (w : x.W) : V.tr w = U.tr w := by
  obtain ⟨X, -, h2⟩ := h
  have : U.ρ w = X.val * V.ρ w * (X⁻¹ : GL (Fin n) ℂ).val := by
    rw [← h2 w, mul_assoc, X.mul_inv, mul_one]
  rw [WD.tr, WD.tr, this, Matrix.trace_units_conj]

theorem unr_iff (V : WD x n) : V.Unr ↔ V.N = 0 ∧ ∀ w, deg w = 0 → V.ρ w = 1 := by
  simp only [WD.Unr, WD.inv, iInf_eq_top, LinearMap.ker_eq_top]
  refine and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [← sub_eq_zero (a := V.ρ w) (b := 1)]
  exact ⟨fun h => Matrix.toLin'.injective (h.trans (map_zero _).symm), fun h => by rw [h]; simp⟩

theorem ext_span {S : Submodule ℂ (Fin n → ℂ)} (hS : S = ⊤) {A B : Mat n} (h : ∀ a ∈ S, A *ᵥ a = B *ᵥ a) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun a => h a (hS ▸ Submodule.mem_top))

theorem fix_span {ι : Sort*} {d : ι → ℕ} (A B : Mat n) (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ)
    (hs : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) (h : ∀ i, A * j i = B * j i) : A = B := by
  refine Matrix.toLin'.injective (LinearMap.ext fun a => ?_)
  have : ⨆ i, LinearMap.range (j i).mulVecLin ≤ LinearMap.eqLocus (Matrix.toLin' A) (Matrix.toLin' B) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨b, rfl⟩
    show A *ᵥ (j i *ᵥ b) = B *ᵥ (j i *ᵥ b)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h i]
  rw [hs] at this
  exact this (Submodule.mem_top (x := a))

theorem unr_sum {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {U : WD x n}
    (h : WD.IsSum V 0 U) (hV : ∀ i, (V i).Unr) : U.Unr := by
  obtain ⟨-, j, hs, hj⟩ := h
  refine (unr_iff _).2 ⟨fix_span _ _ j hs fun i => ?_, fun w hw => fix_span _ _ j hs fun i => ?_⟩
  · rw [(hj i).1, ((unr_iff _).1 (hV i)).1]; simp
  · rw [(hj i).2 w, ((unr_iff _).1 (hV i)).2 w hw]
    simp [nrm, hw]

theorem unramified_of_isTensor {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U) (hV : V.Unr) (hV' : V'.Unr) :
    U.Unr := by
  obtain ⟨-, t, hs, ht⟩ := h
  rw [unr_iff] at hV hV' ⊢
  have key : ∀ A B : Mat l, (∀ a b, A *ᵥ t a b = B *ᵥ t a b) → A = B := fun A B h => by
    refine Matrix.toLin'.injective (LinearMap.ext_on hs ?_)
    rintro _ ⟨a, b, rfl⟩
    exact h a b
  refine ⟨key _ _ fun a b => ?_, fun w hw => key _ _ fun a b => ?_⟩
  · rw [(ht a b).1, hV.1, hV'.1]; simp
  · rw [(ht a b).2 w, hV.2 w hw, hV'.2 w hw]; simp

theorem unr_dual {V U : WD x n} (h : V.IsDual U) (hV : V.Unr) : U.Unr := by
  obtain ⟨B, h1, h2⟩ := h
  rw [unr_iff] at hV ⊢
  refine ⟨?_, fun w hw => ?_⟩
  · have : B.val * U.N = 0 := by rw [← neg_eq_zero, ← h1, hV.1]; simp
    exact B.isUnit.mul_right_eq_zero.1 this
  · have := h2 w
    rw [hV.2 w hw, Matrix.transpose_one, one_mul] at this
    exact B.isUnit.mul_eq_left.1 this

theorem im_ex (e : Ext x y) : ∃ f : ℕ, y.q = x.q ^ f ∧ ∀ w' : y.W, ∃ w : x.W, e.Im w' w ∧ deg w = f * deg w' := by
  obtain ⟨f, -, h1, h2, -⟩ := (WeilDeligneTheory.weil.sub (chosenModel x).pt (up e).pt (up_le e)).2
  refine ⟨f, by rw [← (up e).q, ← (chosenModel x).q, h1], fun w' => ?_⟩
  have hm : ((up e).θ w' : CharactersWithLocalConditions.G) ∈ (chosenModel x).pt.W := ((WeilDeligneTheory.weil.sub _ _ (up_le e)).1.le ((up e).θ w').2).1
  refine ⟨(chosenModel x).θ.symm ⟨_, hm⟩, (up_im e _ _).2 (by simp), ?_⟩
  rw [← (chosenModel x).deg, ← (up e).deg, MulEquiv.apply_symm_apply]
  exact h2 _ ((up e).θ w').2

theorem unr_res {e : Ext x y} {V : WD x n} {U : WD y n} (h : WD.IsRes e V U) (hV : V.Unr) : U.Unr := by
  obtain ⟨X, h1, h2⟩ := h
  rw [unr_iff] at hV ⊢
  refine ⟨?_, fun w' hw' => ?_⟩
  · rw [hV.1, mul_zero] at h1
    exact X.isUnit.mul_left_eq_zero.1 h1
  · obtain ⟨f, -, hf⟩ := im_ex e
    obtain ⟨w, hw, hd⟩ := hf w'
    have := h2 w' w hw
    rw [hV.2 w (by simp [hd, hw']), mul_one] at this
    exact X.isUnit.mul_eq_right.1 this

theorem im_onto (e : Ext x y) (hq : y.q = x.q ^ e.deg) (hx : 1 < x.q) (hd : 0 < e.deg) (w : x.W) (hw : deg w = 0) :
    ∃ w' : y.W, e.Im w' w ∧ deg w' = 0 := by
  obtain ⟨f, -, h1, h2, -⟩ := (WeilDeligneTheory.weil.sub (chosenModel x).pt (up e).pt (up_le e)).2
  rw [(up e).q, (chosenModel x).q, hq] at h1
  have hf : f = e.deg := (Nat.pow_right_injective hx h1).symm
  let φ : x.W →* Multiplicative ℤ := MonoidHom.mk' (fun u => Multiplicative.ofAdd (deg u)) fun a b => rfl
  let H : Subgroup x.W := (up e).pt.W.comap ((chosenModel x).pt.W.subtype.comp (chosenModel x).θ.toMonoidHom)
  let K : Subgroup x.W := (AddSubgroup.zmultiples (e.deg : ℤ)).toSubgroup.comap φ
  have hφ : Function.Surjective φ := fun d => ⟨WeilDeligneDictionary.WeilDeligneLFactor.modelFrobenius (chosenModel x) ^ (-d.toAdd), by
    rw [map_zpow]
    show Multiplicative.ofAdd (deg (WeilDeligneDictionary.WeilDeligneLFactor.modelFrobenius (chosenModel x))) ^ (-d.toAdd) = d
    rw [WeilDeligneDictionary.WeilDeligneLFactor.deg_modelFrobenius, ← ofAdd_zsmul]
    simp⟩
  have hle : H ≤ K := fun u hu => by
    show deg u ∈ AddSubgroup.zmultiples (e.deg : ℤ)
    rw [Int.mem_zmultiples_iff, ← (chosenModel x).deg u]
    refine (h2 _ hu).symm ▸ ?_
    rw [hf]
    exact dvd_mul_right _ _
  have hH : H.index = e.deg := by
    rw [up_deg e, Subgroup.index_comap]
    congr 1
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (chosenModel x).θ.surjective, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  have hK : K.index = e.deg := by
    rw [Subgroup.index_comap_of_surjective _ hφ, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]
  have hKH : K ≤ H := by
    have := Subgroup.relIndex_mul_index hle
    rw [hH, hK] at this
    exact Subgroup.relIndex_eq_one.1 ((mul_eq_right₀ hd.ne').1 this)
  have hm : w ∈ K := by
    show deg w ∈ AddSubgroup.zmultiples (e.deg : ℤ)
    rw [hw]; exact zero_mem _
  refine ⟨(up e).θ.symm ⟨_, hKH hm⟩, (up_im e _ _).2 (by simp), ?_⟩
  rw [← (up e).deg, MulEquiv.apply_symm_apply]
  have h3 := h2 _ (hKH hm)
  have h4 := (chosenModel x).deg w
  rw [hw] at h4
  rcases mul_eq_zero.1 (h3.symm.trans h4) with h | h
  · exact absurd (Int.ofNat_eq_zero.1 h) (by omega)
  · exact h

theorem deg_conj (g w : x.W) : deg (g⁻¹ * w * g) = deg w := by
  simp [deg]

theorem unr_ind {ι : Type} [Fintype ι] {z : ι → LF} {e : ∀ i, Ext x (z i)} {V : ∀ i, WD (z i) m} {U : WD x n}
    (h : WD.IsInd e V U) (hx : 1 < x.q) (hq : ∀ i, (z i).q = x.q ^ (e i).deg) (hd : ∀ i, 0 < (e i).deg)
    (hV : ∀ i, (V i).Unr) : U.Unr := by
  obtain ⟨-, j, hs, hj⟩ := h
  rw [iSup_sigma'] at hs
  refine (unr_iff _).2 ⟨fix_span _ _ _ hs fun p => ?_, fun w hw => fix_span _ _ _ hs fun p => ?_⟩
  · obtain ⟨i, g⟩ := p
    have h0 : U.N * j i = 0 := by rw [(hj i).1, ((unr_iff _).1 (hV i)).1, Matrix.mul_zero]
    have hr := U.rel g
    have hne : nrm (1 : ℂ) g ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.2 (by omega)))
    show U.N * (U.ρ g * j i) = 0 * _
    rw [Matrix.zero_mul, ← Matrix.mul_assoc]
    refine (smul_eq_zero.1 (?_ : nrm 1 g • (U.N * U.ρ g * j i) = 0)).resolve_left hne
    rw [← Matrix.smul_mul, ← hr, Matrix.mul_assoc, h0, Matrix.mul_zero]
  · obtain ⟨i, g⟩ := p
    obtain ⟨w', hi, hw'⟩ := im_onto (e i) (hq i) hx (hd i) (g⁻¹ * w * g) ((deg_conj g w).trans hw)
    have := (hj i).2 w' _ hi
    rw [((unr_iff _).1 (hV i)).2 w' hw', Matrix.mul_one] at this
    show U.ρ w * (U.ρ g * j i) = 1 * (U.ρ g * j i)
    rw [Matrix.one_mul]
    calc U.ρ w * (U.ρ g * j i) = U.ρ g * (U.ρ (g⁻¹ * w * g) * j i) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, ← map_mul]; group
      _ = U.ρ g * j i := by rw [this]

end ArtinGaloisProofs.LocalParameterResInd
