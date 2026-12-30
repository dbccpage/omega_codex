import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.Admissibility
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EvenMatrixIdentities
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def Pat : EvenUnitaryIndex n → EvenUnitaryIndex n → Prop
  | .inl _, .inr _ => False
  | _, _ => True
theorem isOutsideUpperRightBlock_of_not (i l j : EvenUnitaryIndex n) (h : Pat i j) (hl : ¬ Pat i l) : Pat l j := by
  rcases i with i | i <;> rcases l with l | l <;> rcases j with j | j <;> simp_all [Pat]
theorem isOutsideUpperRightBlock_swap (i j : EvenUnitaryIndex n) (h : Pat i j) : Pat (Sum.swap j) (Sum.swap i) := by
  rcases i with i | i <;> rcases j with j | j <;> simp_all [Pat]
theorem evenUnitaryForm_mul_apply {A : Type} [CommRing A] (X : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A) (i j) :
    (EvenFormMatrix n A * X) i j = X (Sum.swap i) j := by
  rcases i with i | i <;> simp [EvenFormMatrix, Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
theorem mul_evenUnitaryForm_apply {A : Type} [CommRing A] (X : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A) (i j) :
    (X * EvenFormMatrix n A) i j = X i (Sum.swap j) := by
  rcases j with j | j <;> simp [EvenFormMatrix, Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
theorem s_mat_inv_apply (k : LocalEvenUnitary n v) (i j) : mat k⁻¹ i j = star (mat k (Sum.swap j) (Sum.swap i)) := by
  rw [mat_inv evenFormMatrix_mul_self, mul_evenUnitaryForm_apply, evenUnitaryForm_mul_apply, conjTranspose_apply]
theorem one_swap (i j : EvenUnitaryIndex n) : (1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (SemilocalCompletion v)) i j =
    star ((1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (SemilocalCompletion v)) (Sum.swap j) (Sum.swap i)) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [one_apply, eq_comm] <;> split_ifs <;> simp
def δm (v : V E) (m : ℕ) : ℝ := (residueCardAbove v)⁻¹ ^ m
theorem δm_pos (m : ℕ) : 0 < δm v m := pow_pos (inv_pos.2 (residueCardAbove_pos₂ v)) m
theorem δm_le (m : ℕ) : δm v m ≤ 1 := pow_le_one₀ (inv_nonneg.2 (residueCardAbove_pos₂ v).le) (inv_le_one_of_one_le₀ (one_lt_placeResidueCard v).le)
theorem sub_one_int {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) (i j) : ‖(mat k - 1) i j‖ ≤ 1 := by
  rw [Matrix.sub_apply, sub_eq_add_neg]; exact localAlgebra_norm_add_le (mem_evenUnitaryIntegralPoints_iff.1 hk i j) (by rw [norm_neg]; exact one_int i j)
def UnipotentCongruenceSubgroup (n : ℕ) (v : V E) (m : ℕ) : Subgroup (LocalEvenUnitary n v) where
  carrier := {k | k ∈ EvenUnitaryIntegralPoints n v ∧ ∀ i j, Pat i j → ‖(mat k - 1) i j‖ ≤ δm v m}
  one_mem' := ⟨one_mem _, fun i j _ => by simp [mat]; exact (δm_pos m).le⟩
  mul_mem' := fun {x y} hx hy => by
    refine ⟨mul_mem hx.1 hy.1, fun i j hij => ?_⟩
    have e : mat (x * y) - 1 = (mat x - 1) * (mat y - 1) + (mat x - 1) + (mat y - 1) := by
      rw [s_mat_mul]; noncomm_ring
    rw [e, Matrix.add_apply, Matrix.add_apply]
    refine localAlgebra_norm_add_le (localAlgebra_norm_add_le ?_ (hx.2 i j hij)) (hy.2 i j hij)
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (δm_pos m).le fun l _ => (norm_mul_le _ _).trans ?_
    by_cases h : Pat i l
    · exact (mul_le_mul (hx.2 i l h) (sub_one_int hy.1 l j) (norm_nonneg _) (δm_pos m).le).trans_eq (mul_one _)
    · exact (mul_le_mul (sub_one_int hx.1 i l) (hy.2 l j (isOutsideUpperRightBlock_of_not i l j hij h)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  inv_mem' := fun {x} hx => by
    refine ⟨inv_mem hx.1, fun i j hij => ?_⟩
    rw [Matrix.sub_apply, s_mat_inv_apply, one_swap, ← star_sub, norm_star]
    exact hx.2 _ _ (isOutsideUpperRightBlock_swap i j hij)
theorem JB_le_KH (m : ℕ) : UnipotentCongruenceSubgroup n v m ≤ EvenUnitaryIntegralPoints n v := fun _ h => h.1
theorem isOpen_JB (m : ℕ) : IsOpen (UnipotentCongruenceSubgroup n v m : Set (LocalEvenUnitary n v)) := by
  have : (UnipotentCongruenceSubgroup n v m : Set (LocalEvenUnitary n v)) = (EvenUnitaryIntegralPoints n v : Set (LocalEvenUnitary n v)) ∩ ⋂ i, ⋂ j,
      {k : LocalEvenUnitary n v | Pat i j → ‖(mat k - (1 : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (SemilocalCompletion v))) i j‖ ≤ δm v m} := by
    ext k; simp [UnipotentCongruenceSubgroup]
  rw [this]
  refine isOpen_evenIntegralSubgroup.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases h : Pat i j
  · simp only [h, forall_const]
    exact (isOpen_semilocalCompletion_closedBall (δm_pos m)).preimage ((mat_entry_cont i j).sub continuous_const)
  · simp [h]
theorem nH_mem_JB (m : ℕ) {β : Skew n (SemilocalCompletion v)} (hβ : ∀ i j, ‖β.1 i j‖ ≤ 1) : nH β ∈ UnipotentCongruenceSubgroup n v m := by
  refine ⟨mem_evenUnitaryIntegralPoints_iff.2 fun i j => ?_, fun i j h => ?_⟩
  · rw [mat_siegelUnipotent_eq_fromBlocks]; rcases i with i | i <;> rcases j with j | j <;> simp [hβ, one_int]
  · rw [mat_siegelUnipotent_eq_fromBlocks]; rcases i with i | i <;> rcases j with j | j <;> simp_all [Pat, (δm_pos m).le, one_apply]

theorem placeComponent_sub_one_apply (w : Ov v) (c : LocalSiegelLevi n v) (i j) : ((gw w c).val - 1) i j = evO w ((c.val - 1) i j) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, placeComponent_val_apply, map_sub, one_apply, one_apply]; split_ifs <;> simp
theorem exists_m_nhds {V : Set (LocalSiegelLevi n v)} (hV : V ∈ 𝓝 1) : ∃ m, ∀ c : LocalSiegelLevi n v,
    (∀ i j, ‖(c.val - 1) i j‖ ≤ δm v m ∧ ‖((c⁻¹).val - 1) i j‖ ≤ δm v m) → c ∈ V := by
  have h1 : (glE (Fin n) v).symm ⁻¹' V ∈ 𝓝 (1 : ∀ w : Ov v, GL (Fin n) (Fv E w.1)) := by
    have := (glE (Fin n) v).symm.continuous.continuousAt (x := 1) |>.preimage_mem_nhds (by simpa using hV)
    exact this
  rw [nhds_pi, Filter.mem_pi] at h1
  obtain ⟨I, -, t, ht, hsub⟩ := h1
  choose m hm using fun w => exists_principalCongruenceSubgroupGL (ht w)
  refine ⟨Finset.univ.sup m, fun c hc => ?_⟩
  have : glE (Fin n) v c ∈ (glE (Fin n) v).symm ⁻¹' V := hsub fun w _ => hm w _ (by
    rw [mem_principalCongruenceSubgroupGL]
    have hle : δm v (Finset.univ.sup m) ≤ (qv w.1)⁻¹ ^ m w := by
      rw [δm, qv_placeOver_eq_qE]
      exact pow_le_pow_of_le_one (inv_nonneg.2 (residueCardAbove_pos₂ v).le) (inv_le_one_of_one_le₀ (one_lt_placeResidueCard v).le)
        (Finset.le_sup (Finset.mem_univ w))
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [semilocalGLEquivPi_apply, placeComponent_sub_one_apply]; exact (norm_semilocalEval_le _ _).trans ((hc i j).1.trans hle)
    · rw [semilocalGLEquivPi_apply, ← map_inv, placeComponent_sub_one_apply]; exact (norm_semilocalEval_le _ _).trans ((hc i j).2.trans hle))
  simpa using this
theorem J_conj_apply {A : Type} [CommRing A] (X : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    ((Jn n A).val * X * (Jn n A).val) i j = X i.rev j.rev := by
  simp only [Matrix.mul_apply, Jn_val, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j.rev (fun b _ hb => if_neg fun h => hb (by rw [h, Fin.rev_rev])) (by simp)]
  simp

theorem one_rev {A : Type} [CommRing A] (i k : Fin n) : (1 : Matrix (Fin n) (Fin n) A) i.rev k.rev = (1 : Matrix (Fin n) (Fin n) A) i k := by
  simp [one_apply, Fin.rev_inj]
theorem mat_w0_conj (c : LocalSiegelLevi n v) (d : Skew n (SemilocalCompletion v)) : mat (w0 n (SemilocalCompletion v) * (mH c * nH d) * w0 n (SemilocalCompletion v)) =
    fromBlocks ((Jn n _).val * (c⁻¹).valᴴ * (Jn n _).val) 0 ((Jn n _).val * (c.val * d.1) * (Jn n _).val)
      ((Jn n _).val * c.val * (Jn n _).val) := by
  rw [s_mat_mul, s_mat_mul, s_mat_mul, mat_w0, mat_siegelLevi_eq_fromBlocks, mat_siegelUnipotent_eq_fromBlocks]
  simp [fromBlocks_multiply, Matrix.mul_assoc]
theorem stab_w0 {m : ℕ} {c : LocalSiegelLevi n v} {d} {j : LocalEvenUnitary n v} (hj : j ∈ UnipotentCongruenceSubgroup n v m)
    (e : mH c * nH d * w0 n (SemilocalCompletion v) = w0 n (SemilocalCompletion v) * j) (i k : Fin n) :
    ‖(c.val - 1) i k‖ ≤ δm v m ∧ ‖((c⁻¹).val - 1) i k‖ ≤ δm v m := by
  have ej : j = w0 n (SemilocalCompletion v) * (mH c * nH d) * w0 n (SemilocalCompletion v) := by
    rw [mul_assoc, e, ← mul_assoc, w0_sq, one_mul]
  have E := mat_w0_conj c d
  rw [← ej] at E
  have h22 := hj.2 (.inr i.rev) (.inr k.rev) trivial
  have h11 := hj.2 (.inl k.rev) (.inl i.rev) trivial
  rw [← fromBlocks_one, E, Matrix.sub_apply, fromBlocks_apply₂₂, fromBlocks_apply₂₂, J_conj_apply, one_rev,
    Fin.rev_rev, Fin.rev_rev] at h22
  rw [← fromBlocks_one, E, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₁, J_conj_apply, one_rev,
    Fin.rev_rev, Fin.rev_rev, conjTranspose_apply] at h11
  refine ⟨by rwa [Matrix.sub_apply], ?_⟩
  rw [Matrix.sub_apply]
  have : (1 : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) k i = star ((1 : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) i k) := by
    simp [one_apply, eq_comm]; split_ifs <;> simp
  rw [this, ← star_sub, norm_star] at h11
  exact h11

theorem ent_map (w : Ov v) (A : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) (i j) :
    (A.map (evO w) - 1) i j = evO w ((A - 1) i j) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, map_sub, one_apply, one_apply]; split_ifs <;> simp
theorem cong_unit {m : ℕ} (hm : 0 < m) {A : Matrix (Fin n) (Fin n) (SemilocalCompletion v)} (h : ∀ i j, ‖(A - 1) i j‖ ≤ δm v m) :
    ∃ a : LocalSiegelLevi n v, a.val = A ∧ ∀ i j, ‖(a⁻¹).val i j‖ ≤ 1 := by
  have hc : ∀ w : Ov v, ∃ k ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) m, k.val = A.map (evO w) := fun w =>
    Cong.exists_gl hm fun i j => by
      rw [ent_map]; exact (norm_semilocalEval_le _ _).trans ((h i j).trans_eq (by rw [δm, qv_placeOver_eq_qE]))
  choose k hk hkv using hc
  refine ⟨semilocalGLOfComponents k, ?_, fun i j => semilocalCompletion_norm_le_iff.2 fun w => ?_⟩
  · ext i j; exact localAlgebra_ext fun w => by
      have := congrArg (fun M => M i j) (congrArg Units.val (placeComponent_mkGL k w))
      simp only [placeComponent_val_apply] at this; rw [this, hkv]; rfl
  · rw [← placeComponent_val_apply, map_inv, placeComponent_mkGL]
    exact (mem_integralGLSubgroup.1 (principalCongruenceSubgroupGL_le₄ m (hk w))).2 i j
theorem mat_bigCell_toBlocks (a : LocalSiegelLevi n v) (b β : Skew n (SemilocalCompletion v)) : (mat (mH a * nH b * wH n (SemilocalCompletion v) * nH β)).toBlocks₂₁ = (a⁻¹).valᴴ ∧
    (mat (mH a * nH b * wH n (SemilocalCompletion v) * nH β)).toBlocks₂₂ = (a⁻¹).valᴴ * β.1 := by
  rw [mul_assoc, s_mat_mul, mat_blockSwap_mul_siegelUnipotent, s_mat_mul, mat_siegelLevi_eq_fromBlocks, mat_siegelUnipotent_eq_fromBlocks]
  simp [fromBlocks_multiply]
theorem bigCell_unipotent_unique {a a' : LocalSiegelLevi n v} {b b' β β' : Skew n (SemilocalCompletion v)}
    (e : mH a * nH b * wH n (SemilocalCompletion v) * nH β = mH a' * nH b' * wH n (SemilocalCompletion v) * nH β') : β = β' := by
  have h1 := mat_bigCell_toBlocks a b β; have h2 := mat_bigCell_toBlocks a' b' β'
  rw [e] at h1
  have x1 : (a⁻¹).valᴴ = (a'⁻¹).valᴴ := h1.1.symm.trans h2.1
  have x2 : (a⁻¹).valᴴ * β.1 = (a⁻¹).valᴴ * β'.1 := by rw [← h1.2, h2.2, x1]
  have inv : a.valᴴ * (a⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul]; simp
  apply Subtype.ext
  calc β.1 = a.valᴴ * ((a⁻¹).valᴴ * β.1) := by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]
    _ = a.valᴴ * ((a⁻¹).valᴴ * β'.1) := by rw [x2]
    _ = β'.1 := by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]
theorem exists_bigCell_decomposition_of_mem_JB {m : ℕ} (hm : 0 < m) {j : LocalEvenUnitary n v} (hj : j ∈ UnipotentCongruenceSubgroup n v m) :
    ∃ a b β, (∀ i k, ‖β.1 i k‖ ≤ 1) ∧ w0 n (SemilocalCompletion v) * j = mH a * nH b * wH n (SemilocalCompletion v) * nH β := by
  obtain ⟨A, hA, hAi⟩ := cong_unit hm (A := (mat j).toBlocks₁₁) fun i k => by
    have := hj.2 (.inl i) (.inl k) trivial
    simpa [Matrix.sub_apply, Matrix.toBlocks₁₁, one_apply] using this
  have E : (mat (w0 n (SemilocalCompletion v) * j)).toBlocks₂₁ = (Jn n (SemilocalCompletion v)).val * (mat j).toBlocks₁₁ ∧
      (mat (w0 n (SemilocalCompletion v) * j)).toBlocks₂₂ = (Jn n (SemilocalCompletion v)).val * (mat j).toBlocks₁₂ := by
    have h := fromBlocks_toBlocks (mat j)
    rw [s_mat_mul, mat_w0, ← h]; simp [fromBlocks_multiply]
  have hu : IsUnit (mat (w0 n (SemilocalCompletion v) * j)).toBlocks₂₁ := by
    rw [E.1, ← hA]; exact (Jn n (SemilocalCompletion v)).isUnit.mul A.isUnit
  obtain ⟨a, b, β, hβ, hg⟩ := exists_bigcell hu
  refine ⟨a, b, β, fun i k => ?_, hg⟩
  have hJ : (Jn n (SemilocalCompletion v)).val⁻¹ * (Jn n (SemilocalCompletion v)).val = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (Jn n (SemilocalCompletion v)).isUnit)
  rw [hβ, E.1, E.2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Jn n (SemilocalCompletion v)).val, hJ,
    Matrix.one_mul, ← hA, ← Matrix.coe_units_inv]
  exact (norm_semilocal_matrix_mul_apply_le zero_le_one zero_le_one hAi (fun i k => mem_evenUnitaryIntegralPoints_iff.1 hj.1 (.inl i) (.inr k)) i k).trans_eq (one_mul _)
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
variable {ψ : Psi v} {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool}
theorem longWeyl_mem_evenUnitaryIntegralPoints : w0 n (SemilocalCompletion v) ∈ EvenUnitaryIntegralPoints n v := mem_evenUnitaryIntegralPoints_iff.2 fun i j => by
  rw [mat_w0]; rcases i with i | i <;> rcases j with j | j <;> simp [Jn_val] <;> split_ifs <;> simp
theorem w0_alt : w0 n (SemilocalCompletion v) = mH (Jn n (SemilocalCompletion v)) * wH n (SemilocalCompletion v) := by rw [w0_eq, wH_mul_evenLevi, invConjTranspose_antidiag]
theorem exists_section_supported_openCell (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (Fm : ZZ 𝔉 → FnL n v) (hFm : Fm ∈ flatWhittakerFamilies 𝔉 Λ du) :
    ∃ f, FlatSec 𝔉 Λ du f ∧
      (∀ z (b : Skew n (SemilocalCompletion v)), f z ((w0 n _)⁻¹ * nH b) =
        open Classical in if ∀ i j, ‖b.1 i j‖ ≤ 1 then Fm z else 0) ∧
      ∀ z x, f z x ≠ 0 → ∃ a b β, (∀ i j, ‖β.1 i j‖ ≤ 1) ∧ x = mH a * nH b * wH n _ * nH β := by
  have hV : {c : LocalSiegelLevi n v | ∀ z, rt c (Fm z) = Fm z} ∈ 𝓝 1 := (hF.lev Fm hFm).mem_nhds (fun z => rightTranslate_one₃ _)
  obtain ⟨m0, hm0⟩ := exists_m_nhds hV
  have hδ : δm v (m0 + 1) ≤ δm v m0 := pow_le_pow_of_le_one (inv_nonneg.2 (residueCardAbove_pos₂ v).le)
    (inv_le_one_of_one_le₀ (one_lt_placeResidueCard v).le) (Nat.le_succ m0)
  have hs : ∀ z, IsStabilizerInvariant (w0 n (SemilocalCompletion v)) (UnipotentCongruenceSubgroup n v (m0 + 1)) (Fm z) := fun z => sInv_of_stab_invariant fun c hc => by
    have hle : Stab (w0 n (SemilocalCompletion v)) (UnipotentCongruenceSubgroup n v (m0 + 1)) ≤ stab (fun a z => Fm z a) :=
      (Subgroup.closure_le _).2 fun c ⟨d, j, hj, e⟩ => by
        have hc := hm0 c fun i k => ⟨((stab_w0 hj e i k).1).trans hδ, ((stab_w0 hj e i k).2).trans hδ⟩
        have e2 := setOf_rightTranslate_fixed_eq_stab Fm
        rw [SetLike.mem_coe, ← SetLike.mem_coe, ← e2]; exact hc
    have := mem_stab.1 (hle hc); funext a; exact congrFun (congrFun this a) z
  refine ⟨fun z => fcl (w0 n (SemilocalCompletion v)) (UnipotentCongruenceSubgroup n v (m0 + 1)) 0 (Fm z),
    flatSec_fcl ψ 𝔉 Λ hI hF longWeyl_mem_evenUnitaryIntegralPoints (JB_le_KH _) (isOpen_JB _) hFm hs, fun z b => ?_, fun z x hx => ?_⟩
  · rw [w0_inv]
    split_ifs with hb
    · have := fcl_apply_mH_nH_mul_mem (s := 0) hI longWeyl_mem_evenUnitaryIntegralPoints (JB_le_KH _) (hs z) 1 0 (nH_mem_JB (m0 + 1) hb)
      rw [map_one, siegelUnipotent_zero, one_mul, one_mul] at this
      show fcl _ _ 0 (Fm z) _ = _
      rw [this]; simp
    · show fcl _ _ 0 (Fm z) _ = _
      refine fcl_eq_zero_of_notMem_PC fun ⟨a, d, j, hj, e⟩ => hb ?_
      obtain ⟨a', b', β, hβ, hg⟩ := exists_bigCell_decomposition_of_mem_JB (Nat.succ_pos m0) hj
      have e2 : mH (Jn n (SemilocalCompletion v)) * nH 0 * wH n (SemilocalCompletion v) * nH b =
          mH (a * a') * nH (sk a' d + b') * wH n (SemilocalCompletion v) * nH β := by
        rw [siegelUnipotent_zero, mul_one, ← w0_alt, e, mul_assoc (mH a * nH d), hg, ← s_P_mul]; simp only [mul_assoc]
      rw [bigCell_unipotent_unique e2]; exact hβ
  · by_cases hx' : x ∈ SiegelDoubleCoset (w0 n (SemilocalCompletion v)) (UnipotentCongruenceSubgroup n v (m0 + 1))
    · obtain ⟨a, d, j, hj, rfl⟩ := hx'
      obtain ⟨a', b', β, hβ, hg⟩ := exists_bigCell_decomposition_of_mem_JB (Nat.succ_pos m0) hj
      exact ⟨a * a', sk a' d + b', β, hβ, by rw [mul_assoc (mH a * nH d), hg, ← s_P_mul]; simp only [mul_assoc]⟩
    · exact absurd (fcl_eq_zero_of_notMem_PC hx') hx
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
theorem tSec (hI : IwasawaPropertiesAll) : SectionPropertiesAll := by
  intro E _ _ _ n v ψ hn hok 𝔉 𝒲 Λ hFl du
  have hIw : IwasawaProperties n v := hI E n v ψ hn hok
  exact { ext := fun z₀ G hG => Sec.f_ext hIw (hFl du) z₀ G hG
          mem := fun f hf z => Sec.f_mem hIw (hFl du) hf z
          line := fun f hf z s => Sec.f_line hIw (hFl du) hf z s
          lau := fun f hf x a => Sec.laurent_flatSec_apply hIw (hFl du) hf x a
          tr := fun f hf x => Sec.f_tr hIw (hFl du) hf x
          adm := fun J hJ => Sec.f_adm hIw (hFl du) J hJ
          opn := fun F hF => Sec.exists_section_supported_openCell hIw (hFl du) F hF
          sph := fun W hW => Sec.f_sph hIw W hW }
end UnitaryLift
end
end
