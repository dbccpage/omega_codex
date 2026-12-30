import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.OddMatrixIdentities
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section gen
variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] {n : ℕ}
theorem emb_cont : Continuous (emb : EvenUnitaryGroup n A → GG n A) :=
  continuous_unitaryGroupOfForm_of_matrix oddFormMatrix_mul_self (mat_cont.matrix_fromBlocks continuous_const continuous_const continuous_const)
theorem continuous_siegelLevi₄ : Continuous (mH : GL (Fin n) A → EvenUnitaryGroup n A) :=
  continuous_unitaryGroupOfForm_of_matrix evenFormMatrix_mul_self (Units.continuous_val.matrix_fromBlocks continuous_const continuous_const
    Units.continuous_coe_inv.matrix_conjTranspose)
theorem continuous_oddLevi : Continuous (mG : GL (Fin n) A → GG n A) := emb_cont.comp continuous_siegelLevi₄
theorem continuous_siegelUnipotent₃ : Continuous (nH : Skew n A → EvenUnitaryGroup n A) :=
  continuous_unitaryGroupOfForm_of_matrix evenFormMatrix_mul_self (continuous_const.matrix_fromBlocks continuous_subtype_val continuous_const continuous_const)
theorem continuous_anisotropicUnitary : Continuous (anisotropicDiagonalElement : unitary A → GG n A) :=
  continuous_unitaryGroupOfForm_of_matrix oddFormMatrix_mul_self (continuous_const.matrix_fromBlocks continuous_const continuous_const
    (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_subtype_val)))
theorem continuous_oddUnipotent {X : Type*} [TopologicalSpace X] {x : X → Fin n → A} {b : X → Matrix (Fin n) (Fin n) A}
    (h : ∀ t, b t + (b t)ᴴ = -vecMulVec (star (x t)) (x t))
    (hx : Continuous x) (hb : Continuous b) : Continuous fun t => uG (x t) (b t) (h t) :=
  continuous_unitaryGroupOfForm_of_matrix oddFormMatrix_mul_self (continuous_matrix fun i j => by
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp only [mat_oddUnipotent, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl, fromRows_apply_inr,
      fromCols_apply_inl, fromCols_apply_inr, replicateCol_apply, replicateRow_apply, Pi.neg_apply, Pi.star_apply] <;>
      fun_prop)
theorem continuous_radicalSection [Invertible (2 : A)] : Continuous (uX : (Fin n → A) → GG n A) :=
  continuous_oddUnipotent _ continuous_id (continuous_matrix fun i j => by
    simp only [Matrix.neg_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]; fun_prop)
theorem continuous_outerInvolution : Continuous (stU : GL (Fin n) A → _) := (glMap_cont continuous_star).comp starGL_cont
theorem continuous_invConjTranspose : Continuous (invConjTranspose : GL (Fin n) A → _) := Units.continuous_iff.2
  ⟨Units.continuous_coe_inv.matrix_conjTranspose, Units.continuous_val.matrix_conjTranspose⟩
theorem continuous_skewCongruence (a : Matrix (Fin n) (Fin n) A) : Continuous (skC a) :=
  ((continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const).subtype_mk _
theorem continuous_whittakerArg₂ : Continuous (whittakerArgument : GG n A → A) :=
  (continuous_superdiagonalSum.comp (continuous_matrix fun i j => mat_entry_cont _ _)).add
    (continuous_finsetSum _ fun i _ => continuous_const.mul (mat_entry_cont _ _))
theorem emb_emb : IsEmbedding (emb : EvenUnitaryGroup n A → GG n A) := by
  have h : ∀ t : TopologicalSpace (EvenUnitaryGroup n A), Continuous[t, _] (emb : EvenUnitaryGroup n A → GG n A) →
      Continuous[t, instTopologicalSpaceSubtype] (id : EvenUnitaryGroup n A → EvenUnitaryGroup n A) :=
    fun t ht => continuous_unitaryGroupOfForm_of_matrix evenFormMatrix_mul_self (continuous_matrix fun i j => by
      have := (mat_entry_cont (S := OddFormMatrix n A) (.inl i) (.inl j)).comp ht
      exact this)
  exact ⟨⟨le_antisymm (continuous_iff_le_induced.1 emb_cont) (continuous_id_iff_le.1 (h _ continuous_induced_dom))⟩,
    emb_injective⟩
theorem emb_closedEmb [T2Space A] : IsClosedEmbedding (emb : EvenUnitaryGroup n A → GG n A) := ⟨emb_emb, by
  have : Set.range (emb : EvenUnitaryGroup n A → GG n A) = ⋂ c, {g | mat g (.inr ()) c = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (.inr ()) c} := by
    ext g; simp only [Set.mem_iInter]; exact mem_range_emb
  rw [this]
  exact isClosed_iInter fun c => isClosed_eq (mat_entry_cont _ _) continuous_const⟩
theorem FSmooth.dualU {W : GL (Fin n) A → ℂ} (h : FSmooth W) : FSmooth (dualWhittakerFunction₂ W) := by
  obtain ⟨J, ho, hJ⟩ := smooth_iff_exists_open_subgroup.1 h
  exact smooth_iff_exists_open_subgroup.2 ⟨J.comap starInverseHom, ho.preimage continuous_outerInvolution, fun j hj => by rw [rightTranslate_dualU, hJ (stU j) hj]⟩
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem emb_mem_oddUnitaryIntegralPoints_iff {x : LocalEvenUnitary n v} : emb x ∈ OddUnitaryIntegralPoints n v ↔ x ∈ EvenUnitaryIntegralPoints n v := by
  rw [mem_oddUnitaryIntegralPoints_iff, mem_evenUnitaryIntegralPoints_iff]
  exact ⟨fun h i j => h (.inl i) (.inl j), fun h => by rintro (i | i) (j | j) <;> simp [mat_emb, h]⟩
theorem evenLevi_mem_evenIntegralSubgroup_iff {a : LocalSiegelLevi n v} : mH a ∈ EvenUnitaryIntegralPoints n v ↔ a ∈ SemilocalIntegralGL (Fin n) v := by
  rw [mem_evenUnitaryIntegralPoints_iff, mem_KA']
  refine ⟨fun h => ⟨fun i j => h (.inl i) (.inl j), fun i j => (norm_star _).symm.trans_le (h (.inr j) (.inr i))⟩,
    fun h => ?_⟩
  rintro (i | i) (j | j)
  exacts [h.1 i j, by simp [mat_siegelLevi₂], by simp [mat_siegelLevi₂], (norm_star _).trans_le (h.2 j i)]
theorem oddLevi_mem_oddIntegralSubgroup_iff {a : LocalSiegelLevi n v} : mG a ∈ OddUnitaryIntegralPoints n v ↔ a ∈ SemilocalIntegralGL (Fin n) v := emb_mem_oddUnitaryIntegralPoints_iff.trans evenLevi_mem_evenIntegralSubgroup_iff
theorem evenUnipotent_mem_evenIntegralSubgroup_iff {b : Skew n (SemilocalCompletion v)} : nH b ∈ EvenUnitaryIntegralPoints n v ↔ ∀ i j, ‖b.1 i j‖ ≤ 1 := by
  rw [mem_evenUnitaryIntegralPoints_iff]
  exact ⟨fun h i j => h (.inl i) (.inr j), fun h => by rintro (i | i) (j | j) <;> simp [mat_siegelUnipotent₃, h, one_int]⟩
theorem evenLevi_mul_evenUnipotent_mem_integral_iff {a : LocalSiegelLevi n v} {b : Skew n (SemilocalCompletion v)} :
    mH a * nH b ∈ EvenUnitaryIntegralPoints n v ↔ a ∈ SemilocalIntegralGL (Fin n) v ∧ ∀ i j, ‖b.1 i j‖ ≤ 1 := by
  refine ⟨fun h => ?_, fun h => mul_mem (evenLevi_mem_evenIntegralSubgroup_iff.2 h.1) (evenUnipotent_mem_evenIntegralSubgroup_iff.2 h.2)⟩
  have h' := mem_evenUnitaryIntegralPoints_iff.1 h
  rw [mat_siegelLevi_mul_siegelUnipotent] at h'
  have ha : a ∈ SemilocalIntegralGL (Fin n) v := mem_KA'.2
    ⟨fun i j => h' (.inl i) (.inl j), fun i j => (norm_star _).symm.trans_le (h' (.inr j) (.inr i))⟩
  exact ⟨ha, evenUnipotent_mem_evenIntegralSubgroup_iff.1 ((mul_mem_cancel_left (evenLevi_mem_evenIntegralSubgroup_iff.2 ha)).1 h)⟩
theorem wH_mem_evenIntegralSubgroup : wH n (SemilocalCompletion v) ∈ EvenUnitaryIntegralPoints n v := mem_evenUnitaryIntegralPoints_iff.2 norm_evenHermitianMatrix_apply_le_one
theorem Jn_mem_integralGL₂ : Jn n (SemilocalCompletion v) ∈ SemilocalIntegralGL (Fin n) v := mem_semilocalIntegralGL_iff.2 fun w => by
  rw [gw, map_antidiagonalMatrix]; exact Jn_mem_integralGL
theorem antidiagWeyl_mem_evenUnitaryIntegralPoints : w0 n (SemilocalCompletion v) ∈ EvenUnitaryIntegralPoints n v := mul_mem (evenLevi_mem_evenIntegralSubgroup_iff.2 Jn_mem_integralGL₂) wH_mem_evenIntegralSubgroup
theorem signDiagonal_mem_integralGL : dSign n (SemilocalCompletion v) ∈ SemilocalIntegralGL (Fin n) v := mem_semilocalIntegralGL_iff.2 fun w => by
  rw [gw, map_dSign]; exact dSign_mem_integralGLSubgroup
theorem outerInvolution_mem_integralGL_iff {a : LocalSiegelLevi n v} : stU a ∈ SemilocalIntegralGL (Fin n) v ↔ a ∈ SemilocalIntegralGL (Fin n) v := by
  rw [← evenLevi_mem_evenIntegralSubgroup_iff, ← w0_conj, mul_mem_cancel_right antidiagWeyl_mem_evenUnitaryIntegralPoints, mul_mem_cancel_left (inv_mem antidiagWeyl_mem_evenUnitaryIntegralPoints), evenLevi_mem_evenIntegralSubgroup_iff]
theorem invConjTranspose_mem_integralGL_iff {a : LocalSiegelLevi n v} : invConjTranspose a ∈ SemilocalIntegralGL (Fin n) v ↔ a ∈ SemilocalIntegralGL (Fin n) v := by
  rw [← outerInvolution_mem_integralGL_iff (a := a), outerInvolution_eq_antidiag_conj, mul_mem_cancel_right Jn_mem_integralGL₂, mul_mem_cancel_left Jn_mem_integralGL₂]
theorem centralSign_mem_integralGL : sgU n (SemilocalCompletion v) ∈ SemilocalIntegralGL (Fin n) v := by
  rw [← signDiagonal_mul_outerInvolution]; exact mul_mem signDiagonal_mem_integralGL (outerInvolution_mem_integralGL_iff.2 signDiagonal_mem_integralGL)
theorem diagonal_mem_integralGL_iff₂ {t : Fin n → (SemilocalCompletion v)ˣ} : dg t ∈ SemilocalIntegralGL (Fin n) v ↔ ∀ i w, ‖evO w (t i).val‖ = 1 := by
  simp only [mem_semilocalIntegralGL_iff, gw, map_diagonalGL₂, diagonal_mem_integralGL_iff]
  exact ⟨fun h i w => h w i, fun h w i => h i w⟩
theorem zG_mem_oddIntegralSubgroup {ε : unitary (SemilocalCompletion v)} : anisotropicDiagonalElement (n := n) ε ∈ OddUnitaryIntegralPoints n v ↔ ‖ε.1‖ ≤ 1 := by
  rw [mem_oddUnitaryIntegralPoints_iff]
  exact ⟨fun h => by simpa [mat_anisotropicUnitary] using h (.inr ()) (.inr ()),
    fun h => by rintro (i | i) (j | j) <;> simp [mat_anisotropicUnitary, h, one_int]⟩
theorem oddUnipotent_mem_oddIntegralSubgroup_iff {x : Fin n → SemilocalCompletion v} {b h} : uG x b h ∈ OddUnitaryIntegralPoints n v ↔ ‖x‖ ≤ 1 ∧ ∀ i j, ‖b i j‖ ≤ 1 := by
  rw [mem_oddUnitaryIntegralPoints_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun h => ⟨fun j => h (.inr ()) (.inl (.inr j)), fun i j => h (.inl (.inl i)) (.inl (.inr j))⟩,
    fun h => by rintro ((i | i) | i) ((j | j) | j) <;> simp [mat_oddUnipotent, h.1, h.2, one_int]⟩
theorem norm_half {ψ : Psi v} (h : Odd ψ) : ‖(⅟2 : SemilocalCompletion v)‖ ≤ 1 := semilocalCompletion_norm_le_iff.2 fun w => by
  have := congrArg (fun x => ‖evO w x‖) (invOf_mul_self (2 : SemilocalCompletion v))
  simp only [map_mul, norm_mul, map_ofNat, (h w).1, map_one, norm_one, mul_one] at this
  exact this.le
theorem vectorUnipotent_mem_oddIntegralSubgroup_iff {ψ : Psi v} (h : Odd ψ) {x : Fin n → SemilocalCompletion v} : uX x ∈ OddUnitaryIntegralPoints n v ↔ ‖x‖ ≤ 1 := by
  refine oddUnipotent_mem_oddIntegralSubgroup_iff.trans ⟨And.left, fun hx => ⟨hx, fun i j => ?_⟩⟩
  have hx' := (pi_norm_le_iff_of_nonneg zero_le_one).1 hx
  rw [Matrix.neg_apply, norm_neg]
  exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_half h) (norm_nonneg _) ((norm_mul_le _ _).trans
    (mul_le_one₀ ((norm_star _).trans_le (hx' i)) (norm_nonneg _) (hx' j))))
theorem absDet_outerInvolution (a : LocalSiegelLevi n v) : abA (stU a) = (abA a)⁻¹ := by
  rw [← absDet_inv₂, abA, abA, ← prod_comp_conjPlaceOver₂ fun w => ‖evO w (a⁻¹).val.det‖]
  simp only [det_outerInvolution, norm_semilocalEval_star]
theorem absDet_invConjTranspose (a : LocalSiegelLevi n v) : abA (invConjTranspose a) = (abA a)⁻¹ := by
  rw [← absDet_outerInvolution, outerInvolution_eq_antidiag_conj, absDet_mul₂, absDet_mul₂, absDet_eq_one_of_mem_integralGL Jn_mem_integralGL₂, one_mul, mul_one]
theorem absDet_signDiagonal_mul_outerInvolution (a : LocalSiegelLevi n v) : abA (dSign n _ * stU a) = (abA a)⁻¹ := by
  rw [absDet_mul₂, absDet_eq_one_of_mem_integralGL signDiagonal_mem_integralGL, one_mul, absDet_outerInvolution]
theorem norm_evalAt_uniformiserPower (μ : LocalCocharacter n v) (i w) : ‖evO w (tU μ i).val‖ = residueCardAbove v ^ (-μ w i) := by
  rw [semilocalEval_cocharacterUnit, norm_unif_zpow, qv_placeOver_eq_qE]
theorem exists_diagonal_eq_tA_mul_integral_diagonal {t : Fin n → (SemilocalCompletion v)ˣ} {μ : LocalCocharacter n v} (h : ∀ i w, ‖evO w (t i).val‖ = residueCardAbove v ^ (-μ w i)) :
    ∃ k, dg k ∈ SemilocalIntegralGL (Fin n) v ∧ dg t = tA μ * dg k :=
  ⟨(tU μ)⁻¹ * t, diagonal_mem_integralGL_iff₂.2 fun i w => by
    have := congrArg (fun x => ‖evO w x‖) (tU μ i).inv_mul
    simp only [map_mul, norm_mul, map_one, norm_one, norm_evalAt_uniformiserPower] at this
    simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, map_mul, norm_mul, h, this],
  by rw [cocharacterTorusElement_eq_diagonal, ← diagonalGL_mul₂, mul_inv_cancel_left]⟩
theorem exists_diagonal_eq_torusElement_mul (t : Fin n → (SemilocalCompletion v)ˣ) : ∃ μ k, dg k ∈ SemilocalIntegralGL (Fin n) v ∧ dg t = tA μ * dg k := by
  choose m hm using fun (w : Ov v) i => exists_norm_zpow (semilocalCompletion_isUnit_iff.1 (t i).isUnit w)
  exact ⟨-m, exists_diagonal_eq_tA_mul_integral_diagonal fun i w => by rw [hm, qv_placeOver_eq_qE]; simp⟩
theorem norm_star_inv (t : (SemilocalCompletion v)ˣ) (w) : ‖evO w ((star t)⁻¹).val‖ = ‖evO (cO w) t.val‖⁻¹ := by
  have := congrArg (fun x => ‖evO w x‖) (star t).inv_mul
  simp only [map_mul, norm_mul, map_one, norm_one, Units.coe_star, norm_semilocalEval_star] at this
  exact eq_inv_of_mul_eq_one_left this
theorem invConjTranspose_torusElement (μ : LocalCocharacter n v) : ∃ k, dg k ∈ SemilocalIntegralGL (Fin n) v ∧ invConjTranspose (tA μ) = tA (fun w => -μ (cO w)) * dg k := by
  rw [cocharacterTorusElement_eq_diagonal, invConjTranspose_diagonal]; exact exists_diagonal_eq_tA_mul_integral_diagonal fun i w => by rw [norm_star_inv, norm_evalAt_uniformiserPower]; simp
theorem outerInvolution_torusElement (μ : LocalCocharacter n v) : ∃ k, dg k ∈ SemilocalIntegralGL (Fin n) v ∧ stU (tA μ) = tA (fun w i => -μ (cO w) i.rev) * dg k := by
  rw [cocharacterTorusElement_eq_diagonal, outerInvolution_diagonal]; exact exists_diagonal_eq_tA_mul_integral_diagonal fun i w => by rw [norm_star_inv, norm_evalAt_uniformiserPower]; simp
open Classical in
def conjugatePlacePair (w : Ov v) (x : Fv E w.1) (y : Fv E (cO w).1) : SemilocalCompletion v := mkA (Pi.single w x) + mkA (Pi.single (cO w) y)
theorem evalAt_conjugatePlacePair (h : Split v) (w : Ov v) (x y) : evO w (conjugatePlacePair w x y) = x := by
  classical
  rw [conjugatePlacePair, map_add, semilocalEval_mk, semilocalEval_mk, Pi.single_eq_same, Pi.single_eq_of_ne ((split_iff' w).1 h).symm, add_zero]
theorem evalAt_conjPlace_conjugatePlacePair (h : Split v) (w : Ov v) (x y) : evO (cO w) (conjugatePlacePair w x y) = y := by
  classical
  rw [conjugatePlacePair, map_add, semilocalEval_mk, semilocalEval_mk, Pi.single_eq_same, Pi.single_eq_of_ne ((split_iff' w).1 h), zero_add]
def cW (w : Ov v) : Fv E w.1 →+* Fv E (cO w).1 := cL rfl
def cW' (w : Ov v) : Fv E (cO w).1 →+* Fv E w.1 := cL (conjPlace_conjPlace₆ w.1)
theorem completionConj_leftInverse (w : Ov v) (x) : cW' w (cW w x) = x := cL_cL' _ _ _
theorem cW_rightInverse (w : Ov v) (x) : cW w (cW' w x) = x := cL_cL' _ _ _
theorem evalAt_star_eq_completionConjInv (w : Ov v) (x : SemilocalCompletion v) : evO w (star x) = cW' w (evO (cO w) x) := rfl
theorem evalAt_conjPlace_star_eq_completionConj (w : Ov v) (x : SemilocalCompletion v) : evO (cO w) (star x) = cW w (evO w x) := semilocalEval_conjPlaceOver_star w x
theorem norm_completionConj (w : Ov v) (x) : ‖cW w x‖ = ‖x‖ := norm_cL rfl x
theorem continuous_completionConj (w : Ov v) : Continuous (cW w) := cL_cont rfl
theorem IsUnramifiedAdditiveDatum.cW {ψ : Psi v} (h : IsUnramifiedAdditiveDatum ψ) (w : Ov v) (x) : ψ (cO w) (cW w x) = ψ w x := h.cj w x
theorem localAlgebra_ext_conj_place (w : Ov v) {x y : SemilocalCompletion v} (h : evO w x = evO w y) (h' : evO (cO w) x = evO (cO w) y) : x = y :=
  localAlgebra_ext fun u => by rcases placeOver_eq_or_eq_conj w u with rfl | rfl <;> assumption
theorem localAlgebra_ext_star (w : Ov v) {x y : SemilocalCompletion v} (h : evO w x = evO w y) (h' : evO w (star x) = evO w (star y)) : x = y :=
  localAlgebra_ext_conj_place w h ((cL (conjPlace_conjPlace₆ w.1)).injective h')
theorem continuous_conjugatePlacePair (h : Split v) (w : Ov v) {X : Type*} [TopologicalSpace X] {x : X → _} {y : X → _}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun t => conjugatePlacePair w (x t) (y t) := continuous_semilocalCompletion_of_eval fun u => by
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · simpa only [evalAt_conjugatePlacePair h] using hx
  · simpa only [evalAt_conjPlace_conjugatePlacePair h] using hy
def avE (h : ¬ Split v) (w : Ov v) : SemilocalCompletion v ≃+* Fv E w.1 := RingEquiv.ofBijective (evO w) ⟨semilocalEval_injective_of_not_split h w, semilocalEval_surjective w⟩
theorem nonsplitEquiv_apply (h : ¬ Split v) (w : Ov v) (x) : avE h w x = evO w x := rfl
theorem evalAt_nonsplitEquiv_symm (h : ¬ Split v) (w : Ov v) (x) : evO w ((avE h w).symm x) = x := (avE h w).apply_symm_apply x
theorem continuous_nonsplitEquiv_symm (h : ¬ Split v) (w : Ov v) : Continuous (avE h w).symm := continuous_semilocalCompletion_of_eval fun u => by
  obtain rfl := placeOver_eq_of_not_split h w u
  simpa only [evalAt_nonsplitEquiv_symm] using continuous_id'
theorem norm_mul_of_not_split (h : ¬ Split v) (x y : SemilocalCompletion v) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  simp only [semilocalCompletion_norm_eq_of_not_split h (chosenPlaceAbove₂ v), map_mul, norm_mul]
variable {ψ : Psi v}
theorem exists_theta (h : IsUnramifiedAdditiveDatum ψ) : ∃ θ : SemilocalCompletion v, ‖θ‖ ≤ 1 ∧ θ + star θ = 1 := by
  by_cases hs : Split v
  · refine ⟨conjugatePlacePair (chosenPlaceAbove₂ v) 1 0, by rw [semilocalCompletion_norm_eq_max (chosenPlaceAbove₂ v), evalAt_conjugatePlacePair hs, evalAt_conjPlace_conjugatePlacePair hs, norm_one, norm_zero]; simp, localAlgebra_ext_conj_place (chosenPlaceAbove₂ v) ?_ ?_⟩
    · rw [map_add, evalAt_star_eq_completionConjInv, evalAt_conjugatePlacePair hs, evalAt_conjPlace_conjugatePlacePair hs, map_zero, map_one, add_zero]
    · rw [map_add, evalAt_conjPlace_star_eq_completionConj, evalAt_conjugatePlacePair hs, evalAt_conjPlace_conjugatePlacePair hs, map_one, map_one, zero_add]
  · obtain ⟨x, hx, h1⟩ := h.unr
    replace h1 := fun w => h1 w ((not_split_iff w).1 hs)
    obtain ⟨δ, hδ⟩ := semilocalCompletion_isUnit_iff.2 fun w => norm_ne_zero_iff.1 ((h1 w).trans_ne one_ne_zero)
    have e : δ.val * (δ⁻¹).val = 1 := δ.mul_inv
    have n1 : ‖(δ⁻¹).val‖ = 1 := by
      have := norm_mul_of_not_split hs δ.val (δ⁻¹).val
      rwa [e, norm_one, semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v) δ.val, hδ, h1, one_mul, eq_comm] at this
    refine ⟨star x * (δ⁻¹).val, by rw [norm_mul_of_not_split hs, n1, norm_star, mul_one]; exact hx, ?_⟩
    have e' := congrArg star e
    rw [star_mul', hδ, star_sub, star_star, star_one] at e'
    rw [hδ] at e
    rw [star_mul', star_star]
    linear_combination (1 - x * star (δ⁻¹).val) * e - x * (δ⁻¹).val * e'
theorem exists_fixed_unif (h : IsUnramifiedAdditiveDatum ψ) : ∃ ϖ : (SemilocalCompletion v)ˣ, star ϖ.val = ϖ.val ∧ ∀ w, ‖evO w ϖ.val‖ = (residueCardAbove v)⁻¹ := by
  suffices ∃ x : SemilocalCompletion v, star x = x ∧ ‖evO (chosenPlaceAbove₂ v) x‖ = (residueCardAbove v)⁻¹ by
    obtain ⟨x, h1, h2⟩ := this
    have : ∀ w, ‖evO w x‖ = (residueCardAbove v)⁻¹ := fun w => by
      rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
      exacts [h2, by rw [← norm_semilocalEval_star, h1, h2]]
    obtain ⟨ϖ, rfl⟩ := semilocalCompletion_isUnit_iff.2 fun w => norm_ne_zero_iff.1 ((this w).trans_ne (inv_pos.2 (residueCardAbove_pos₂ v)).ne')
    exact ⟨ϖ, h1, this⟩
  by_cases hs : Split v
  · refine ⟨conjugatePlacePair (chosenPlaceAbove₂ v) (unif _).val (cW _ (unif _).val), localAlgebra_ext_conj_place (chosenPlaceAbove₂ v) ?_ ?_, ?_⟩
    · rw [evalAt_star_eq_completionConjInv, evalAt_conjugatePlacePair hs, evalAt_conjPlace_conjugatePlacePair hs, completionConj_leftInverse]
    · rw [evalAt_conjPlace_star_eq_completionConj, evalAt_conjugatePlacePair hs, evalAt_conjPlace_conjugatePlacePair hs]
    · rw [evalAt_conjugatePlacePair hs, norm_unif]; rfl
  · obtain ⟨x, hx, h1⟩ := h.unr
    replace h1 := h1 _ ((not_split_iff (chosenPlaceAbove₂ v)).1 hs)
    obtain ⟨π, hπ⟩ := semilocalEval_surjective (chosenPlaceAbove₂ v) (unif _).val
    have nπ : ‖π‖ = (residueCardAbove v)⁻¹ := by rw [semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v), hπ, norm_unif]; rfl
    simp only [← semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)] at h1 ⊢
    have hA : ‖π + star π‖ ≤ (residueCardAbove v)⁻¹ := localAlgebra_norm_add_le nπ.le ((norm_star _).trans_le nπ.le)
    have hx' : ‖x * π‖ ≤ (residueCardAbove v)⁻¹ := by
      rw [norm_mul_of_not_split hs, nπ]; exact mul_le_of_le_one_left (inv_pos.2 (residueCardAbove_pos₂ v)).le hx
    have hB : ‖x * π + star (x * π)‖ ≤ (residueCardAbove v)⁻¹ := localAlgebra_norm_add_le hx' ((norm_star _).trans_le hx')
    rcases hA.eq_or_lt with hA | hA
    · exact ⟨_, by rw [star_add, star_star, add_comm], hA⟩
    rcases hB.eq_or_lt with hB | hB
    · exact ⟨_, by rw [star_add, star_star, add_comm], hB⟩
    exfalso
    have e : (star x - x) * π = star x * (π + star π) + -(x * π + star (x * π)) := by rw [star_mul']; ring
    have := IsUltrametricDist.norm_add_le_max (star x * (π + star π)) (-(x * π + star (x * π)))
    rw [← e, norm_mul_of_not_split hs, h1, one_mul, nπ, norm_neg, norm_mul_of_not_split hs, norm_star] at this
    exact this.not_gt (max_lt ((mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hA) hB)
end UnitaryLift
