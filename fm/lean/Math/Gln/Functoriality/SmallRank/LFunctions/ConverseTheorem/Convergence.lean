import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.MinorBounds
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
section
open NumberField Matrix Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryConverseTheorem.Cp.C4
open AutomorphicRepresentationsGL hiding WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK eR eC eV jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff UG norm_entry_le_one_of_mem_UG)
open RankinSelbergTheory (χb)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
abbrev ArchimedeanPlaceSum (K : Type) [Field K] [NumberField K] := AutomorphicRepresentationsGL.RP K ⊕ AutomorphicRepresentationsGL.CP K
def eA : ArchimedeanPlaceSum K → AdeleRingProduct K →+* ℂ
  | .inl w => Complex.ofRealHom.comp (eR w)
  | .inr w => eC w
def dw : ArchimedeanPlaceSum K → ℕ
  | .inl _ => 1
  | .inr _ => 2
section tri
variable {A : Type} [CommRing A]
theorem tri_inv (b : GL (Fin m) A) (h : b.val.IsUpperTriangular) : (b⁻¹).val.IsUpperTriangular := by
  letI := Units.invertible b
  rw [Matrix.coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular h
theorem tri_mul {x y : Matrix (Fin m) (Fin m) A} (hx : x.IsUpperTriangular) (hy : y.IsUpperTriangular) (i) :
    (x * y) i i = x i i * y i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)
  rcases lt_or_gt_of_ne hl with h | h
  · rw [hx h, zero_mul]
  · rw [hy h, mul_zero]
def du (b : GL (Fin m) A) (h : b.val.IsUpperTriangular) (i : Fin m) : Aˣ :=
  ⟨b.val i i, (b⁻¹).val i i, by
    rw [← tri_mul h (tri_inv b h), Units.mul_inv, one_apply_eq], by
    rw [mul_comm, ← tri_mul h (tri_inv b h), Units.mul_inv, one_apply_eq]⟩
theorem uni_of (b : GL (Fin m) A) (h : b.val.IsUpperTriangular) : SymplecticTransfer.UniT (b * (SymplecticTransfer.dg (du b h))⁻¹) := by
  intro i j hj
  have e : ((b * (SymplecticTransfer.dg (du b h))⁻¹ : GL (Fin m) A)).val i j = b.val i j * ((du b h j)⁻¹).val := by
    show (b.val * diagonal fun i => ((du b h i)⁻¹).val) i j = _
    rw [mul_diagonal]
  rw [e]
  rcases hj.eq_or_lt with rfl | hj
  · rw [one_apply_eq]; exact (du b h j).mul_inv
  · rw [h hj, zero_mul, one_apply_ne hj.ne']
end tri
theorem adelicDiagonal_archimedean_isDiag (t : Fin m → (AdeleRingProduct K)ˣ) : TotallyRealFunctoriality.IsDiagonalAtInfinity (tG (SymplecticTransfer.dg t)).1 := by
  constructor <;> intro w
  · show (GeneralLinearGroup.map (eR w) (SymplecticTransfer.dg t)).val.IsDiag
    rw [SymplecticTransfer.map_diagonalGL₂, SymplecticTransfer.diagonalGL_val]; exact isDiag_diagonal _
  · show (GeneralLinearGroup.map (eC w) (SymplecticTransfer.dg t)).val.IsDiag
    rw [SymplecticTransfer.map_diagonalGL₂, SymplecticTransfer.diagonalGL_val]; exact isDiag_diagonal _
theorem adelicDiagonal_finite_isDiag (t : Fin m → (AdeleRingProduct K)ˣ) : (tG (SymplecticTransfer.dg t)).2.val.IsDiag := by
  show (GeneralLinearGroup.map (RingHom.snd _ _) (SymplecticTransfer.dg t)).val.IsDiag
  rw [SymplecticTransfer.map_diagonalGL₂, SymplecticTransfer.diagonalGL_val]; exact isDiag_diagonal _
def ar (b : GL (Fin (n + 1)) (AdeleRingProduct K)) (w : ArchimedeanPlaceSum K) (i : Fin n) : ℝ :=
  ‖eA w (b.val i.castSucc i.castSucc)‖ / ‖eA w (b.val i.succ i.succ)‖
theorem gauge_upperTriangular_eq_prod (b : GL (Fin (n + 1)) (AdeleRingProduct K)) (h : b.val.IsUpperTriangular) (A M : ℕ) :
    TotallyRealFunctoriality.gau A M (tG (SymplecticTransfer.dg (du b h))).1 = ∏ w : ArchimedeanPlaceSum K, ∏ i : Fin n, ar b w i ^ A * (1 + ar b w i) ^ M := by
  rw [Fintype.prod_sum_type, TotallyRealFunctoriality.gau]
  congr 1 <;> refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i _ => ?_
  · have e : ∀ j, ((tG (SymplecticTransfer.dg (du b h))).1.1 w).val j j = eR w (b.val j j) := fun j => by
      show (GeneralLinearGroup.map (eR w) (SymplecticTransfer.dg (du b h))).val j j = _
      rw [SymplecticTransfer.map_diagonalGL₂, SymplecticTransfer.diagonalGL_val, diagonal_apply_eq]; rfl
    have e2 : ‖((tG (SymplecticTransfer.dg (du b h))).1.1 w).val i.castSucc i.castSucc / ((tG (SymplecticTransfer.dg (du b h))).1.1 w).val i.succ i.succ‖ = ar b (.inl w) i := by
      rw [e, e, norm_div]
      simp only [ar, eA, RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real]
    rw [e2]
  · have e : ∀ j, ((tG (SymplecticTransfer.dg (du b h))).1.2 w).val j j = eC w (b.val j j) := fun j => by
      show (GeneralLinearGroup.map (eC w) (SymplecticTransfer.dg (du b h))).val j j = _
      rw [SymplecticTransfer.map_diagonalGL₂, SymplecticTransfer.diagonalGL_val, diagonal_apply_eq]; rfl
    have e2 : ‖((tG (SymplecticTransfer.dg (du b h))).1.2 w).val i.castSucc i.castSucc / ((tG (SymplecticTransfer.dg (du b h))).1.2 w).val i.succ i.succ‖ = ar b (.inr w) i := by
      rw [e, e, norm_div]; rfl
    rw [e2]
def fu (b : GL (Fin m) (AdeleRingProduct K)) (h : b.val.IsUpperTriangular) (i : Fin m) : (FiniteAdeles₄ K)ˣ :=
  Units.map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)).toMonoidHom (du b h i)
theorem finiteSimpleRoot_upperTriangular (b : GL (Fin (n + 1)) (AdeleRingProduct K)) (h : b.val.IsUpperTriangular) (i : Fin n) :
    rtF (tG (SymplecticTransfer.dg (du b h))).2 i = (fu b h i.castSucc * (fu b h i.succ)⁻¹ : (FiniteAdeles₄ K)ˣ).val := by
  have e : (tG (SymplecticTransfer.dg (du b h))).2 = SymplecticTransfer.dg (fu b h) := SymplecticTransfer.map_diagonalGL₂ _ _
  rw [rtF, e, ← SymplecticTransfer.diagonalGL_inv₃, SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val, diagonal_apply_eq, diagonal_apply_eq]
  rfl
theorem finiteAbs_mul_inv (x y : (FiniteAdeles₄ K)ˣ) : af (x * y⁻¹ : (FiniteAdeles₄ K)ˣ).val = abF x / abF y := by
  have : abF (x * y⁻¹) = af (x * y⁻¹ : (FiniteAdeles₄ K)ˣ).val := rfl
  have e : abF y⁻¹ = (abF y)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← finiteIdelicNorm_mul, inv_mul_cancel, finiteIdelicNorm_one])
  rw [← this, finiteIdelicNorm_mul, e, div_eq_mul_inv]
theorem chi_nrm (c : Bool) (x : AdeleRingProduct K) : ‖χb K c x‖ = 1 := by
  cases c
  · simp only [χb, Bool.false_eq_true, if_false, AddChar.inv_apply]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm _
  · simp only [χb, if_true]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm _
theorem archimedeanNorm_le_one_of_mem_maximalCompact {κ : GL (Fin m) (AdeleRingProduct K)} (h : κ ∈ AdelicMaximalCompact₂ K (Fin m)) : nI (tG κ : GLAdeles K m) ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_adelicMaximalCompact_iff.1 h
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  rw [jG_tG_eq_self]
  exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => norm_entry_le_one_of_mem_UG (h1 w) i j)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => norm_entry_le_one_of_mem_UG (h2 w) i j)
theorem hI_le {κ : GL (Fin m) (AdeleRingProduct K)} (h : κ ∈ AdelicMaximalCompact₂ K (Fin m)) : hI (tG κ : GLAdeles K m) ≤ 3 := by
  have e : (tG κ : GLAdeles K m)⁻¹ = tG κ⁻¹ := isClosedEmbedding_jG.injective (by rw [map_inv, jG_tG_eq_self, jG_tG_eq_self])
  have a := archimedeanNorm_le_one_of_mem_maximalCompact h
  have b := archimedeanNorm_le_one_of_mem_maximalCompact (inv_mem h)
  rw [hI, e]; linarith
def OmK (K : Type) [Field K] [NumberField K] (m : ℕ) : Set (GLFiniteAdeles K m) :=
  (fun g : GL (Fin m) (AdeleRingProduct K) => (tG g : GLAdeles K m).2) '' (AdelicMaximalCompact₂ K (Fin m) : Set _)
theorem isCompact_maximalCompact_image : IsCompact (OmK K m) := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin m)
  exact (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ).image (SymplecticTransfer.glMap_cont continuous_snd)
theorem gauge_iwasawa_bound {c : Bool} {W : G K (n + 1) → ℂ} (hW : IsGaugeBounded c W) : ∃ A L : ℕ, 0 < L ∧ ∀ M : ℕ, ∃ C : ℝ, ∀ x : G K (n + 1), W x ≠ 0 →
    ∃ (b : GL (Fin (n + 1)) (AdeleRingProduct K)) (h : b.val.IsUpperTriangular), ∃ κ ∈ AdelicMaximalCompact₂ K (Fin (n + 1)), jG x = b * κ ∧
      (∀ (i : Fin n) v, ‖ev v (L : FiniteAdeles₄ K)‖ * ‖ev v (fu b h i.castSucc).val‖ ≤ ‖ev v (fu b h i.succ).val‖) ∧
      ‖W x‖ * (∏ w : ArchimedeanPlaceSum K, ∏ i : Fin n, ar b w i ^ A * (1 + ar b w i) ^ M) *
        (∏ i : Fin n, abF (fu b h i.castSucc) / abF (fu b h i.succ)) ^ A ≤ C := by
  obtain ⟨A, hA⟩ := hW.bd
  obtain ⟨L, L0, hL⟩ := hA _ (isCompact_maximalCompact_image (K := K) (m := n + 1))
  refine ⟨A, L, L0, fun M => ?_⟩
  obtain ⟨C, B, hC⟩ := hL M
  refine ⟨|C| * 3 ^ B, fun x hx => ?_⟩
  obtain ⟨b, κ, hκ, hb, e⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL (jG x)
  set T : G K (n + 1) := tG (SymplecticTransfer.dg (du b hb)) with hT
  set U : G K (n + 1) := tG (b * (SymplecticTransfer.dg (du b hb))⁻¹) with hU
  have ex : x = U * (T * tG κ) := isClosedEmbedding_jG.injective (by
    rw [map_mul, map_mul, hU, hT, jG_tG_eq_self, jG_tG_eq_self, jG_tG_eq_self, e]; group)
  have hUn : SymplecticTransfer.UniT (jG U) := by rw [hU, jG_tG_eq_self]; exact uni_of b hb
  have w1 : W x = χb K c (SymplecticTransfer.supA (jG U).val) * W (T * tG κ) := by rw [ex]; exact hW.wh U hUn _
  have w2 : ‖W x‖ = ‖W (T * tG κ)‖ := by rw [w1, norm_mul, chi_nrm, one_mul]
  have ne : W (T * tG κ) ≠ 0 := fun h0 => hx (by rw [w1, h0, mul_zero])
  obtain ⟨sup, ineq⟩ := hC T (tG κ) (adelicDiagonal_archimedean_isDiag _) (adelicDiagonal_finite_isDiag _) ⟨κ, hκ, rfl⟩ ne
  refine ⟨b, hb, κ, hκ, e, fun i v => ?_, ?_⟩
  · have a := sup i v
    rw [finiteSimpleRoot_upperTriangular, map_mul, norm_mul, Units.val_mul, map_mul, norm_mul, ← mul_assoc] at a
    have p := nrm_mul_inv (fu b hb i.succ) v
    have q : 0 < ‖ev v (fu b hb i.succ).val‖ := norm_pos_iff.2 ((fu b hb i.succ).isUnit.map (ev v)).ne_zero
    have r : ‖ev v ((fu b hb i.succ)⁻¹).val‖ = ‖ev v (fu b hb i.succ).val‖⁻¹ := eq_inv_of_mul_eq_one_right p
    rw [r, ← div_eq_mul_inv, div_le_one q] at a
    exact a
  · rw [hT] at ineq
    rw [gauge_upperTriangular_eq_prod] at ineq
    simp only [finiteSimpleRoot_upperTriangular, finiteAbs_mul_inv] at ineq
    rw [w2]
    refine ineq.trans ?_
    have h0 : 0 ≤ hI (tG κ : G K (n + 1)) := add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (norm_nonneg _)
    calc C * hI (tG κ : G K (n + 1)) ^ B ≤ |C| * hI (tG κ : G K (n + 1)) ^ B :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg h0 _)
      _ ≤ |C| * 3 ^ B := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (hI_le hκ) _) (abs_nonneg _)
end UnitaryConverseTheorem.Cp.C4
end
end
section
open NumberField Matrix Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryConverseTheorem.Cp.C4
open AutomorphicRepresentationsGL hiding WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK eR eC eV jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff UG norm_entry_le_one_of_mem_UG)
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def gt (γ : GL (Fin n) K) : GL (Fin (n + 1)) K := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ γ
theorem em_rat (γ : GL (Fin n) K) : RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ γ) = rationalToAdelicGL₄ K _ (gt γ) := isClosedEmbedding_jG.injective (by
  show jG (tG _) = _
  rw [jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact (RankinSelbergTheory.AsC.map_emb _ _ _).symm)
def BlockEmbeddingMatrix₂ {R : Type} [CommRing R] (f : K →+* R) (γ : GL (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (gt γ).val.map f
theorem last_row (γ : GL (Fin n) K) (j) : (gt γ).val (Fin.last n) j = (1 : Matrix _ _ K) (Fin.last n) j := by
  rw [gt, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp)]
theorem rh_Gm_eq_one {R : Type} [NormedField R] (f : K →+* R) (γ : GL (Fin n) K) : rh (BlockEmbeddingMatrix₂ f γ) n = 1 :=
  rh_eq_one_of_last_row fun j => by
    rw [BlockEmbeddingMatrix₂, Matrix.map_apply, last_row, one_apply, one_apply]; split_ifs <;> simp
theorem rel {R : Type} [CommRing R] (f : AdeleRingProduct K →+* R) (γ : GL (Fin n) K) (a : G K (n + 1)) {b κ : GL (Fin (n + 1)) (AdeleRingProduct K)}
    (e : jG (rationalToAdelicGL₄ K _ (gt γ) * a) = b * κ) :
    BlockEmbeddingMatrix₂ (f.comp (φK K)) γ * (jG a).val.map f = b.val.map f * κ.val.map f := by
  rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map] at e
  have h := congrArg (fun g : GL (Fin (n + 1)) (AdeleRingProduct K) => g.val.map f) e
  simp only [Units.val_mul, Matrix.map_mul] at h
  exact h
theorem map_inv_mul {R : Type} [CommRing R] (f : AdeleRingProduct K →+* R) (g : GL (Fin m) (AdeleRingProduct K)) :
    g.val.map f * (g⁻¹).val.map f = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero f) (map_one f)]
theorem tri_map {R : Type} [CommRing R] (f : AdeleRingProduct K →+* R) {b : GL (Fin m) (AdeleRingProduct K)} (h : b.val.IsUpperTriangular) :
    (b.val.map f).IsUpperTriangular := fun i j hij => by
  rw [Matrix.map_apply, h hij, map_zero]
theorem norm_eA_le (w : ArchimedeanPlaceSum K) (y : AdeleRingProduct K) : ‖eA w y‖ ≤ ‖y.1‖ := by
  cases w with
  | inl w =>
    have e : ‖eA (.inl w) y‖ = ‖y.1.1 w‖ := Complex.norm_real _
    rw [e]; exact (norm_le_pi_norm y.1.1 w).trans (norm_fst_le _)
  | inr w => exact (norm_le_pi_norm y.1.2 w).trans (norm_snd_le _)
theorem one_le_hI (a : GLAdeles K m) : 1 ≤ hI a := by
  have h1 : 0 ≤ nI a := norm_nonneg _
  have h2 : 0 ≤ nI a⁻¹ := norm_nonneg _
  rw [hI]; linarith
theorem norm_entry_le_nI (a : GLAdeles K m) (i j) : ‖((jG a).val i j).1‖ ≤ nI a :=
  (norm_le_pi_norm (fun j => ((jG a).val i j).1) j).trans (norm_le_pi_norm (fun i j => ((jG a).val i j).1) i)
theorem ent_le (a : GLAdeles K m) (w : ArchimedeanPlaceSum K) (i j) : ‖eA w ((jG a).val i j)‖ ≤ hI a := by
  have h2 : 0 ≤ nI a⁻¹ := norm_nonneg _
  have := (norm_eA_le w _).trans (norm_entry_le_nI a i j)
  rw [hI]; linarith
theorem ent_le' (a : GLAdeles K m) (w : ArchimedeanPlaceSum K) (i j) : ‖eA w ((jG a⁻¹).val i j)‖ ≤ hI a := by
  have h2 : 0 ≤ nI a := norm_nonneg _
  have := (norm_eA_le w _).trans (norm_entry_le_nI a⁻¹ i j)
  rw [hI]; linarith
theorem ent_κ {κ : GL (Fin m) (AdeleRingProduct K)} (h : κ ∈ AdelicMaximalCompact₂ K (Fin m)) (w : ArchimedeanPlaceSum K) (i j) : ‖eA w (κ.val i j)‖ ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_adelicMaximalCompact_iff.1 h
  cases w with
  | inl w =>
    have e : ‖eA (.inl w) (κ.val i j)‖ = ‖eR w (κ.val i j)‖ := Complex.norm_real _
    rw [e]; exact norm_entry_le_one_of_mem_UG (h1 w) i j
  | inr w => exact norm_entry_le_one_of_mem_UG (h2 w) i j
def c1 (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) * (n + 1).factorial
theorem one_le_c1 (n : ℕ) : 1 ≤ c1 n := by
  have m1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have f1 : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ m1) f1
theorem arch (γ : GL (Fin n) K) (a : G K (n + 1)) {b κ : GL (Fin (n + 1)) (AdeleRingProduct K)} (hb : b.val.IsUpperTriangular)
    (hκ : κ ∈ AdelicMaximalCompact₂ K (Fin (n + 1))) (e : jG (rationalToAdelicGL₄ K _ (gt γ) * a) = b * κ) (w : ArchimedeanPlaceSum K) (k : ℕ) :
    PP (fun i => ‖eA w (b.val i i)‖) k ≤ (c1 n * hI a ^ (n + 1)) * rh (BlockEmbeddingMatrix₂ ((eA w).comp (φK K)) γ) k ∧
      rh (BlockEmbeddingMatrix₂ ((eA w).comp (φK K)) γ) k ≤ (c1 n * hI a ^ (n + 1)) * PP (fun i => ‖eA w (b.val i i)‖) k :=
  arch_cmp (by omega) (one_le_hI a) (rel (eA w) γ a e) (by rw [map_inv]; exact map_inv_mul (eA w) (jG a)) (map_inv_mul (eA w) κ)
    (ent_le a w) (ent_le' a w) (ent_κ hκ w) (ent_κ (inv_mem hκ) w) (tri_map (eA w) hb) k
end UnitaryConverseTheorem.Cp.C4
end
end
section
open NumberField Matrix Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryConverseTheorem.Cp.C4
open AutomorphicRepresentationsGL hiding WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK eR eC eV jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff UG norm_entry_le_one_of_mem_UG)
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def τv (b : GL (Fin m) (AdeleRingProduct K)) (h : b.val.IsUpperTriangular) (v : Pl K) (i : Fin m) : ℝ := ‖ev v (fu b h i).val‖
theorem τv_pos (b : GL (Fin m) (AdeleRingProduct K)) (h : b.val.IsUpperTriangular) (v : Pl K) (i : Fin m) : 0 < τv b h v i :=
  norm_pos_iff.2 ((fu b h i).isUnit.map (ev v)).ne_zero
theorem exD {Ω : Set (GLFiniteAdeles K m)} (hΩ : IsCompact Ω) : ∃ D : ℕ, 0 < D ∧ ∀ g ∈ Ω, ∀ i j,
    (D : FiniteAdeles₄ K) * g.val i j ∈ IntegralFiniteAdeles₃ K ∧ (D : FiniteAdeles₄ K) * (g⁻¹).val i j ∈ IntegralFiniteAdeles₃ K := by
  have hC : IsCompact (⋃ i, ⋃ j, ((fun g : GLFiniteAdeles K m => g.val i j) '' Ω ∪ (fun g : GLFiniteAdeles K m => (g⁻¹).val i j) '' Ω)) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => (hΩ.image (SymplecticTransfer.gl_entry_cont i j)).union
      (hΩ.image ((SymplecticTransfer.gl_entry_cont i j).comp continuous_inv))
  obtain ⟨N, N0, h⟩ := RankinSelbergTheory.den_cpt hC
  exact ⟨N, N0, fun g hg i j => ⟨h _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, .inl ⟨g, hg, rfl⟩⟩⟩),
    h _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, .inr ⟨g, hg, rfl⟩⟩⟩)⟩⟩
def nn (v : Pl K) (D : ℕ) : ℝ := ‖ev v (D : FiniteAdeles₄ K)‖
theorem ev_nat (v : Pl K) (D : ℕ) : ev v (D : FiniteAdeles₄ K) = toV v (D : K) :=
  (map_natCast (ev v) D).trans (map_natCast (toV v) D).symm
theorem nn_pos (v : Pl K) {D : ℕ} (h : 0 < D) : 0 < nn v D := by
  rw [nn, ev_nat]
  exact norm_pos_iff.2 ((map_ne_zero (toV v)).2 (Nat.cast_ne_zero.2 h.ne'))
theorem nn_le (v : Pl K) (D : ℕ) : nn v D ≤ 1 := natCast_mem (IntegralFiniteAdeles₃ K) D v
theorem nn_ent {x : FiniteAdeles₄ K} {D : ℕ} (D0 : 0 < D) (h : (D : FiniteAdeles₄ K) * x ∈ IntegralFiniteAdeles₃ K) (v : Pl K) : ‖ev v x‖ ≤ (nn v D)⁻¹ := by
  have a : nn v D * ‖ev v x‖ ≤ 1 := by
    have := h v
    rwa [map_mul, norm_mul] at this
  have p := nn_pos v D0
  rw [← one_div, le_div_iff₀ p, mul_comm]; exact a
theorem minorNorm_tailProd_bounds_finitePlace {Ω : Set (GLFiniteAdeles K (n + 1))} {D : ℕ} (D0 : 0 < D) (hD : ∀ g ∈ Ω, ∀ i j,
    (D : FiniteAdeles₄ K) * g.val i j ∈ IntegralFiniteAdeles₃ K ∧ (D : FiniteAdeles₄ K) * (g⁻¹).val i j ∈ IntegralFiniteAdeles₃ K) (γ : GL (Fin n) K) (a : G K (n + 1)) (ha : a.2 ∈ Ω)
    {b κ : GL (Fin (n + 1)) (AdeleRingProduct K)} (hb : b.val.IsUpperTriangular)
    (hκ : κ ∈ AdelicMaximalCompact₂ K (Fin (n + 1))) (e : jG (rationalToAdelicGL₄ K _ (gt γ) * a) = b * κ) (v : Pl K) (k : ℕ) :
    PP (τv b hb v) k ≤ rh (BlockEmbeddingMatrix₂ ((eV v).comp (φK K)) γ) k * (nn v D)⁻¹ ^ (n + 1) ∧
      rh (BlockEmbeddingMatrix₂ ((eV v).comp (φK K)) γ) k ≤ PP (τv b hb v) k * (nn v D)⁻¹ ^ (n + 1) :=
  fin_cmp (R := Fv K v) (A := (jG a).val.map (eV v)) (A' := (jG a⁻¹).val.map (eV v)) (κ' := (κ⁻¹).val.map (eV v)) ((one_le_inv₀ (nn_pos v D0)).2 (nn_le v D)) (rel (eV v) γ a e)
    (by rw [map_inv]; exact map_inv_mul (eV v) (jG a)) (map_inv_mul (eV v) κ)
    (fun i j => nn_ent D0 (hD _ ha i j).1 v) (fun i j => nn_ent D0 (hD _ ha i j).2 v)
    (SymplecticTransfer.mem_integralGLSubgroup.1 ((mem_adelicMaximalCompact_iff.1 hκ).2 v)).1 (SymplecticTransfer.mem_integralGLSubgroup.1 ((mem_adelicMaximalCompact_iff.1 (inv_mem hκ)).2 v)).1 (tri_map (eV v) hb) k
def MinorDenominator (n D L : ℕ) : ℕ := D ^ (n + 1) * (L ^ n * D ^ (n + 1)) ^ (n + 1)
theorem En_pos_of_pos {D L : ℕ} (D0 : 0 < D) (L0 : 0 < L) : 0 < MinorDenominator n D L := by unfold MinorDenominator; positivity
theorem natNorm_minorDenominator (v : Pl K) (D L : ℕ) : nn v (MinorDenominator n D L) = nn v D ^ (n + 1) * (nn v L ^ n * nn v D ^ (n + 1)) ^ (n + 1) := by
  simp only [nn, MinorDenominator, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, norm_mul, norm_pow]
theorem fin_main {Ω : Set (GLFiniteAdeles K (n + 1))} {D L : ℕ} (D0 : 0 < D) (L0 : 0 < L) (hD : ∀ g ∈ Ω, ∀ i j,
    (D : FiniteAdeles₄ K) * g.val i j ∈ IntegralFiniteAdeles₃ K ∧ (D : FiniteAdeles₄ K) * (g⁻¹).val i j ∈ IntegralFiniteAdeles₃ K) (γ : GL (Fin n) K) (a : G K (n + 1)) (ha : a.2 ∈ Ω)
    {b κ : GL (Fin (n + 1)) (AdeleRingProduct K)} (hb : b.val.IsUpperTriangular)
    (hκ : κ ∈ AdelicMaximalCompact₂ K (Fin (n + 1))) (e : jG (rationalToAdelicGL₄ K _ (gt γ) * a) = b * κ)
    (hs : ∀ (i : Fin n) v, ‖ev v (L : FiniteAdeles₄ K)‖ * ‖ev v (fu b hb i.castSucc).val‖ ≤ ‖ev v (fu b hb i.succ).val‖) (v : Pl K) (k : ℕ) :
    nn v (MinorDenominator n D L) * PP (τv b hb v) k ≤ 1 ∧ nn v (MinorDenominator n D L) * rh (BlockEmbeddingMatrix₂ ((eV v).comp (φK K)) γ) k ≤ 1 ∧
      nn v (MinorDenominator n D L) * rh (BlockEmbeddingMatrix₂ ((eV v).comp (φK K)) γ) k ≤ PP (τv b hb v) k := by
  rw [natNorm_minorDenominator]
  exact fin_num (ρ := fun k => rh (BlockEmbeddingMatrix₂ ((eV v).comp (φK K)) γ) k) (nn_pos v D0) (nn_le v D) (nn_pos v L0) (nn_le v L) (τv_pos b hb v)
    (fun k => minorSup_nonneg _ _) (minorNorm_tailProd_bounds_finitePlace D0 hD γ a ha hb hκ e v) (rh_Gm_eq_one _ γ) (fun i => hs i v) k
def abH : (FiniteAdeles₄ K)ˣ →* ℝ := ⟨⟨abF, finiteIdelicNorm_one⟩, finiteIdelicNorm_mul⟩
def localNormHom (v : Pl K) : (FiniteAdeles₄ K)ˣ →* ℝ := ⟨⟨fun x => ‖ev v x.val‖, by simp⟩, fun x y => by simp⟩
theorem finiteIdeleNorm_le_one (x : (FiniteAdeles₄ K)ˣ) (h : ∀ v, ‖ev v x.val‖ ≤ 1) : abF x ≤ 1 := by
  simpa using LocalHarmonicAnalysis.FlathNumberField.finiteIdeleNorm_le_prod x (T := ∅) fun v _ => h v
theorem finiteIdeleNorm_inv (x : (FiniteAdeles₄ K)ˣ) : abF x⁻¹ = (abF x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← finiteIdelicNorm_mul, inv_mul_cancel, finiteIdelicNorm_one])
theorem pf (z : Kˣ) : abF (principalIdele₂ K z).2 * ∏ w : ArchimedeanPlaceSum K, ‖eA w (φK K z)‖ ^ dw w = 1 := by
  have h := ideleNorm_principal_eq_one z
  rw [ideleNorm_eq_prod] at h
  rw [Fintype.prod_sum_type, ← h]
  have e1 : ∏ w : RP K, ‖eA (.inl w) (φK K z)‖ ^ dw (K := K) (.inl w) = ∏ w, |((principalIdele₂ K z).1.1 w : ℝ)| :=
    Finset.prod_congr rfl fun w _ => by
      rw [show dw (K := K) (.inl w) = 1 from rfl, pow_one]; exact Complex.norm_real _
  have e2 : ∏ w : CP K, ‖eA (.inr w) (φK K z)‖ ^ dw (K := K) (.inr w) = ∏ w, ‖((principalIdele₂ K z).1.2 w : ℂ)‖ ^ 2 :=
    Finset.prod_congr rfl fun w _ => rfl
  rw [e1, e2]; ring
def eU (E : ℕ) (h : 0 < E) : (FiniteAdeles₄ K)ˣ := (principalIdele₂ K (Units.mk0 (E : K) (Nat.cast_ne_zero.2 h.ne'))).2
theorem norm_eval_natIdele {E : ℕ} (h : 0 < E) (v : Pl K) : ‖ev v (eU (K := K) E h).val‖ = nn v E := by
  rw [nn, ev_nat]; rfl
section
variable {b : GL (Fin m) (AdeleRingProduct K)} (hb : b.val.IsUpperTriangular) {E : ℕ} (h0 : 0 < E)
theorem norm_eval_tailProd (v : Pl K) (k : ℕ) : ‖ev v (PP (fu b hb) k).val‖ = PP (τv b hb v) k := map_tailProd (localNormHom v) _ k
theorem finiteIdeleNorm_tailProd (k : ℕ) : abF (PP (fu b hb) k) = PP (fun i => abF (fu b hb i)) k := map_tailProd abH _ k
theorem F1 {k : ℕ} (h : ∀ v, nn v E * PP (τv b hb v) k ≤ 1) :
    abF (eU (K := K) E h0) * PP (fun i => abF (fu b hb i)) k ≤ 1 := by
  rw [← finiteIdeleNorm_tailProd, ← finiteIdelicNorm_mul]
  refine finiteIdeleNorm_le_one _ fun v => ?_
  rw [Units.val_mul, map_mul, norm_mul, norm_eval_natIdele, norm_eval_tailProd]; exact h v
theorem F2 {k : ℕ} (z : Kˣ) (h : ∀ v, nn v E * ‖toV v (z : K)‖ ≤ PP (τv b hb v) k) :
    abF (eU (K := K) E h0) ≤ PP (fun i => abF (fu b hb i)) k * ∏ w : ArchimedeanPlaceSum K, ‖eA w (φK K z)‖ ^ dw w := by
  have p := pf z
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ w : ArchimedeanPlaceSum K, ‖eA w (φK K z)‖ ^ dw w := ⟨_, rfl⟩
  rw [← hN] at p ⊢
  have x : abF (eU (K := K) E h0 * (principalIdele₂ K z).2 * (PP (fu b hb) k)⁻¹) ≤ 1 := by
    refine finiteIdeleNorm_le_one _ fun v => ?_
    have r : ‖ev v ((PP (fu b hb) k)⁻¹).val‖ = ‖ev v (PP (fu b hb) k).val‖⁻¹ :=
      eq_inv_of_mul_eq_one_right (nrm_mul_inv _ v)
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, norm_mul, norm_mul, norm_eval_natIdele, r, norm_eval_tailProd, ← div_eq_mul_inv,
      div_le_one (PP_pos_of_forall_pos (τv_pos b hb v) k)]
    exact h v
  rw [finiteIdelicNorm_mul, finiteIdelicNorm_mul, finiteIdeleNorm_inv, finiteIdeleNorm_tailProd] at x
  have F0 : 0 < PP (fun i => abF (fu b hb i)) k := PP_pos_of_forall_pos (fun i => finiteIdeleNorm_pos₂ _) k
  rw [← div_eq_mul_inv, div_le_one F0] at x
  have N0 : 0 ≤ N := hN ▸ Finset.prod_nonneg fun w _ => by positivity
  calc abF (eU (K := K) E h0) = abF (eU (K := K) E h0) * (abF (principalIdele₂ K z).2 * N) := by rw [p, mul_one]
    _ = (abF (eU (K := K) E h0) * abF (principalIdele₂ K z).2) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x N0
end
end UnitaryConverseTheorem.Cp.C4
end
end
section
open NumberField Matrix Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryConverseTheorem.Cp.C4
open AutomorphicRepresentationsGL hiding WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK eR eC eV jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff UG norm_entry_le_one_of_mem_UG)
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
abbrev LowerMinorIndex (n : ℕ) := Σ k : Fin (n + 1), ({i : Fin (n + 1) // k.1 ≤ i.1} → Fin (n + 1))
def pv (γ : GL (Fin n) K) (j : LowerMinorIndex n) : K := lowerRowsMinor (gt γ).val j.1 j.2
def ArchimedeanSizeProd (y : K) : ℝ := ∏ w : ArchimedeanPlaceSum K, (1 + ‖eA w (φK K y)‖)
def ht (γ : GL (Fin n) K) : ℝ := ∏ j : LowerMinorIndex n, ArchimedeanSizeProd (pv γ j)
theorem one_le_archimedeanSizeProd (y : K) : 1 ≤ ArchimedeanSizeProd y := one_le_finset_prod_real fun w => le_add_of_nonneg_right (norm_nonneg _)
theorem one_le_ht (γ : GL (Fin n) K) : 1 ≤ ht γ := one_le_finset_prod_real fun j => one_le_archimedeanSizeProd _
theorem minor_le {R : Type} [NormedField R] (f : K →+* R) (γ : GL (Fin n) K) (k s) :
    ‖f (lowerRowsMinor (gt γ).val k s)‖ ≤ rh (BlockEmbeddingMatrix₂ f γ) k := by
  rw [← bottomMinor_map]; exact norm_minor_le_minorSup _ _ _
theorem ex_minor (γ : GL (Fin n) K) (k : ℕ) : ∃ s, lowerRowsMinor (gt γ).val k s ≠ 0 :=
  CellEstimates.d_exists_minor (gt γ).val ((Matrix.isUnit_iff_isUnit_det _).1 (gt γ).isUnit).ne_zero k
theorem ht_le (γ : GL (Fin n) K) {Y : ℝ} (hY : 1 ≤ Y) (h : ∀ w k, rh (BlockEmbeddingMatrix₂ ((eA w).comp (φK K)) γ) k ≤ Y) (P : ℕ) :
    ht γ ^ P ≤ (2 * Y) ^ (Fintype.card (ArchimedeanPlaceSum K) * Fintype.card (LowerMinorIndex n) * P) := by
  have a : ∀ j : LowerMinorIndex n, ArchimedeanSizeProd (pv γ j) ≤ (2 * Y) ^ Fintype.card (ArchimedeanPlaceSum K) := fun j => by
    calc ArchimedeanSizeProd (pv γ j) ≤ ∏ _w : ArchimedeanPlaceSum K, (2 * Y) := Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => by
          have := (minor_le ((eA w).comp (φK K)) γ j.1 j.2).trans (h w _)
          have e : ‖eA w (φK K (pv γ j))‖ ≤ Y := this
          linarith
      _ = _ := by simp
  have b : ht γ ≤ ((2 * Y) ^ Fintype.card (ArchimedeanPlaceSum K)) ^ Fintype.card (LowerMinorIndex n) := by
    calc ht γ ≤ ∏ _j : LowerMinorIndex n, (2 * Y) ^ Fintype.card (ArchimedeanPlaceSum K) :=
          Finset.prod_le_prod₀ (fun j _ => by linarith [one_le_archimedeanSizeProd (pv γ j)]) fun j _ => a j
      _ = _ := by simp
  rw [pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by linarith [one_le_ht γ]) b _
def e4 (K : Type) [Field K] [NumberField K] (n P : ℕ) : ℕ := Fintype.card (ArchimedeanPlaceSum K) * Fintype.card (LowerMinorIndex n) * P
theorem est {c : Bool} {W : G K (n + 1) → ℂ} (hW : IsGaugeBounded c W) {Ω : Set (GLFiniteAdeles K (n + 1))} (hΩ : IsCompact Ω) (P : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ (γ : GL (Fin n) K) (a : G K (n + 1)), a.2 ∈ Ω →
      W (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ γ) * a) ≠ 0 → (∀ j, ∃ z : 𝓞 K, (z : K) = E * pv γ j) ∧
        ‖W (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ γ) * a)‖ * ht γ ^ P ≤ C * hI a ^ B := by
  obtain ⟨A, L, L0, hAL⟩ := gauge_iwasawa_bound hW
  obtain ⟨D, D0, hD⟩ := exD hΩ
  have E0 := En_pos_of_pos (n := n) D0 L0
  obtain ⟨C₀, hC₀⟩ := hAL (e1 n (Fintype.card (ArchimedeanPlaceSum K)) A + e0 n * e4 K n P)
  have cE0 := finiteIdeleNorm_pos₂ (eU (K := K) _ E0)
  have cE1 : abF (eU (K := K) _ E0) ≤ 1 := finiteIdeleNorm_le_one _ fun v => by rw [norm_eval_natIdele]; exact nn_le v _
  refine ⟨MinorDenominator n D L, E0, 2 ^ e4 K n P * (|C₀| * ((abF (eU (K := K) _ E0)) ^ 4)⁻¹ ^ (A * n * (Fintype.card (ArchimedeanPlaceSum K) + 1))) *
    c1 n ^ (e1 n (Fintype.card (ArchimedeanPlaceSum K)) A + e0 n * e4 K n P),
    (n + 1) * (e1 n (Fintype.card (ArchimedeanPlaceSum K)) A + e0 n * e4 K n P), ?_, fun γ a ha hne => ?_⟩
  · have := one_le_c1 n
    positivity
  rw [em_rat] at hne ⊢
  obtain ⟨b, hb, κ, hκ, e', hs, hW'⟩ := hC₀ _ hne
  have fm := fin_main D0 L0 hD γ a ha hb hκ e' hs
  refine ⟨fun j => LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of fun v => ?_, ?_⟩
  · rw [map_mul, norm_mul]
    have e : ‖toV v (MinorDenominator n D L : K)‖ = nn v (MinorDenominator n D L) := by rw [nn, ev_nat]
    have p : ‖toV v (pv γ j)‖ ≤ rh (BlockEmbeddingMatrix₂ ((eV v).comp (φK K)) γ) j.1 := minor_le ((eV v).comp (φK K)) γ j.1 j.2
    rw [e]
    exact (mul_le_mul_of_nonneg_left p (nn_pos v E0).le).trans (fm v j.1).2.1
  choose s hs' using ex_minor γ
  have hβ : 1 ≤ c1 n * hI a ^ (n + 1) := one_le_mul_of_one_le_of_one_le (one_le_c1 n) (one_le_pow₀ (one_le_hI a))
  have τ0 : ∀ (w : ArchimedeanPlaceSum K) (i : Fin (n + 1)), 0 < ‖eA w (b.val i i)‖ := fun w i =>
    norm_pos_iff.2 ((du b hb i).isUnit.map (eA w)).ne_zero
  have H1 := fun k w => arch γ a hb hκ e' w k
  have H2 : ∀ w : ArchimedeanPlaceSum K, rh (BlockEmbeddingMatrix₂ ((eA w).comp (φK K)) γ) n = 1 := fun w => rh_Gm_eq_one _ γ
  have hd : ∀ w : ArchimedeanPlaceSum K, 1 ≤ dw w ∧ dw w ≤ 2 := fun w => by cases w <;> simp [dw]
  have hh := heart (d := dw) hd (τ := fun w i => ‖eA w (b.val i i)‖) τ0 (φ := fun i => abF (fu b hb i)) (fun i => finiteIdeleNorm_pos₂ _)
    (ρ := fun k w => rh (BlockEmbeddingMatrix₂ ((eA w).comp (φK K)) γ) k)
    (ν := fun k w => ‖eA w (φK K (Units.mk0 _ (hs' k) : Kˣ))‖) hβ cE0 cE1 H1 H2
    (fun k w => norm_pos_iff.2 (((Units.mk0 _ (hs' k) : Kˣ).isUnit.map ((eA w).comp (φK K))).ne_zero))
    (fun k w => minor_le ((eA w).comp (φK K)) γ k (s k))
    (fun k => F1 hb E0 fun v => (fm v k).1)
    (fun k => F2 hb E0 (Units.mk0 _ (hs' k)) fun v => by
      have p : ‖toV v (lowerRowsMinor (gt γ).val k (s k))‖ ≤ rh (BlockEmbeddingMatrix₂ ((eV v).comp (φK K)) γ) k := minor_le ((eV v).comp (φK K)) γ k (s k)
      exact (mul_le_mul_of_nonneg_left p (nn_pos v E0).le).trans (fm v k).2.2)
    (norm_nonneg (W (rationalToAdelicGL₄ K _ (gt γ) * a))) (hW'.trans (le_abs_self _))
  have fl := final (n := n) (e2 := e0 n * e4 K n P) (one_le_rootRatioProduct τ0) hβ cE0 (norm_nonneg _) (abs_nonneg _) hh
  have Qb : 1 ≤ RootRatioProduct (fun (w : ArchimedeanPlaceSum K) (i : Fin (n + 1)) => ‖eA w (b.val i i)‖) * (c1 n * hI a ^ (n + 1)) :=
    one_le_mul_of_one_le_of_one_le (one_le_rootRatioProduct τ0) hβ
  have hl := ht_le γ (one_le_pow₀ Qb (n := e0 n)) (fun w k => rho_le (ρ := fun k w => rh (BlockEmbeddingMatrix₂ ((eA w).comp (φK K)) γ) k) τ0 hβ H1 H2 k w) P
  rw [mul_pow, ← pow_mul] at hl
  obtain ⟨X, hX⟩ : ∃ X, X = (RootRatioProduct (fun (w : ArchimedeanPlaceSum K) (i : Fin (n + 1)) => ‖eA w (b.val i i)‖) * (c1 n * hI a ^ (n + 1))) ^
    (e0 n * (Fintype.card (ArchimedeanPlaceSum K) * Fintype.card (LowerMinorIndex n) * P)) := ⟨_, rfl⟩
  rw [← hX] at hl
  have e2e : e0 n * e4 K n P = e0 n * (Fintype.card (ArchimedeanPlaceSum K) * Fintype.card (LowerMinorIndex n) * P) := rfl
  rw [e2e, ← hX] at fl
  have W0 := norm_nonneg (W (rationalToAdelicGL₄ K _ (gt γ) * a))
  have t0 : (0 : ℝ) < 2 ^ e4 K n P := by positivity
  calc ‖W (rationalToAdelicGL₄ K _ (gt γ) * a)‖ * ht γ ^ P ≤ ‖W (rationalToAdelicGL₄ K _ (gt γ) * a)‖ * (2 ^ e4 K n P * X) :=
        mul_le_mul_of_nonneg_left hl W0
    _ = 2 ^ e4 K n P * (‖W (rationalToAdelicGL₄ K _ (gt γ) * a)‖ * X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left fl t0.le
    _ = _ := by rw [← e2e, mul_pow (c1 n), ← pow_mul]; ring
end UnitaryConverseTheorem.Cp.C4
end
end
section
open NumberField Matrix Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryConverseTheorem.Cp.C4
open AutomorphicRepresentationsGL hiding WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK eR eC eV jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff UG norm_entry_le_one_of_mem_UG)
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem sum_fin {X : Type} {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x) (hs : Summable h) (c : ℕ) :
    Summable fun Z : Fin c → X => ∏ j, h (Z j) := by
  induction c with
  | zero =>
    haveI : Finite (Fin 0 → X) := Finite.of_subsingleton
    exact summable_of_finite_support (Set.toFinite _)
  | succ c ih =>
    have a := Summable.mul_of_nonneg hs ih h0 fun Z => Finset.prod_nonneg fun j _ => h0 _
    rw [← (Fin.consEquiv fun _ : Fin (c + 1) => X).summable_iff]
    refine a.congr fun p => ?_
    simp [Function.comp, Fin.prod_univ_succ, Fin.consEquiv]
theorem sum_pi {X J : Type} [Fintype J] {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x) (hs : Summable h) :
    Summable fun Z : J → X => ∏ j, h (Z j) := by
  have e := Fintype.equivFin J
  have a := sum_fin h0 hs (Fintype.card J)
  rw [← (Equiv.arrowCongr e (Equiv.refl X)).summable_iff] at a
  refine a.congr fun Z => ?_
  simp only [Function.comp, Equiv.arrowCongr_apply, Equiv.coe_refl]
  exact Fintype.prod_equiv e.symm _ _ fun i => rfl
theorem one_add_norm_le_archimedeanSizeProd (w : ArchimedeanPlaceSum K) (x : K) : 1 + ‖eA w (φK K x)‖ ≤ ArchimedeanSizeProd x :=
  le_univ_prod_of_one_le (f := fun w => 1 + ‖eA w (φK K x)‖) (fun w => le_add_of_nonneg_right (norm_nonneg _)) w
theorem mix_le (x : K) : ‖mixedEmbedding K x‖ ≤ ArchimedeanSizeProd x := by
  have P0 : 0 ≤ ArchimedeanSizeProd x := by linarith [one_le_archimedeanSizeProd x]
  refine (Prod.norm_def _).le.trans (max_le ((pi_norm_le_iff_of_nonneg P0).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg P0).2 fun w => ?_))
  · have a := one_add_norm_le_archimedeanSizeProd (.inl w) x
    have e : ‖eA (.inl w) (φK K x)‖ = ‖(mixedEmbedding K x).1 w‖ := Complex.norm_real _
    linarith
  · have a := one_add_norm_le_archimedeanSizeProd (.inr w) x
    have e : ‖eA (.inr w) (φK K x)‖ = ‖(mixedEmbedding K x).2 w‖ := rfl
    linarith
theorem sum_O {E : ℕ} (E0 : 0 < E) {P : ℕ} (hP : Module.finrank ℚ K < P) :
    Summable fun z : 𝓞 K => (ArchimedeanSizeProd ((z : K) / E))⁻¹ ^ P := by
  have hP' : (Module.finrank ℚ K : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have E0' : (E : K) ≠ 0 := Nat.cast_ne_zero.2 E0.ne'
  have s0 : Summable fun a : 𝓞 K => ‖mixedEmbedding K (a : K)‖ ^ (-(P : ℝ)) := by convert ClassFieldsTheory.Th.summable_norm_mixedEmbedding_rpow_neg₂ (K := K) hP'
  obtain ⟨c, hc⟩ : ∃ c, c = ‖mixedEmbedding K (E : K)‖ := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ norm_pos_iff.2 ((map_ne_zero _).2 E0')
  refine Summable.of_norm_bounded_eventually (s0.mul_left (c ^ P)) ?_
  filter_upwards [eventually_cofinite_ne (0 : 𝓞 K)] with z hz
  have z0 : (z : K) ≠ 0 := by simpa using hz
  have p1 := one_le_archimedeanSizeProd ((z : K) / E)
  have p0 : 0 < ArchimedeanSizeProd ((z : K) / E) := by linarith
  have m0 : 0 < ‖mixedEmbedding K (z : K)‖ := norm_pos_iff.2 ((map_ne_zero _).2 z0)
  have l : ‖mixedEmbedding K (z : K)‖ ≤ c * ArchimedeanSizeProd ((z : K) / E) := by
    have e : (z : K) = E * ((z : K) / E) := by field_simp
    conv_lhs => rw [e, map_mul]
    rw [hc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (mix_le _) (norm_nonneg _))
  rw [Real.rpow_neg m0.le, Real.rpow_natCast, Real.norm_of_nonneg (by positivity), inv_pow, ← inv_pow, ← inv_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← div_eq_mul_inv, inv_le_comm₀ p0 (by positivity), inv_div, div_le_iff₀ c0]
  linarith
theorem gt_mul (γ γ' : GL (Fin n) K) : gt (γ * γ') = gt γ * gt γ' := map_mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ) γ γ'
theorem gt_inv (γ : GL (Fin n) K) : gt γ⁻¹ = (gt γ)⁻¹ := map_inv (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ) γ
theorem gt_ent (δ : GL (Fin n) K) (i j : Fin n) : (gt δ).val i.castSucc j.castSucc = δ.val i j := by
  rw [gt, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_pos ⟨i.2, j.2⟩]; rfl
theorem mul_inv_mem_rowGroup_of_eq {γ γ' : GL (Fin n) K} (h : pv γ = pv γ') : γ' * γ⁻¹ ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K := by
  have a := Star.rows_uni 0 (gt γ).val (gt γ').val ((gt γ)⁻¹).val (Units.mul_inv _) fun k s _ => (congrFun h ⟨k, s⟩).symm
  intro i j _ hj
  have b := a i.castSucc (Nat.zero_le _) j.castSucc (Fin.castSucc_le_castSucc_iff.2 hj)
  rw [← Units.val_mul, ← gt_inv, ← gt_mul, gt_ent] at b
  simpa [eq_comm] using b
theorem QN_eq_of_minors_eq {q q' : RationalUnipotentQuotient K n} (h : pv q.out = pv q'.out) : q = q' := by
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  exact Quotient.sound (QuotientGroup.rightRel_apply.2 (mul_inv_mem_rowGroup_of_eq h))
def tt (E P : ℕ) (q : RationalUnipotentQuotient K n) : ℝ := if ∀ j, ∃ z : 𝓞 K, (z : K) = E * pv q.out j then (ht q.out)⁻¹ ^ P else 0
theorem tt_nonneg (E P : ℕ) (q : RationalUnipotentQuotient K n) : 0 ≤ tt E P q := by
  unfold tt; split_ifs
  · have := one_le_ht q.out
    positivity
  · exact le_rfl
theorem tt_sum {E P : ℕ} (E0 : 0 < E) (hP : Module.finrank ℚ K < P) : Summable (tt (K := K) (n := n) E P) := by
  have E0' : (E : K) ≠ 0 := Nat.cast_ne_zero.2 E0.ne'
  let I : RationalUnipotentQuotient K n → Prop := fun q => ∀ j, ∃ z : 𝓞 K, (z : K) = E * pv q.out j
  choose Z hZ using fun q : {q // I q} => q.2
  have Zi : Function.Injective Z := fun q q' e => Subtype.ext (QN_eq_of_minors_eq (funext fun j => mul_left_cancel₀ E0' (by
    rw [← hZ, ← hZ, e])))
  have s := (sum_pi (J := LowerMinorIndex n) (fun z : 𝓞 K => by have := one_le_archimedeanSizeProd ((z : K) / E); positivity) (sum_O E0 hP)).comp_injective Zi
  rw [← (Subtype.val_injective (p := I)).summable_iff (f := tt E P) fun x hx => by
    have : ¬ I x := fun c => hx ⟨⟨x, c⟩, rfl⟩
    simp only [tt, if_neg this, I] at *]
  refine s.congr fun q => ?_
  simp only [Function.comp, tt]
  rw [if_pos q.2, ht, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hZ, mul_div_cancel_left₀ _ E0']
end UnitaryConverseTheorem.Cp.C4
end
end
section
open NumberField Matrix Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace C4
theorem continuous_archimedeanNorm₂ {m : ℕ} : Continuous (nI : GLAdeles K m → ℝ) :=
  continuous_norm.comp (continuous_pi fun i => continuous_pi fun j =>
    continuous_fst.comp ((SymplecticTransfer.gl_entry_cont i j).comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous))
theorem hI_cont {m : ℕ} : Continuous (hI : GLAdeles K m → ℝ) :=
  (continuous_const.add continuous_archimedeanNorm₂).add (continuous_archimedeanNorm₂.comp continuous_inv)
theorem archimedeanNorm_congr {m : ℕ} {a b : GLAdeles K m} (h : a.1 = b.1) : nI a = nI b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain rfl : a1 = b1 := h
  rfl
theorem hI_congr {m : ℕ} {a b : GLAdeles K m} (h : a.1 = b.1) : hI a = hI b := by
  rw [hI, hI, archimedeanNorm_congr h, archimedeanNorm_congr (a := a⁻¹) (b := b⁻¹) (by show a.1⁻¹ = b.1⁻¹; rw [h])]
theorem maj {c : Bool} {W : G K (n + 1) → ℂ} (hW : IsGaugeBounded c W) {Ω : Set (GLFiniteAdeles K (n + 1))} (hΩ : IsCompact Ω) :
    ∃ (t : RationalUnipotentQuotient K n → ℝ) (C : ℝ) (B : ℕ), Summable t ∧ (∀ q, 0 ≤ t q) ∧ 0 ≤ C ∧ ∀ (q : RationalUnipotentQuotient K n) (a : G K (n + 1)), a.2 ∈ Ω →
      ‖W (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ q.out) * a)‖ ≤ C * hI a ^ B * t q := by
  obtain ⟨E, E0, C, B, C0, h⟩ := est hW hΩ (Module.finrank ℚ K + 1)
  refine ⟨tt E _, C, B, tt_sum E0 (Nat.lt_succ_self _), tt_nonneg E _, C0, fun q a ha => ?_⟩
  have hh0 : 0 ≤ hI a := by linarith [one_le_hI a]
  by_cases e : W (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ q.out) * a) = 0
  · rw [e, norm_zero]
    exact mul_nonneg (mul_nonneg C0 (pow_nonneg hh0 _)) (tt_nonneg E _ q)
  obtain ⟨i, l⟩ := h q.out a ha e
  have ht0 : 0 < ht q.out := by linarith [one_le_ht q.out]
  rw [tt, if_pos i, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact l
end C4
open C4 in
theorem conv : Conv := by
  intro K _ _ n hn c W hW
  have hc : ∀ q : RationalUnipotentQuotient K n, Continuous fun g => W (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ q.out) * g) := fun q =>
    hW.cont.comp (continuous_const.mul continuous_id)
  obtain ⟨U, Uo, hU⟩ := hW.lev
  have loc : ∀ g₀ : G K (n + 1), ∃ O : Set (G K (n + 1)), IsOpen O ∧ g₀ ∈ O ∧ ∃ u : RationalUnipotentQuotient K n → ℝ, Summable u ∧
      ∀ q, ∀ g ∈ O, ‖W (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ q.out) * g)‖ ≤ u q := fun g₀ => by
    obtain ⟨t, C, B, ts, t0, c0, hb⟩ := maj hW (isCompact_singleton (x := g₀.2))
    refine ⟨{g | g₀.2⁻¹ * g.2 ∈ U} ∩ {g | hI g < hI g₀ + 1},
      (Uo.preimage (continuous_const.mul continuous_snd)).inter (isOpen_lt hI_cont continuous_const),
      ⟨by simp [U.one_mem], by simp⟩, fun q => C * (hI g₀ + 1) ^ B * t q, ts.mul_left _, fun q g hg => ?_⟩
    have e : W (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ q.out) * g) = W (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ q.out) * (g.1, g₀.2)) := by
      have := hU _ hg.1 (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ q.out) * (g.1, g₀.2))
      rw [← this, mul_assoc]
      congr 2
      exact Prod.ext (mul_one _).symm (mul_inv_cancel_left _ _).symm
    rw [e]
    refine (hb q (g.1, g₀.2) rfl).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c0) (t0 q))
    rw [hI_congr (a := (g.1, g₀.2)) (b := g) rfl]
    exact pow_le_pow_left₀ (by linarith [one_le_hI g]) (le_of_lt hg.2) _
  refine ⟨⟨fun g => ∑' q : RationalUnipotentQuotient K n, ‖W (RankinSelbergTheory.em n.le_succ (rationalToAdelicGL₄ K _ q.out) * g)‖, fun u hu g₀ => ?_⟩, ?_, fun Ω hΩ => ?_⟩
  · obtain ⟨O, oO, mO, v, vs, hv⟩ := loc g₀
    refine ⟨O, oO.mem_nhds mO, ?_⟩
    exact tendstoUniformlyOn_tsum vs (fun q g hg => by rw [norm_norm]; exact hv q g hg) u hu
  · rw [continuous_iff_continuousAt]
    intro g₀
    obtain ⟨O, oO, mO, v, vs, hv⟩ := loc g₀
    have co : ContinuousOn (ser W) O := continuousOn_tsum (fun q => (hc q).continuousOn) vs hv
    exact co.continuousAt (oO.mem_nhds mO)
  · obtain ⟨t, C, B, ts, t0, c0, hb⟩ := maj hW hΩ
    refine ⟨C * ∑' q, t q, B, fun g hg => ?_⟩
    have l := tsum_of_norm_bounded (ts.mul_left (C * hI g ^ B)).hasSum fun q => hb q g hg
    rw [tsum_mul_left] at l
    rw [Real.rpow_natCast]
    calc ‖ser W g‖ ≤ C * hI g ^ B * ∑' q, t q := l
      _ = C * (∑' q, t q) * hI g ^ B := by ring
end UnitaryConverseTheorem.Cp
end
end
