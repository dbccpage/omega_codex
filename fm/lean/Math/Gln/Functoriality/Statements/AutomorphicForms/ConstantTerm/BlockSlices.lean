import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.LieAction
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.LieStable
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.ScalarSubquotient
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.BlockSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (rho prods HasLeviBlocks)
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc leviBlockDiagonalHom dlt)
section emb
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
def emb (i : Fin r) (g : GK K (m i)) : GK K (∑ l, m l) := adelicBlockDiagonal₂ (Pi.mulSingle i g : AdelicLevi K m)
theorem emb_mul (i : Fin r) (a b : GK K (m i)) : emb (m := m) i (a * b) = emb i a * emb i b := by
  have := ((InducedModule.grp K r m).2.2.1 (Pi.mulSingle i a) (Pi.mulSingle i b)).1
  rwa [← Pi.mulSingle_mul] at this
theorem emb_one (i : Fin r) : emb (K := K) (m := m) i 1 = 1 := by
  have := (InducedModule.grp K r m).2.2.2.1
  rw [emb, Pi.mulSingle_one]; exact this
theorem emb_cont (i : Fin r) : Continuous (emb (K := K) (m := m) i) := by
  have c : Continuous fun g : GK K (m i) => (Pi.mulSingle i g : AdelicLevi K m) := by
    refine continuous_pi fun l => ?_
    by_cases e : l = i
    · subst e; simp only [Pi.mulSingle_eq_same]; exact continuous_id
    · simp only [Pi.mulSingle_eq_of_ne e]; exact continuous_const
  exact (InducedModule.grp K r m).2.2.2.2.1.comp c
theorem blockEmbedding_mem_maximalCompact (i : Fin r) {k : GK K (m i)} (hk : k ∈ StandardMaximalCompactAdelic K (m i)) : emb (m := m) i k ∈ StandardMaximalCompactAdelic K (∑ l, m l) := by
  obtain ⟨-, -, -, -, -, -, -, -, g9, -⟩ := InducedModule.grp K r m
  refine g9 _ fun l => ?_
  by_cases e : l = i
  · subst e; simpa using hk
  · simp [Pi.mulSingle_eq_of_ne e, one_mem]
theorem update_mul_eq_mul_mulSingle₂ (y : AdelicLevi K m) (i : Fin r) (h t : GK K (m i)) :
    Function.update y i (h * t) = Function.update y i h * (Pi.mulSingle i t : AdelicLevi K m) := by
  funext l
  by_cases e : l = i
  · subst e; simp
  · simp [e, Pi.mulSingle_eq_of_ne e]
theorem update_mul_eq_mulSingle_mul_levi (y : AdelicLevi K m) (i : Fin r) (h t : GK K (m i)) :
    Function.update y i (t * h) = (Pi.mulSingle i t : AdelicLevi K m) * Function.update y i h := by
  funext l
  by_cases e : l = i
  · subst e; simp
  · simp [e, Pi.mulSingle_eq_of_ne e]
theorem leviEmbedding_update_mul_right (y : AdelicLevi K m) (i : Fin r) (h t : GK K (m i)) :
    adelicBlockDiagonal₂ (Function.update y i (h * t)) = adelicBlockDiagonal₂ (Function.update y i h) * emb i t := by
  rw [update_mul_eq_mul_mulSingle₂]; exact ((InducedModule.grp K r m).2.2.1 _ _).1
theorem leviEmbedding_update_mul_left (y : AdelicLevi K m) (i : Fin r) (h t : GK K (m i)) :
    adelicBlockDiagonal₂ (Function.update y i (t * h)) = emb i t * adelicBlockDiagonal₂ (Function.update y i h) := by
  rw [update_mul_eq_mulSingle_mul_levi]; exact ((InducedModule.grp K r m).2.2.1 _ _).1
theorem leviModulus_mulSingle₂ (i : Fin r) (g : GK K (m i)) : dlt (Pi.mulSingle i g : AdelicLevi K m) = DeterminantTwist₂.cx (rho m i) g := by
  unfold dlt DeterminantTwist₂.cx
  rw [Finset.prod_eq_single i (fun l _ hl => by rw [Pi.mulSingle_eq_of_ne hl, adelicDet_one, ideleNorm_one₂, Real.one_rpow])
    (by simp), Pi.mulSingle_eq_same, Complex.ofReal_cpow (ideleNorm_pos₂ _).le]
theorem modulus_update_mul_right (y : AdelicLevi K m) (i : Fin r) (h t : GK K (m i)) :
    dlt (Function.update y i (h * t)) = dlt (Function.update y i h) * DeterminantTwist₂.cx (rho m i) t := by
  rw [update_mul_eq_mul_mulSingle₂, ((InducedModule.grp K r m).2.2.1 _ _).2.1, leviModulus_mulSingle₂]
theorem modulus_update_mul_left (y : AdelicLevi K m) (i : Fin r) (h t : GK K (m i)) :
    dlt (Function.update y i (t * h)) = DeterminantTwist₂.cx (rho m i) t * dlt (Function.update y i h) := by
  rw [update_mul_eq_mulSingle_mul_levi, ((InducedModule.grp K r m).2.2.1 _ _).2.1, leviModulus_mulSingle₂]
theorem leviModulus_apply_ne_zero (y : AdelicLevi K m) : dlt y ≠ 0 := ((InducedModule.grp K r m).2.2.1 y y).2.2
theorem vr_slc_apply (f : Fa K (∑ l, m l)) (i : Fin r) (y : AdelicLevi K m) (h : GK K (m i)) :
    vr (slc f) i y h = (dlt (Function.update y i h))⁻¹ * f (adelicBlockDiagonal₂ (Function.update y i h)) := rfl
theorem rightTranslate_inVariable_slice (f : Fa K (∑ l, m l)) (i : Fin r) (y : AdelicLevi K m) (t : GK K (m i)) :
    rt t (vr (slc f) i y) = (DeterminantTwist₂.cx (rho m i) t)⁻¹ • vr (slc (rt (emb i t) f)) i y := by
  funext h
  show vr (slc f) i y (h * t) = (DeterminantTwist₂.cx (rho m i) t)⁻¹ * vr (slc (rt (emb i t) f)) i y h
  rw [vr_slc_apply, vr_slc_apply, leviEmbedding_update_mul_right, modulus_update_mul_right, mul_inv, rt]
  ring
theorem vr_slc_apply_mul_left (f : Fa K (∑ l, m l)) (i : Fin r) (y : AdelicLevi K m) (t h : GK K (m i)) :
    vr (slc f) i y (t * h) = (DeterminantTwist₂.cx (rho m i) t)⁻¹ *
      ((dlt (Function.update y i h))⁻¹ * f (emb i t * adelicBlockDiagonal₂ (Function.update y i h))) := by
  rw [vr_slc_apply, leviEmbedding_update_mul_left, modulus_update_mul_left, mul_inv, mul_assoc]
theorem absDetPow_inv (x : ℝ) {n : ℕ} (g : GK K n) : (DeterminantTwist₂.cx x g)⁻¹ = DeterminantTwist₂.cx (-x) g :=
  inv_eq_of_mul_eq_one_left (DeterminantTwist₂.absDetPow_neg_mul_self x g)
theorem vr_slc_eq_smul_mulFn_pullback (f : Fa K (∑ l, m l)) (i : Fin r) (y : AdelicLevi K m) :
    vr (slc f) i y = (dlt (Function.update y i 1))⁻¹ •
      mulFn (DeterminantTwist₂.cx (-rho m i)) (fun h => f (adelicBlockDiagonal₂ (Function.update y i 1) * emb i h)) := by
  funext h
  show _ = (dlt (Function.update y i 1))⁻¹ * (DeterminantTwist₂.cx (-rho m i) h * f _)
  have := leviEmbedding_update_mul_right y i 1 h
  have d := modulus_update_mul_right y i 1 h
  rw [one_mul] at this d
  rw [vr_slc_apply, this, d, mul_inv, absDetPow_inv]
  ring
end emb
end AutomorphicRepComparison.V.BlockSlices
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.BlockSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (rho prods HasLeviBlocks)
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc leviBlockDiagonalHom dlt)
open RankinSelbergTheory.A1 (localChart_matrixRealisation)
section blk
variable {r : ℕ} {m : Fin r → ℕ}
def bM {A : Type} [CommRing A] (X : ∀ l, Matrix (Fin (m l)) (Fin (m l)) A) : Matrix (Fin (∑ l, m l)) (Fin (∑ l, m l)) A :=
  (blockDiagonal' X).submatrix finSigmaFinEquiv.symm finSigmaFinEquiv.symm
theorem leviMatrix_val₃ {A : Type} [CommRing A] (y : ∀ l, GL (Fin (m l)) A) : (leviBlockDiagonalHom y).val = bM fun l => (y l).val := rfl
theorem blockMatrix_add {A : Type} [CommRing A] (X Y : ∀ l, Matrix (Fin (m l)) (Fin (m l)) A) : bM (X + Y) = bM X + bM Y := by
  simp only [bM, blockDiagonal'_add]; rfl
theorem blockMatrix_smul {A : Type} [CommRing A] [Module ℝ A] (c : ℝ) (X : ∀ l, Matrix (Fin (m l)) (Fin (m l)) A) :
    bM (c • X) = c • bM X := by
  simp only [bM, blockDiagonal'_smul]; rfl
def bS {A : Type} [CommRing A] [Module ℝ A] [IsScalarTower ℝ A A] (i : Fin r) : Matrix (Fin (m i)) (Fin (m i)) A →ₗ[ℝ] Matrix (Fin (∑ l, m l)) (Fin (∑ l, m l)) A where
  toFun X := bM (Pi.single i X : ∀ l, Matrix (Fin (m l)) (Fin (m l)) A)
  map_add' X Y := by rw [← blockMatrix_add, ← Pi.single_add]
  map_smul' c X := by rw [RingHom.id_apply, ← blockMatrix_smul, ← Pi.single_smul]
theorem bS_eq_bM_single {A : Type} [CommRing A] [Module ℝ A] [IsScalarTower ℝ A A] (i : Fin r) (X : Matrix (Fin (m i)) (Fin (m i)) A) :
    bS i X = bM (Pi.single i X : ∀ l, Matrix (Fin (m l)) (Fin (m l)) A) := rfl
def bC {A : Type} [CommRing A] (i : Fin r) : Matrix (Fin (∑ l, m l)) (Fin (∑ l, m l)) A :=
  bM (Function.update 1 i 0 : ∀ l, Matrix (Fin (m l)) (Fin (m l)) A)
end blk
section emb
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem emb_snd (i : Fin r) (h : ArchimedeanGL₃ K (m i)) : (emb (m := m) i ((h, 1) : GK K (m i))).2 = 1 := by
  have e : (fun l => ((Pi.mulSingle i ((h, 1) : GK K (m i)) : AdelicLevi K m) l).2) = 1 := funext fun l => by
    by_cases e : l = i
    · subst e; simp
    · simp [Pi.mulSingle_eq_of_ne e]
  show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i ((h, 1) : GK K (m i)) : AdelicLevi K m) l).2) = 1
  rw [e, map_one]
theorem emb_fst (i : Fin r) (u : GF K (m i)) : (emb (m := m) i ((1, u) : GK K (m i))).1 = 1 := by
  have e1 : ∀ w, (fun l => ((Pi.mulSingle i ((1, u) : GK K (m i)) : AdelicLevi K m) l).1.1 w) = 1 := fun w => funext fun l => by
    by_cases e : l = i
    · subst e; simp
    · simp [Pi.mulSingle_eq_of_ne e]
  have e2 : ∀ w, (fun l => ((Pi.mulSingle i ((1, u) : GK K (m i)) : AdelicLevi K m) l).1.2 w) = 1 := fun w => funext fun l => by
    by_cases e : l = i
    · subst e; simp
    · simp [Pi.mulSingle_eq_of_ne e]
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i ((1, u) : GK K (m i)) : AdelicLevi K m) l).1.1 w) = 1
    rw [e1, map_one]
  · show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i ((1, u) : GK K (m i)) : AdelicLevi K m) l).1.2 w) = 1
    rw [e2, map_one]
def eI (i : Fin r) : ArchimedeanGL₃ K (m i) →* ArchimedeanGL₃ K (∑ l, m l) := MonoidHom.mk' (fun h => (emb (m := m) i ((h, 1) : GK K (m i))).1) fun a b => by
  have e : ((a * b, 1) : GK K (m i)) = (a, 1) * (b, 1) := Prod.ext rfl (mul_one 1).symm
  simp only [e, emb_mul, Prod.fst_mul]
def eF (i : Fin r) : GF K (m i) →* GF K (∑ l, m l) := MonoidHom.mk' (fun u => (emb (m := m) i ((1, u) : GK K (m i))).2) fun a b => by
  have e : ((1, a * b) : GK K (m i)) = (1, a) * (1, b) := by rw [Prod.mk_mul_mk, mul_one]
  simp only [e, emb_mul, Prod.snd_mul]
theorem blockEmbedding_archimedean (i : Fin r) (h : ArchimedeanGL₃ K (m i)) : emb (m := m) i ((h, 1) : GK K (m i)) = (eI i h, 1) :=
  Prod.ext rfl (emb_snd i h)
theorem blockEmbedding_finite (i : Fin r) (u : GF K (m i)) : emb (m := m) i ((1, u) : GK K (m i)) = (1, eF i u) :=
  Prod.ext (emb_fst i u) rfl
theorem continuous_eF (i : Fin r) : Continuous (eF (K := K) (m := m) i) :=
  continuous_snd.comp ((emb_cont i).comp (continuous_const.prodMk continuous_id))
def BlockEmbeddingLinear (i : Fin r) : ArchimedeanMatrixAlgebra₂ K (m i) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K (∑ l, m l) where
  toFun M := (fun w => bS i (M.1 w), fun w => bS i (M.2 w))
  map_add' M N := Prod.ext (funext fun w => map_add (bS i) _ _) (funext fun w => map_add (bS i) _ _)
  map_smul' c M := Prod.ext (funext fun w => map_smul (bS i) c _) (funext fun w => map_smul (bS i) c _)
def C0 (i : Fin r) : ArchimedeanMatrixAlgebra₂ K (∑ l, m l) := (fun _ => bC i, fun _ => bC i)
theorem rI_eI_eq (i : Fin r) (h : ArchimedeanGL₃ K (m i)) : rI (eI (m := m) i h) = C0 i + BlockEmbeddingLinear i (rI h) := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show (leviBlockDiagonalHom (fun l => ((Pi.mulSingle i ((h, 1) : GK K (m i)) : AdelicLevi K m) l).1.1 w)).val = bC i + bS i (h.1 w).val
    rw [bC, bS_eq_bM_single, ← blockMatrix_add, leviMatrix_val₃]
    congr 1
    funext l
    by_cases e : l = i
    · subst e; simp
    · simp [Pi.mulSingle_eq_of_ne e, e]
  · show (leviBlockDiagonalHom (fun l => ((Pi.mulSingle i ((h, 1) : GK K (m i)) : AdelicLevi K m) l).1.2 w)).val = bC i + bS i (h.2 w).val
    rw [bC, bS_eq_bM_single, ← blockMatrix_add, leviMatrix_val₃]
    congr 1
    funext l
    by_cases e : l = i
    · subst e; simp
    · simp [Pi.mulSingle_eq_of_ne e, e]
theorem smooth_comp_blockEmbedding {f : Fa K (∑ l, m l)} (hs : RankinSelbergTheory.Sm f) (i : Fin r) : RankinSelbergTheory.Sm (fun h => f (emb i h)) := fun g => by
  have cd : ContDiff ℝ ∞ (fun M : ArchimedeanMatrixAlgebra₂ K (m i) => C0 i + (BlockEmbeddingLinear (K := K) (m := m) i).toContinuousLinearMap M) :=
    contDiff_const.add (ContinuousLinearMap.contDiff _)
  have mp : Set.MapsTo (fun M : ArchimedeanMatrixAlgebra₂ K (m i) => C0 i + (BlockEmbeddingLinear (K := K) (m := m) i).toContinuousLinearMap M)
      (Set.range rI) (Set.range rI) := by
    rintro _ ⟨h, rfl⟩
    exact ⟨eI i h, rI_eI_eq i h⟩
  refine ((hs (emb i g)).comp cd.contDiffOn mp).congr ?_
  rintro _ ⟨h, rfl⟩
  have e : C0 i + (BlockEmbeddingLinear (K := K) (m := m) i).toContinuousLinearMap (rI h) = rI (eI (m := m) i h) := (rI_eI_eq i h).symm
  simp only [Function.comp_apply]
  rw [e, localChart_matrixRealisation, localChart_matrixRealisation, emb_mul, blockEmbedding_archimedean]
theorem fin_emb {f : Fa K (∑ l, m l)} (hf : Fin' f) (i : Fin r) : Fin' (fun h => f (emb i h)) := by
  refine ⟨smooth_comp_blockEmbedding hf.sm i, ?_, ?_⟩
  · obtain ⟨U, hU, hx⟩ := hf.lev
    refine ⟨U.comap (eF i), hU.preimage (continuous_eF i), fun u hu g => ?_⟩
    show f (emb i (g * (1, u))) = f (emb i g)
    rw [emb_mul, blockEmbedding_finite]
    exact hx _ hu _
  · obtain ⟨-, -, c3, -⟩ := InducedModule.finC K (∑ l, m l)
    have fd : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (StandardMaximalCompactAdelic K (∑ l, m l) : Set _))) := (c3 f hf).2.1
    let T : Fa K (∑ l, m l) →ₗ[ℂ] Fa K (m i) := LinearMap.funLeft ℂ ℂ (emb i)
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k f) '' (StandardMaximalCompactAdelic K (∑ l, m l) : Set _))).map T)
      (Submodule.span_le.2 ?_)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨rt (emb i (k, 1)) f, Submodule.subset_span ⟨_, blockEmbedding_mem_maximalCompact i (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨hk, one_mem _⟩), rfl⟩, funext fun g => ?_⟩
    show f (emb i g * emb i (k, 1)) = f (emb i (g * (k, 1)))
    rw [emb_mul]
theorem ht_emb (i : Fin r) : ∃ A : ℝ, 1 ≤ A ∧ ∀ h : ArchimedeanGL₃ K (m i), ArchimedeanWhittakerTheory.ht (eI (m := m) i h) ≤ A * ArchimedeanWhittakerTheory.ht h := by
  obtain ⟨B, b1, hB⟩ := (ContinuousLinearMap.isBoundedLinearMap (BlockEmbeddingLinear (K := K) (m := m) i).toContinuousLinearMap).bound
  set c := ‖(C0 i : ArchimedeanMatrixAlgebra₂ K (∑ l, m l))‖ with hc
  have b0 : 0 ≤ B := b1.le
  have c0 : 0 ≤ c := norm_nonneg _
  have key : ∀ h : ArchimedeanGL₃ K (m i), ‖rI (eI (m := m) i h)‖ ≤ c + B * ‖rI h‖ := fun h => by
    rw [rI_eI_eq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact hB (rI h)
  refine ⟨1 + 2 * c + B, by linarith, fun h => ?_⟩
  have k1 := key h
  have k2 := key h⁻¹
  rw [map_inv] at k2
  have x0 : 0 ≤ ‖rI h‖ := norm_nonneg _
  have y0 : 0 ≤ ‖rI h⁻¹‖ := norm_nonneg _
  show 1 + ‖rI (eI (m := m) i h)‖ + ‖rI (eI (m := m) i h)⁻¹‖ ≤ (1 + 2 * c + B) * (1 + ‖rI h‖ + ‖rI h⁻¹‖)
  nlinarith [mul_nonneg c0 x0, mul_nonneg c0 y0]
theorem mod_emb {f : Fa K (∑ l, m l)} (hf : Mod f) (a : GK K (∑ l, m l)) (i : Fin r) :
    Mod (fun h => f (a * emb i h)) := fun g => by
  obtain ⟨C, N, hC⟩ := hf (a * emb i g)
  obtain ⟨A, A1, hA⟩ := ht_emb (K := K) (m := m) i
  refine ⟨|C| * A ^ N, N, fun h => ?_⟩
  have h0 : 0 ≤ ArchimedeanWhittakerTheory.ht (eI (m := m) i h) := zero_le_one.trans (DeterminantTwist₂.ht_one _)
  calc ‖f (a * emb i (g * (h, 1)))‖ = ‖f (a * emb i g * (eI i h, 1))‖ := by rw [emb_mul, blockEmbedding_archimedean, mul_assoc]
    _ ≤ C * ArchimedeanWhittakerTheory.ht (eI (m := m) i h) ^ N := hC _
    _ ≤ |C| * (A * ArchimedeanWhittakerTheory.ht h) ^ N := mul_le_mul (le_abs_self C) (pow_le_pow_left₀ h0 (hA h) N) (pow_nonneg h0 N) (abs_nonneg C)
    _ = _ := by rw [mul_pow, mul_assoc]
end emb
end AutomorphicRepComparison.V.BlockSlices
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.BlockSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (rho prods HasLeviBlocks)
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc leviBlockDiagonalHom dlt)
section fin
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem finiteVector_mulFn_absDetPow (x : ℝ) {φ : Fa K n} (h : Fin' φ) : Fin' (mulFn (DeterminantTwist₂.cx x) φ) :=
  ⟨DeterminantTwist₂.sm_mulFn_cx x h.sm, DeterminantTwist₂.exists_open_fix_mulFn_absDetPow x h.lev, DeterminantTwist₂.finiteUnder_mulFn_absDetPow x (by rintro _ ⟨k, hk, rfl⟩; exact DeterminantTwist₂.cx_eq_one_of_mem_KI x hk) h.kf⟩
theorem fin_smul (c : ℂ) {φ : Fa K n} (h : Fin' φ) : Fin' (c • φ) := by
  obtain ⟨c1, c2, -⟩ := InducedModule.finC K n
  exact (c1 _ _ (c2 c) h).2
theorem mod_smul (c : ℂ) {φ : Fa K n} (h : Mod φ) : Mod (c • φ) := fun g => by
  obtain ⟨C, N, hC⟩ := h g
  refine ⟨‖c‖ * C, N, fun y => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
theorem mod_add {φ ψ : Fa K n} (h : Mod φ) (h' : Mod ψ) : Mod (φ + ψ) := fun g => by
  obtain ⟨C, N, hC⟩ := h g
  obtain ⟨D, M, hD⟩ := h' g
  refine ⟨|C| + |D|, N + M, fun y => ?_⟩
  have t1 : 1 ≤ ArchimedeanWhittakerTheory.ht y := DeterminantTwist₂.ht_one y
  have a : ArchimedeanWhittakerTheory.ht y ^ N ≤ ArchimedeanWhittakerTheory.ht y ^ (N + M) := pow_le_pow_right₀ t1 (by omega)
  have b : ArchimedeanWhittakerTheory.ht y ^ M ≤ ArchimedeanWhittakerTheory.ht y ^ (N + M) := pow_le_pow_right₀ t1 (by omega)
  have p : 0 ≤ ArchimedeanWhittakerTheory.ht y ^ N := pow_nonneg (by linarith) _
  have q : 0 ≤ ArchimedeanWhittakerTheory.ht y ^ M := pow_nonneg (by linarith) _
  calc ‖(φ + ψ) (g * (y, 1))‖ ≤ ‖φ (g * (y, 1))‖ + ‖ψ (g * (y, 1))‖ := norm_add_le _ _
    _ ≤ C * ArchimedeanWhittakerTheory.ht y ^ N + D * ArchimedeanWhittakerTheory.ht y ^ M := add_le_add (hC y) (hD y)
    _ ≤ |C| * ArchimedeanWhittakerTheory.ht y ^ (N + M) + |D| * ArchimedeanWhittakerTheory.ht y ^ (N + M) := add_le_add
      (mul_le_mul (le_abs_self C) a p (abs_nonneg C)) (mul_le_mul (le_abs_self D) b q (abs_nonneg D))
    _ = _ := by ring
theorem pre_smul (c : ℂ) {φ : Fa K n} (h : Pre φ) : Pre (c • φ) :=
  { toFin' := fin_smul c h.toFin'
    inv := fun γ g => by simp only [Pi.smul_apply, h.inv]
    mod := mod_smul c h.mod }
theorem pre_add {φ ψ : Fa K n} (h : Pre φ) (h' : Pre ψ) : Pre (φ + ψ) :=
  { toFin' := ((InducedModule.finC K n).1 _ _ h.toFin' h'.toFin').1
    inv := fun γ g => by simp only [Pi.add_apply, h.inv, h'.inv]
    mod := mod_add h.mod h'.mod }
theorem pre_zero : Pre (0 : Fa K n) :=
  { toFin' := (InducedModule.finC K n).2.1 0
    inv := fun γ g => rfl
    mod := fun g => ⟨0, 0, fun y => by simp⟩ }
end fin
section slice
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem finite_block_slice {f : Fa K (∑ l, m l)} (hf : Fin' f) (i : Fin r) (y : AdelicLevi K m) : Fin' (vr (slc f) i y) := by
  obtain ⟨-, -, c3, -⟩ := InducedModule.finC K (∑ l, m l)
  rw [vr_slc_eq_smul_mulFn_pullback]
  exact fin_smul _ (finiteVector_mulFn_absDetPow _ (fin_emb ((c3 f hf).2.2.1 _) i))
theorem emb_rat (i : Fin r) (γ : GL (Fin (m i)) K) :
    emb (m := m) i (rationalToAdelicGL₄ K _ γ) = adelicBlockDiagonal₂ fun l => rationalToAdelicGL₄ K _ ((Pi.mulSingle i γ : ∀ l, GL (Fin (m l)) K) l) := by
  rw [emb]
  congr 1
  funext l
  by_cases e : l = i
  · subst e; simp
  · simp [Pi.mulSingle_eq_of_ne e]
theorem blockSlice_precondition {f : Fa K (∑ l, m l)} (hf : Fin' f) (hm : Mod f) (hi : IsLeviRationalInvariant₂ f) (i : Fin r) (y : AdelicLevi K m) :
    Pre (vr (slc f) i y) :=
  { toFin' := finite_block_slice hf i y
    inv := fun γ g => by
      rw [vr_slc_apply_mul_left, DeterminantTwist₂.cx_ratG_eq_one, inv_one, one_mul, emb_rat, hi, vr_slc_apply]
    mod := by
      rw [vr_slc_eq_smul_mulFn_pullback]
      exact mod_smul _ (DeterminantTwist₂.moderate_mulFn_absDetPow _ (mod_emb hm _ i)) }
def vT (i : Fin r) : Fa K (∑ l, m l) →ₗ[ℂ] (AdelicLevi K m → Fa K (m i)) where
  toFun φ := vr (slc φ) i
  map_add' a b := funext fun y => funext fun h => by
    show slc (a + b) _ = slc a _ + slc b _
    rw [map_add]; rfl
  map_smul' c a := funext fun y => funext fun h => by
    show slc (c • a) _ = c * slc a _
    rw [map_smul]; rfl
theorem isCompactFiniteFamily_blockSlice {f : Fa K (∑ l, m l)} (hf : Fin' f) (i : Fin r) : IsCompactFiniteFamily (vr (slc f) i) := by
  obtain ⟨-, -, c3, -⟩ := InducedModule.finC K (∑ l, m l)
  have fd : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' (StandardMaximalCompactAdelic K (∑ l, m l) : Set _))) := (c3 f hf).2.1
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k f) '' (StandardMaximalCompactAdelic K (∑ l, m l) : Set _))).map (vT i))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨rt (emb i k) f, Submodule.subset_span ⟨_, blockEmbedding_mem_maximalCompact i hk, rfl⟩, funext fun y => ?_⟩
  show vr (slc (rt (emb i k) f)) i y = rt k (vr (slc f) i y)
  rw [rightTranslate_inVariable_slice, DeterminantTwist₂.cx_eq_one_of_mem_KA _ hk, inv_one, one_smul]
end slice
end AutomorphicRepComparison.V.BlockSlices
namespace AutomorphicRepComparison.V
theorem slF : SlF := fun K _ _ r m hm f i hf =>
  ⟨fun y => BlockSlices.finite_block_slice hf i y, BlockSlices.isCompactFiniteFamily_blockSlice hf i, fun a b y => BlockSlices.blockSlice_precondition hf a b i y⟩
end AutomorphicRepComparison.V
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.BlockSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (rho prods HasLeviBlocks)
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc leviBlockDiagonalHom dlt)
section blk
variable {r : ℕ} {m : Fin r → ℕ}
theorem bM_map_smul {A : Type} [CommRing A] (c : A) (X : ∀ l, Matrix (Fin (m l)) (Fin (m l)) A) :
    bM (c • X) = c • bM X := by
  simp only [bM, blockDiagonal'_smul]; rfl
theorem exp_blockDiagonal₂ {𝕜 : Type} [RCLike 𝕜] (v : ∀ l, Matrix (Fin (m l)) (Fin (m l)) 𝕜) :
    NormedSpace.exp (bM v) = bM fun l => NormedSpace.exp (v l) := by
  have : CompleteSpace (Matrix ((l : Fin r) × Fin (m l)) ((l : Fin r) × Fin (m l)) 𝕜) := FiniteDimensional.complete 𝕜 _
  have : CompleteSpace (Matrix (Fin (∑ l, m l)) (Fin (∑ l, m l)) 𝕜) := FiniteDimensional.complete 𝕜 _
  have : ∀ l, CompleteSpace (Matrix (Fin (m l)) (Fin (m l)) 𝕜) := fun l => FiniteDimensional.complete 𝕜 _
  let f := Matrix.reindexAlgEquiv 𝕜 𝕜 (finSigmaFinEquiv (n := m))
  have c : Continuous f := continuous_id.matrix_submatrix _ _
  have := NormedSpace.map_exp f c (blockDiagonal' v)
  rw [Matrix.exp_blockDiagonal'] at this
  refine this.symm.trans ?_
  show bM _ = _
  congr 1
  funext l
  exact Pi.coe_exp v l
theorem leviMatrix_mulSingle_exp {𝕜 : Type} [RCLike 𝕜] (i : Fin r) (X : Matrix (Fin (m i)) (Fin (m i)) 𝕜) (t : ℝ) :
    leviBlockDiagonalHom (Pi.mulSingle i (matrixExpGL X t) : ∀ l, GL (Fin (m l)) 𝕜) = matrixExpGL (bS i X) t := by
  refine Units.ext ?_
  rw [leviMatrix_val₃, AutomorphicRepresentationsGL.Loc.expG_val, bS_eq_bM_single, ← bM_map_smul, ← Pi.single_smul, exp_blockDiagonal₂]
  congr 1
  funext l
  by_cases e : l = i
  · subst e; simp [AutomorphicRepresentationsGL.Loc.expG_val]
  · simp [Pi.mulSingle_eq_of_ne e, Pi.single_eq_of_ne e, NormedSpace.exp_zero]
end blk
section emb
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem blockEmbedding_realPlace (i : Fin r) (w : RP K) (g : GL (Fin (m i)) ℝ) :
    emb (m := m) i (jR w g) = jR w (leviBlockDiagonalHom (Pi.mulSingle i g : ∀ l, GL (Fin (m l)) ℝ)) := by
  have s1 : ∀ w', (fun l => ((Pi.mulSingle i (jR w g) : AdelicLevi K m) l).1.1 w') =
      (Pi.mulSingle i ((Pi.mulSingle w g : RP K → GL (Fin (m i)) ℝ) w') : ∀ l, GL (Fin (m l)) ℝ) := fun w' => funext fun l => by
    by_cases e : l = i
    · subst e; simp [jR]
    · simp [Pi.mulSingle_eq_of_ne e]
  have s2 : ∀ w', (fun l => ((Pi.mulSingle i (jR w g) : AdelicLevi K m) l).1.2 w') = 1 := fun w' => funext fun l => by
    by_cases e : l = i
    · subst e; simp [jR]
    · simp [Pi.mulSingle_eq_of_ne e]
  have s3 : (fun l => ((Pi.mulSingle i (jR w g) : AdelicLevi K m) l).2) = 1 := funext fun l => by
    by_cases e : l = i
    · subst e; simp [jR]
    · simp [Pi.mulSingle_eq_of_ne e]
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) ?_
  · show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i (jR w g) : AdelicLevi K m) l).1.1 w') = _
    rw [s1]
    by_cases e : w' = w
    · subst e; simp [jR]
    · simp [jR, Pi.mulSingle_eq_of_ne e]
  · show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i (jR w g) : AdelicLevi K m) l).1.2 w') = _
    rw [s2, map_one]; simp [jR]
  · show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i (jR w g) : AdelicLevi K m) l).2) = _
    rw [s3, map_one]; simp [jR]
theorem blockEmbedding_complexPlace (i : Fin r) (w : CP K) (g : GL (Fin (m i)) ℂ) :
    emb (m := m) i (jC w g) = jC w (leviBlockDiagonalHom (Pi.mulSingle i g : ∀ l, GL (Fin (m l)) ℂ)) := by
  have s1 : ∀ w', (fun l => ((Pi.mulSingle i (jC w g) : AdelicLevi K m) l).1.2 w') =
      (Pi.mulSingle i ((Pi.mulSingle w g : CP K → GL (Fin (m i)) ℂ) w') : ∀ l, GL (Fin (m l)) ℂ) := fun w' => funext fun l => by
    by_cases e : l = i
    · subst e; simp [jC]
    · simp [Pi.mulSingle_eq_of_ne e]
  have s2 : ∀ w', (fun l => ((Pi.mulSingle i (jC w g) : AdelicLevi K m) l).1.1 w') = 1 := fun w' => funext fun l => by
    by_cases e : l = i
    · subst e; simp [jC]
    · simp [Pi.mulSingle_eq_of_ne e]
  have s3 : (fun l => ((Pi.mulSingle i (jC w g) : AdelicLevi K m) l).2) = 1 := funext fun l => by
    by_cases e : l = i
    · subst e; simp [jC]
    · simp [Pi.mulSingle_eq_of_ne e]
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) ?_
  · show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i (jC w g) : AdelicLevi K m) l).1.1 w') = _
    rw [s2, map_one]; simp [jC]
  · show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i (jC w g) : AdelicLevi K m) l).1.2 w') = _
    rw [s1]
    by_cases e : w' = w
    · subst e; simp [jC]
    · simp [jC, Pi.mulSingle_eq_of_ne e]
  · show leviBlockDiagonalHom (fun l => ((Pi.mulSingle i (jC w g) : AdelicLevi K m) l).2) = _
    rw [s3, map_one]; simp [jC]
theorem lieDeriv_block_slice {𝕜 : Type} [RCLike 𝕜] {i : Fin r} {j : GLFin (m i) 𝕜 →* GK K (m i)} {j' : GLFin (∑ l, m l) 𝕜 →* GK K (∑ l, m l)}
    (hj : InducedModule.Stab.IsLinearOneParameterFlow j) (hj' : InducedModule.Stab.IsLinearOneParameterFlow j') (e : ∀ g, emb i (j g) = j' (leviBlockDiagonalHom (Pi.mulSingle i g : ∀ l, GL (Fin (m l)) 𝕜)))
    {f : Fa K (∑ l, m l)} (hf : RankinSelbergTheory.Sm f) (y : AdelicLevi K m) (X : SquareMatrix₇ (m i) 𝕜) :
    lieDerivativeAlong j X (vr (slc f) i y) = lieDerivativeAlong j X (DeterminantTwist₂.cx (-rho m i)) 1 • vr (slc f) i y + vr (slc (lieDerivativeAlong j' (bS i X) f)) i y := by
  funext h
  have d1 := InducedModule.Stab.hd hj (DeterminantTwist₂.sm_cx_holds (K := K) (n := m i) (-rho m i)) X 1
  have d2 := InducedModule.Stab.hd hj' hf (bS i X) (adelicBlockDiagonal₂ (Function.update y i h))
  have key : (fun t : ℝ => vr (slc f) i y (h * j (matrixExpGL X t))) = fun t : ℝ => (dlt (Function.update y i h))⁻¹ *
      (DeterminantTwist₂.cx (-rho m i) (1 * j (matrixExpGL X t)) * f (adelicBlockDiagonal₂ (Function.update y i h) * j' (matrixExpGL (bS i X) t))) := funext fun t => by
    rw [vr_slc_apply, leviEmbedding_update_mul_right, modulus_update_mul_right, e, leviMatrix_mulSingle_exp, mul_inv, one_mul, absDetPow_inv, mul_assoc]
  have d3 := (d1.mul d2).const_mul (dlt (Function.update y i h))⁻¹
  show deriv (fun t : ℝ => vr (slc f) i y (h * j (matrixExpGL X t))) 0 = _
  rw [key]
  refine Eq.trans d3.deriv ?_
  simp only [AutomorphicRepresentationsGL.Loc.expG_zero, map_one, mul_one, InducedModule.Stab.cx_apply_one]
  show _ = lieDerivativeAlong j X (DeterminantTwist₂.cx (-rho m i)) 1 * vr (slc f) i y h + vr (slc (lieDerivativeAlong j' (bS i X) f)) i y h
  rw [vr_slc_apply, vr_slc_apply]
  ring
end emb
end AutomorphicRepComparison.V.BlockSlices
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.BlockSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (rho prods HasLeviBlocks)
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc leviBlockDiagonalHom dlt)
open ScalarSubquotient (Line)
section csp
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem csp_zero_function : IsCuspidalFunction (0 : Fa K n) := fun g U hU ν E hq b => by
  have e : ∀ y : G1 K (Fin n), res1 (rt g (0 : Fa K n)) y = 0 := fun y => rfl
  simp only [e, integral_zero]
theorem isCuspidalFunction_smul₂ (c : ℂ) {φ : Fa K n} (h : IsCuspidalFunction φ) : IsCuspidalFunction (c • φ) := fun g U hU ν E hq b => by
  have e : ∀ y : G1 K (Fin n), res1 (rt g (c • φ)) y = c * res1 (rt g φ) y := fun y => rfl
  simp only [e]
  rw [integral_const_mul, h g U hU ν E hq b, mul_zero]
theorem isCuspidalFunction_add₂ {φ ψ : Fa K n} (cφ : Continuous φ) (cψ : Continuous ψ) (h : IsCuspidalFunction φ) (h' : IsCuspidalFunction ψ) : IsCuspidalFunction (φ + ψ) :=
  fun g U hU ν E hq b => by
  have e : ∀ y : G1 K (Fin n), res1 (rt g (φ + ψ)) y = res1 (rt g φ) y + res1 (rt g ψ) y := fun y => rfl
  obtain ⟨hν, -, -, Q, Qc, hE⟩ := id hq
  have ii : ∀ {θ : Fa K n}, Continuous θ → IntegrableOn (fun u : U => res1 (rt g θ) (u.1 * b)) E ν := fun {θ} c => by
    have c1 : Continuous fun u : U => res1 (rt g θ) (u.1 * b) := by
      show Continuous fun u : U => θ ((u.1 * b).1 * g)
      exact c.comp (((continuous_subtype_val.comp (continuous_subtype_val.mul continuous_const))).mul continuous_const)
    exact (c1.continuousOn.integrableOn_compact Qc).mono_set hE
  simp only [e]
  rw [integral_add (ii cφ) (ii cψ), h g U hU ν E hq b, h' g U hU ν E hq b, add_zero]
end csp
section main
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {V : Submodule ℂ (Fa K (∑ l, m l))}
theorem isCuspidalFunction_of_mem_sliceSpan (A : ∀ f ∈ V, IsLeviCuspidalForm f) (i : Fin r) : ∀ φ ∈ slS V i, Pre φ ∧ IsCuspidalFunction φ := by
  intro φ h
  induction h using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨f, hf, y, rfl⟩ := h
    have a := A f hf
    refine ⟨blockSlice_precondition a.fn a.md a.mi i y, ?_⟩
    have c := a.cs 1 i y
    rwa [InducedModule.Stab.rt_one_adelic] at c
  | zero => exact ⟨pre_zero, csp_zero_function⟩
  | add a b _ _ ha hb =>
    exact ⟨pre_add ha.1 hb.1, isCuspidalFunction_add₂ (Cen.fin_cont ha.1.toFin') (Cen.fin_cont hb.1.toFin') ha.2 hb.2⟩
  | smul c a _ ha => exact ⟨pre_smul c ha.1, isCuspidalFunction_smul₂ c ha.2⟩
theorem slice_mem_sliceSpan {f : Fa K (∑ l, m l)} (hf : f ∈ V) (i : Fin r) (y : AdelicLevi K m) : vr (slc f) i y ∈ slS V i :=
  Submodule.subset_span ⟨f, hf, y, rfl⟩
theorem lieDeriv_real_slice_mem_sliceSpan (S : IsAdelicLieCompactSubmodule V) (A : ∀ f ∈ V, IsLeviCuspidalForm f) (i : Fin r) (w : RP K) (X : SquareMatrix₇ (m i) ℝ) {f} (hf : f ∈ V) (y : AdelicLevi K m) :
    lieDerivativeAlong (jR w) X (vr (slc f) i y) ∈ slS V i := by
  rw [lieDeriv_block_slice (j' := jR w) (InducedModule.Stab.isLinearOneParameterFlow_real w) (InducedModule.Stab.isLinearOneParameterFlow_real w) (blockEmbedding_realPlace i w) (A f hf).fn.sm]
  exact add_mem (Submodule.smul_mem _ _ (slice_mem_sliceSpan hf i y)) (slice_mem_sliceSpan ((S f hf).1.1 w _) i y)
theorem lieDeriv_complex_slice_mem_sliceSpan (S : IsAdelicLieCompactSubmodule V) (A : ∀ f ∈ V, IsLeviCuspidalForm f) (i : Fin r) (w : CP K) (X : SquareMatrix₇ (m i) ℂ) {f} (hf : f ∈ V) (y : AdelicLevi K m) :
    lieDerivativeAlong (jC w) X (vr (slc f) i y) ∈ slS V i := by
  rw [lieDeriv_block_slice (j' := jC w) (InducedModule.Stab.isLinearOneParameterFlow_complex w) (InducedModule.Stab.isLinearOneParameterFlow_complex w) (blockEmbedding_complexPlace i w) (A f hf).fn.sm]
  exact add_mem (Submodule.smul_mem _ _ (slice_mem_sliceSpan hf i y)) (slice_mem_sliceSpan (((S f hf).1.2 w).1 _) i y)
theorem rightTranslate_slice_mem_sliceSpan {i : Fin r} {t : GK K (m i)} {f : Fa K (∑ l, m l)} (hf : rt (emb i t) f ∈ V) (y : AdelicLevi K m) :
    rt t (vr (slc f) i y) ∈ slS V i := by
  rw [rightTranslate_inVariable_slice]
  exact Submodule.smul_mem _ _ (slice_mem_sliceSpan hf i y)
theorem stb_slS_of_stb (S : IsAdelicLieCompactSubmodule V) (A : ∀ f ∈ V, IsLeviCuspidalForm f) (i : Fin r) : IsAdelicLieCompactSubmodule (slS V i) := by
  have Ln : Line (ScalarSubquotient.Ops K (m i)) (slS V i) := ScalarSubquotient.line_ops fun φ h => (isCuspidalFunction_of_mem_sliceSpan A i φ h).1.sm
  have G : ∀ T ∈ ScalarSubquotient.Ops K (m i), ∀ f ∈ V, ∀ y, T (vr (slc f) i y) ∈ slS V i :=
    (ScalarSubquotient.ops_iff fun T => ∀ f ∈ V, ∀ y, T (vr (slc f) i y) ∈ slS V i).2
      ⟨⟨fun w X f hf y => lieDeriv_real_slice_mem_sliceSpan S A i w X hf y, fun w => ⟨fun X f hf y => lieDeriv_complex_slice_mem_sliceSpan S A i w X hf y, fun X f hf y => by
        rw [InducedModule.lieD_comp_cj]; exact lieDeriv_complex_slice_mem_sliceSpan S A i w _ hf y⟩⟩, fun k hk f hf y => rightTranslate_slice_mem_sliceSpan (by
          rw [blockEmbedding_archimedean]
          have := (blockEmbedding_mem_maximalCompact (m := m) i (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨hk, one_mem _⟩ : ((k, 1) : GK K (m i)) ∈ StandardMaximalCompactAdelic K (m i)))
          rw [blockEmbedding_archimedean] at this
          exact (S f hf).2.1 _ (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 this).1) y, fun u f hf y => rightTranslate_slice_mem_sliceSpan (by
          rw [blockEmbedding_finite]; exact (S f hf).2.2 _) y⟩
  refine ScalarSubquotient.isAdelicLieCompactSubmodule_iff_stable.2 fun φ h T hT => ?_
  induction h using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨f, hf, y, rfl⟩ := h
    exact G T hT f hf y
  | zero =>
    have := (Ln T hT).2 0 0
    rw [zero_smul, zero_smul] at this
    rw [this]; exact zero_mem _
  | add a b ha hb ia ib =>
    rw [(Ln T hT).1 a ha b hb]; exact add_mem ia ib
  | smul c a _ ia =>
    rw [(Ln T hT).2]; exact Submodule.smul_mem _ _ ia
theorem emb_sc (i : Fin r) (z : IdeleGroup₃ K) :
    emb (m := m) i (scA z) = adelicBlockDiagonal₂ fun l => (scA ((Pi.mulSingle i z : Fin r → IdeleGroup₃ K) l) : GK K (m l)) := by
  rw [emb]
  congr 1
  funext l
  by_cases e : l = i
  · subst e; simp
  · simp [Pi.mulSingle_eq_of_ne e, adelicScalar_one]
theorem scalar_action_on_sliceSpan (Z : ∀ z, ∃ c : ℂ, ∀ f ∈ V, leviCentreLeftTranslation z f = c • f) (i : Fin r) (z : IdeleGroup₃ K) : Cen.Scal (slS V i) (scA z) := by
  obtain ⟨c, hc⟩ := Z (Pi.mulSingle i z)
  refine ⟨(DeterminantTwist₂.cx (rho m i) (scA z : GK K (m i)))⁻¹ * c, fun φ h => ?_⟩
  induction h using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨f, hf, y, rfl⟩ := h
    funext g
    have e := congrFun (hc f hf) (adelicBlockDiagonal₂ (Function.update y i g))
    have e' : f (emb i (scA z) * adelicBlockDiagonal₂ (Function.update y i g)) = c * f (adelicBlockDiagonal₂ (Function.update y i g)) := by
      rw [emb_sc]; exact e
    show vr (slc f) i y (g * scA z) = (DeterminantTwist₂.cx (rho m i) (scA z : GK K (m i)))⁻¹ * c * vr (slc f) i y g
    rw [← adelicScalar_comm, vr_slc_apply_mul_left, e', vr_slc_apply]
    ring
  | zero => rw [smul_zero]; rfl
  | add a b _ _ ia ib =>
    show rt _ a + rt _ b = _
    rw [ia, ib, smul_add]
  | smul d a _ ia =>
    show d • rt _ a = _
    rw [ia, smul_comm]
end main
end AutomorphicRepComparison.V.BlockSlices
namespace AutomorphicRepComparison.V
theorem slV : SlV := fun _ K _ _ r m _ V S A Z i =>
  ⟨BlockSlices.stb_slS_of_stb S A i, BlockSlices.isCuspidalFunction_of_mem_sliceSpan A i, fun h => ScalarSubquotient.cc_of h (fun φ a => (BlockSlices.isCuspidalFunction_of_mem_sliceSpan A i φ a).1) (BlockSlices.scalar_action_on_sliceSpan Z i)⟩
end AutomorphicRepComparison.V
end
end
