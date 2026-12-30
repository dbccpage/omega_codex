import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Functions
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.CuspModule
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Transport
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.InducedModules
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StableMain
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.TestFunctions
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Irreducible
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StandardModules
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
import Gln.Functoriality.Statements.AutomorphicRepresentations.KFiniteVectors
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Main
import Gln.Functoriality.Statements.AutomorphicForms.Growth.CuspFormsBounded
import Gln.Functoriality.Statements.AutomorphicForms.Growth.UniformModerateGrowth
import Gln.Functoriality.Statements.AutomorphicForms.Growth.SiegelSet
import Gln.Functoriality.Statements.AutomorphicForms.Growth.PeterssonPairing
import Gln.Functoriality.Statements.AutomorphicRepresentations.CompactGroupAction
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.InvariantPairing
import Gln.Functoriality.Statements.AutomorphicRepresentations.SubquotientSatake
import Gln.Functoriality.Statements.AutomorphicRepresentations.ExponentTransport
section
open NumberField IsDedekindDomain Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace Ea
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def pR (w : RP K) : InfiniteAdeleSpace K →+* ℝ := (Pi.evalRingHom (fun _ : RP K => ℝ) w).comp (RingHom.fst _ _)
def complexPlaceProjection₃ (w : CP K) : InfiniteAdeleSpace K →+* ℂ := (Pi.evalRingHom (fun _ : CP K => ℂ) w).comp (RingHom.snd _ _)
def mR : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace K) ≃+* ArchimedeanMatrixAlgebra₂ K n where
  toFun x := (fun w => x.map (pR w), fun w => x.map (complexPlaceProjection₃ w))
  invFun y := of fun a b => (fun w => y.1 w a b, fun w => y.2 w a b)
  left_inv x := Matrix.ext fun a b => Prod.ext (funext fun w => rfl) (funext fun w => rfl)
  right_inv y := Prod.ext (funext fun w => Matrix.ext fun a b => rfl) (funext fun w => Matrix.ext fun a b => rfl)
  map_mul' x y := Prod.ext (funext fun w => Matrix.map_mul) (funext fun w => Matrix.map_mul)
  map_add' x y := Prod.ext (funext fun w => Matrix.ext fun a b => rfl) (funext fun w => Matrix.ext fun a b => rfl)
def cE : GL (Fin n) (InfiniteAdeleSpace K) ≃* ArchimedeanGL₃ K n where
  toFun h := (fun w => GeneralLinearGroup.map (pR w) h, fun w => GeneralLinearGroup.map (complexPlaceProjection₃ w) h)
  invFun y := ⟨mR.symm (rI y), mR.symm (rI y⁻¹),
    by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
    by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]⟩
  left_inv h := Units.ext (Matrix.ext fun a b => Prod.ext (funext fun w => rfl) (funext fun w => rfl))
  right_inv y := Prod.ext (funext fun w => Units.ext (Matrix.ext fun a b => rfl))
    (funext fun w => Units.ext (Matrix.ext fun a b => rfl))
  map_mul' x y := Prod.ext (funext fun w => map_mul _ _ _) (funext fun w => map_mul _ _ _)
def lE : (Fin n → Fin n → InfiniteAdeleSpace K) ≃L[ℝ] ArchimedeanMatrixAlgebra₂ K n where
  toFun x := mR (of x)
  invFun y := mR.symm y
  left_inv x := mR.symm_apply_apply (of x)
  right_inv y := mR.apply_symm_apply y
  map_add' x y := map_add mR (of x) (of y)
  map_smul' r x := Prod.ext (funext fun w => Matrix.ext fun a b => rfl) (funext fun w => Matrix.ext fun a b => rfl)
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun w => continuous_matrix fun a b => ?_)
      (continuous_pi fun w => continuous_matrix fun a b => ?_)
    · show Continuous fun x : Fin n → Fin n → InfiniteAdeleSpace K => (x a b).1 w
      fun_prop
    · show Continuous fun x : Fin n → Fin n → InfiniteAdeleSpace K => (x a b).2 w
      fun_prop
  continuous_invFun := by
    refine continuous_pi fun a => continuous_pi fun b => Continuous.prodMk
      (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)
    · show Continuous fun y : ArchimedeanMatrixAlgebra₂ K n => y.1 w a b
      fun_prop
    · show Continuous fun y : ArchimedeanMatrixAlgebra₂ K n => y.2 w a b
      fun_prop
theorem rI_cE_eq_lE_val (h : GL (Fin n) (InfiniteAdeleSpace K)) : rI (cE h) = lE h.val := rfl
theorem unit_iff (x : Fin n → Fin n → InfiniteAdeleSpace K) : IsUnit (Matrix.of x).det ↔ lE x ∈ Set.range (rI (K := K) (n := n)) := by
  constructor
  · intro h
    have u := (Matrix.isUnit_iff_isUnit_det _).2 h
    obtain ⟨g, hg⟩ := u
    exact ⟨cE g, (rI_cE_eq_lE_val g).trans (congrArg lE (by rw [hg]; rfl))⟩
  · rintro ⟨y, hy⟩
    have t : (cE.symm y).val = of x := by
      have c := rI_cE_eq_lE_val (cE.symm y)
      rw [MulEquiv.apply_symm_apply] at c
      exact lE.injective (c.symm.trans hy)
    rw [← t]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (cE.symm y).isUnit
section nrm
variable {𝕂 : Type} [RCLike 𝕂]
theorem ent_le (A : Matrix (Fin n) (Fin n) 𝕂) (a b : Fin n) : ‖A a b‖ ≤ ‖A‖ := by
  have h : ‖A a b‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact (Finset.single_le_sum (f := fun j => ‖A a j‖₊) (fun _ _ => zero_le) (Finset.mem_univ b)).trans
      (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ a))
  exact_mod_cast h
theorem nrm_le (A : Matrix (Fin n) (Fin n) 𝕂) (B : ℝ) (hB : 0 ≤ B) (h : ∀ a, ∑ b, ‖A a b‖ ≤ B) : ‖A‖ ≤ B := by
  have t : ‖A‖₊ ≤ (⟨B, hB⟩ : NNReal) := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun a _ => ?_
    have := h a
    refine NNReal.coe_le_coe.1 ?_
    push_cast
    exact this
  exact_mod_cast t
end nrm
def sN (x : Fin n → Fin n → InfiniteAdeleSpace K) : ℝ := ∑ a, ∑ b, ‖x a b‖
theorem zero_le_sN (x : Fin n → Fin n → InfiniteAdeleSpace K) : 0 ≤ sN x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem sum_norm_row_le_sN (x : Fin n → Fin n → InfiniteAdeleSpace K) (a : Fin n) : ∑ b, ‖x a b‖ ≤ sN x :=
  Finset.single_le_sum (f := fun a => ∑ b, ‖x a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
theorem lE_le (x : Fin n → Fin n → InfiniteAdeleSpace K) : ‖lE x‖ ≤ sN x := by
  refine max_le ((pi_norm_le_iff_of_nonneg (zero_le_sN x)).2 fun w => nrm_le _ _ (zero_le_sN x) fun a => ?_)
    ((pi_norm_le_iff_of_nonneg (zero_le_sN x)).2 fun w => nrm_le _ _ (zero_le_sN x) fun a => ?_)
  · refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_norm_row_le_sN x a)
    exact (norm_le_pi_norm (x a b).1 w).trans (norm_fst_le _)
  · refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_norm_row_le_sN x a)
    exact (norm_le_pi_norm (x a b).2 w).trans (norm_snd_le _)
theorem ent_lE (x : Fin n → Fin n → InfiniteAdeleSpace K) (a b : Fin n) : ‖x a b‖ ≤ ‖lE x‖ := by
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_)
  · exact (ent_le ((lE x).1 w) a b).trans ((norm_le_pi_norm (lE x).1 w).trans (norm_fst_le _))
  · exact (ent_le ((lE x).2 w) a b).trans ((norm_le_pi_norm (lE x).2 w).trans (norm_snd_le _))
theorem sN_le_mul_norm_lE (x : Fin n → Fin n → InfiniteAdeleSpace K) : sN x ≤ (n * n : ℝ) * ‖lE x‖ := by
  have : sN x ≤ ∑ a : Fin n, ∑ b : Fin n, ‖lE x‖ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ent_lE x a b
  simpa [mul_assoc] using this
theorem ht_equiv : ∃ C : ℝ, 0 < C ∧ ∀ h : GL (Fin n) (InfiniteAdeleSpace K), height h ≤ C * ArchimedeanWhittakerTheory.ht (cE h) ∧ ArchimedeanWhittakerTheory.ht (cE h) ≤ C * height h := by
  refine ⟨n * n + 1, by positivity, fun h => ?_⟩
  have e1 : height h = 1 + sN h.val + sN (h⁻¹).val := by
    simp only [height, sN, Finset.sum_add_distrib, add_assoc]
    congr! 8
  have e2 : ArchimedeanWhittakerTheory.ht (cE h) = 1 + ‖lE h.val‖ + ‖lE (h⁻¹).val‖ := by
    show 1 + ‖rI (cE h)‖ + ‖rI (cE h)⁻¹‖ = _
    rw [← map_inv, rI_cE_eq_lE_val, rI_cE_eq_lE_val]
  have a1 := lE_le (K := K) (n := n) h.val
  have a2 := lE_le (K := K) (n := n) (h⁻¹).val
  have b1 := sN_le_mul_norm_lE (K := K) (n := n) h.val
  have b2 := sN_le_mul_norm_lE (K := K) (n := n) (h⁻¹).val
  have c1 := zero_le_sN (K := K) (n := n) h.val
  have c2 := zero_le_sN (K := K) (n := n) (h⁻¹).val
  have d1 : 0 ≤ ‖lE (K := K) (n := n) h.val‖ := norm_nonneg _
  have d2 : 0 ≤ ‖lE (K := K) (n := n) (h⁻¹).val‖ := norm_nonneg _
  have hn : (0 : ℝ) ≤ n * n := by positivity
  rw [e1, e2]
  constructor <;> nlinarith [mul_nonneg hn d1, mul_nonneg hn d2, mul_nonneg hn c1, mul_nonneg hn c2]
section st
variable {𝕜 : Type} [RCLike 𝕜]
theorem mem_maxCompact_iff {A : Type} [CommRing A] [StarRing A] (k : GL (Fin n) A) : k ∈ UnitaryMatrices n A ↔ k.valᴴ * k.val = 1 := by
  show k.val ∈ unitaryGroup (Fin n) A ↔ _
  rw [mem_unitaryGroup_iff']
  rfl
theorem mem_Kmax_iff_mem_KU (k : GL (Fin n) 𝕜) : k ∈ UnitaryMatrices n 𝕜 ↔ k ∈ UnitaryMaximalCompact 𝕜 (Fin n) := by
  rw [mem_maxCompact_iff, AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact]
end st
theorem mem_Kmax_iff_cE_mem_KI (h : GL (Fin n) (InfiniteAdeleSpace K)) : h ∈ UnitaryMatrices n (InfiniteAdeleSpace K) ↔ cE h ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n := by
  rw [mem_maxCompact_iff]
  have e : cE h ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n ↔ (∀ w, (cE h).1 w ∈ UnitaryMaximalCompact ℝ (Fin n)) ∧ ∀ w, (cE h).2 w ∈ UnitaryMaximalCompact ℂ (Fin n) := by
    simp [LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL, Subgroup.mem_prod, Subgroup.mem_pi]
  rw [e]
  simp only [AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact]
  have m : mR (h.valᴴ * h.val) = (fun w => ((cE h).1 w).valᴴ * ((cE h).1 w).val,
      fun w => ((cE h).2 w).valᴴ * ((cE h).2 w).val) := by
    rw [map_mul]
    have a : ∀ w, (mR h.valᴴ).1 w = ((cE h).1 w).valᴴ := fun w => Matrix.ext fun a b => rfl
    have b : ∀ w, (mR h.valᴴ).2 w = ((cE h).2 w).valᴴ := fun w => Matrix.ext fun a b => rfl
    exact Prod.ext (funext fun w => congrArg (· * ((cE h).1 w).val) (a w))
      (funext fun w => congrArg (· * ((cE h).2 w).val) (b w))
  constructor
  · intro t
    rw [t, map_one] at m
    exact ⟨fun w => (congrFun (congrArg Prod.fst m) w).symm, fun w => (congrFun (congrArg Prod.snd m) w).symm⟩
  · rintro ⟨a, b⟩
    apply mR.injective
    rw [m, map_one]
    exact Prod.ext (funext a) (funext b)
end Ea
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace Ea
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ G Ad Pl IsAdelicModelComparison emb infinitePlaceEmbedding cj evI)
open RamanujanSelberg.AdelicModelIsomorphism (re co sn e_ext e_re e_co map_emb_one map_emb_self jInf_conj real_unique no_real_complex)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {e : G K n ≃ₜ* GK K n}
theorem map_emb_of {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ι : A →ₙ+* B) (f : B →+* C) (p : A →+* C)
    (h : ∀ x, f (ι x) = p x) (g : GL (Fin n) A) : GeneralLinearGroup.map f (emb ι g) = GeneralLinearGroup.map p g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show f ((1 + (g.val - 1).map ι) i j) = p (g.val i j)
  by_cases c : i = j <;> simp [c, h]
theorem e_arch (he : IsAdelicModelComparison e) (h : GL (Fin n) (InfiniteAdeleSpace K)) : e (jArch h) = (cE h, 1) := by
  refine e_ext he _ _ (fun w => ?_) (fun w => ?_) ?_
  · refine map_emb_of _ _ (pR w) (fun x => ?_) h
    exact congrFun (congrArg Prod.fst ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply x)) w
  · refine map_emb_of _ _ (complexPlaceProjection₃ w) (fun x => ?_) h
    exact congrFun (congrArg Prod.snd ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply x)) w
  · exact map_emb_one _ _ (fun x => rfl) h
theorem isE_apply_jAf (he : IsAdelicModelComparison e) (h : GL (Fin n) (FiniteAdeleRingOf K)) : e (finiteAdelicInclusion h) = (1, h) := by
  refine e_ext he _ _ (fun w => ?_) (fun w => ?_) ?_
  · refine (map_emb_one _ _ (fun x => ?_) h).trans rfl
    exact map_zero (ringEquivRealOfIsReal w.2)
  · refine (map_emb_one _ _ (fun x => ?_) h).trans rfl
    exact map_zero (ringEquivComplexOfIsComplex w.2)
  · exact map_emb_self _ _ (fun x => rfl) h
theorem int_iff (h : GL (Fin n) (FiniteAdeleRingOf K)) : (∀ a b v, h.val a b v ∈ v.adicCompletionIntegers K ∧
    (h⁻¹).val a b v ∈ v.adicCompletionIntegers K) ↔ h ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n) := by
  rw [AutomorphicRepresentationsGL.Loc.mem_Kf]
  simp only [SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.IsIntegralMatrix₃]
  constructor
  · intro H v
    exact ⟨fun a b => (SymplecticTransfer.mem_int_iff _).1 (H a b v).1, fun a b => (SymplecticTransfer.mem_int_iff _).1 (H a b v).2⟩
  · intro H a b v
    exact ⟨(SymplecticTransfer.mem_int_iff _).2 ((H v).1 a b), (SymplecticTransfer.mem_int_iff _).2 ((H v).2 a b)⟩
theorem Kad_iff (he : IsAdelicModelComparison e) (g : G K n) : g ∈ (AdelicMaximalCompact : Set (G K n)) ↔ e g ∈ StandardMaximalCompactAdelic K n := by
  rw [LocalHarmonicAnalysis.NumberFieldFlath.mem_KA']
  constructor
  · rintro ⟨k, hk, h, rfl, hh⟩
    have t : e (jArch k * finiteAdelicInclusion h) = (cE k, h) := by
      rw [map_mul, e_arch he, isE_apply_jAf he]
      simp
    rw [t]
    exact ⟨(mem_Kmax_iff_cE_mem_KI k).1 hk, (int_iff h).1 hh⟩
  · rintro ⟨a, b⟩
    refine ⟨cE.symm (e g).1, (mem_Kmax_iff_cE_mem_KI _).2 (by rwa [MulEquiv.apply_symm_apply]), (e g).2, ?_, (int_iff _).2 b⟩
    apply e.injective
    rw [map_mul, e_arch he, isE_apply_jAf he, MulEquiv.apply_symm_apply]
    simp
theorem det_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : GL (Fin n) A) :
    ((GeneralLinearGroup.det (GeneralLinearGroup.map f g) : Bˣ) : B) = f g.val.det :=
  (RingHom.map_det f g.val).symm
theorem abs_iff (he : IsAdelicModelComparison e) (g : G K n) : adelicAbs g.val.det = abI (adelicDet (e g)) := by
  have r1 : ∀ w : RP K, |((adelicDet (e g)).1.1 w : ℝ)| = ‖g.val.det.1 w.1‖ ^ w.1.mult := fun w => by
    show |((GeneralLinearGroup.det ((e g).1.1 w) : ℝˣ) : ℝ)| = _
    rw [(he g).1 w, mult_isReal w, pow_one]
    refine (congrArg abs (det_map _ g)).trans ?_
    exact (isometry_extensionEmbeddingOfIsReal w.2).norm_map_of_map_zero (map_zero _) _
  have r2 : ∀ w : CP K, ‖((adelicDet (e g)).1.2 w : ℂ)‖ ^ 2 = ‖g.val.det.1 w.1‖ ^ w.1.mult := fun w => by
    show ‖((GeneralLinearGroup.det ((e g).1.2 w) : ℂˣ) : ℂ)‖ ^ 2 = _
    rw [(he g).2.1 w, mult_isComplex w]
    refine congrArg (· ^ 2) ((congrArg (fun z : ℂ => ‖z‖) (det_map _ g)).trans ?_)
    exact (isometry_extensionEmbedding w.1).norm_map_of_map_zero (map_zero _) _
  have r3 : ∀ v : Pl K, ‖ev v (adelicDet (e g)).2.val‖ = ‖g.val.det.2 v‖ := fun v => by
    show ‖ev v ((GeneralLinearGroup.det (e g).2 : (FiniteAdeles₄ K)ˣ) : FiniteAdeles₄ K)‖ = _
    rw [(he g).2.2]
    exact congrArg (fun z : FiniteAdeles₄ K => ‖ev v z‖) (det_map (A := Ad K) sn g)
  unfold adelicAbs abI
  rw [InfinitePlace.prod_eq_prod_mul_prod]
  simp only [r1, r2, r3]
  congr!
theorem conj_cases (w : CP K) (E : w.1.Completion ≃+* ℂ) (cE' : Continuous E) :
    E = ringEquivComplexOfIsComplex w.2 ∨ E = (ringEquivComplexOfIsComplex w.2).trans starRingAut := by
  set E0 := ringEquivComplexOfIsComplex w.2 with hE0
  have c0 : Continuous E0.symm := (IsometryEquiv.mk E0.toEquiv (isometry_extensionEmbedding w.1)).symm.continuous
  have cf : Continuous ((E0.symm.trans E : ℂ ≃+* ℂ) : ℂ →+* ℂ) := cE'.comp c0
  rcases Complex.ringHom_eq_id_or_conj_of_continuous cf with h | h
  · left
    refine RingEquiv.ext fun x => ?_
    have t := DFunLike.congr_fun h (E0 x)
    simpa using t
  · right
    refine RingEquiv.ext fun x => ?_
    have t := DFunLike.congr_fun h (E0 x)
    simpa using t
theorem at_iff (he : IsAdelicModelComparison e) (P : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop) :
    (AtInf fun 𝕜 _ j => P 𝕜 (e.toMulEquiv.toMonoidHom.comp j)) ↔ AtI P := by
  have hR : ∀ w : RP K, e.toMulEquiv.toMonoidHom.comp (infinitePlaceEmbedding w.1 (ringEquivRealOfIsReal w.2)) = jR w :=
    fun w => MonoidHom.ext (e_re he w)
  have hC : ∀ w : CP K, e.toMulEquiv.toMonoidHom.comp (infinitePlaceEmbedding w.1 (ringEquivComplexOfIsComplex w.2)) = jC w :=
    fun w => MonoidHom.ext (e_co he w)
  have hJ : ∀ w : CP K, e.toMulEquiv.toMonoidHom.comp (infinitePlaceEmbedding w.1 ((ringEquivComplexOfIsComplex w.2).trans starRingAut)) =
      (jC w).comp (RamanujanSelberg.cj n) := fun w => MonoidHom.ext fun h => by
    show e (infinitePlaceEmbedding w.1 _ h) = jC w (RamanujanSelberg.cj n h)
    rw [jInf_conj, e_co he]
  have cC : ∀ w : CP K, Continuous (ringEquivComplexOfIsComplex w.2) := fun w => (isometry_extensionEmbedding _).continuous
  constructor
  · intro H
    refine ⟨fun w => ?_, fun w => ⟨?_, ?_⟩⟩
    · rw [← hR w]; exact (H w.1).1 _
    · rw [← hC w]; exact (H w.1).2 _ (cC w)
    · rw [← hJ w]
      exact (H w.1).2 _ (continuous_star.comp (cC w))
  · rintro ⟨a, b⟩ w
    by_cases r : w.IsReal
    · refine ⟨fun E => ?_, fun E _ => (no_real_complex (ringEquivRealOfIsReal r) E).elim⟩
      rw [real_unique E (ringEquivRealOfIsReal r)]
      exact (congrArg (P ℝ) (hR ⟨w, r⟩)).mpr (a ⟨w, r⟩)
    · have c := not_isReal_iff_isComplex.1 r
      refine ⟨fun E => (no_real_complex E (ringEquivComplexOfIsComplex c)).elim, fun E cE' => ?_⟩
      rcases conj_cases (K := K) ⟨w, c⟩ E cE' with t | t
      · rw [t]; exact (congrArg (P ℂ) (hC ⟨w, c⟩)).mpr (b ⟨w, c⟩).1
      · rw [t]; exact (congrArg (P ℂ) (hJ ⟨w, c⟩)).mpr (b ⟨w, c⟩).2
end Ea
end AutomorphicRepComparison
end
end
section
noncomputable section
namespace AutomorphicRepComparison
theorem e0 : E0 := fun K _ _ n e he =>
  ⟨Ea.cE, Ea.lE, Ea.e_arch he, Ea.isE_apply_jAf he, Ea.rI_cE_eq_lE_val, Ea.unit_iff, Ea.mem_Kmax_iff_cE_mem_KI, Ea.ht_equiv, Ea.Kad_iff he, Ea.abs_iff he,
    fun _ _ k => Ea.mem_Kmax_iff_mem_KU k, Ea.at_iff he⟩
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace Eb
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open RamanujanSelberg.UnipotentRadicalParametrization
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

section data
variable {e : RamanujanSelberg.G K n ≃ₜ* GK K n} {c : GL (Fin n) (InfiniteAdeleSpace K) ≃* ArchimedeanGL₃ K n} {l : (Fin n → Fin n → InfiniteAdeleSpace K) ≃L[ℝ] ArchimedeanMatrixAlgebra₂ K n}

theorem smooth_comp_iff (hc : ∀ h, e (jArch h) = (c h, 1)) (hr : ∀ h, rI (c h) = l h.val)
    (hu : ∀ x, IsUnit (Matrix.of x).det ↔ l x ∈ Set.range (rI (K := K) (n := n))) (φ : Fa K n) :
    (∀ g, ∃ Φ : (Fin n → Fin n → InfiniteAdeleSpace K) → ℂ, ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det} ∧
      ∀ h, (φ ∘ e) (g * jArch h) = Φ h.val) ↔ RankinSelbergTheory.Sm φ := by
  constructor
  · intro H g
    obtain ⟨Φ, hΦ, hh⟩ := H (e.symm g)
    have m : Set.MapsTo l.symm (Set.range (rI (K := K) (n := n))) {x | IsUnit (Matrix.of x).det} := by
      intro M hM
      show IsUnit (Matrix.of (l.symm M)).det
      rw [hu, l.apply_symm_apply]
      exact hM
    refine (hΦ.comp l.symm.contDiff.contDiffOn m).congr ?_
    rintro M ⟨y, rfl⟩
    have a := hh (c.symm y)
    rw [Function.comp_apply, map_mul, hc, e.apply_symm_apply, c.apply_symm_apply] at a
    rw [localChart_matrixOfUnit, a, Function.comp_apply]
    congr 1
    have q : l (c.symm y).val = rI y := by rw [← hr, c.apply_symm_apply]
    exact (l.symm_apply_apply _).symm.trans (congrArg l.symm q)
  · intro H g
    refine ⟨RankinSelbergTheory.lc φ (e g) ∘ l, ?_, fun h => ?_⟩
    · refine (H (e g)).comp l.contDiff.contDiffOn ?_
      intro x hx
      exact (hu x).1 hx
    · show φ (e (g * jArch h)) = RankinSelbergTheory.lc φ (e g) (l h.val)
      rw [← hr, localChart_matrixOfUnit, map_mul, hc]

theorem fix_iff (hf : ∀ h, e (finiteAdelicInclusion h) = (1, h)) (φ : Fa K n) (k : GL (Fin n) (FiniteAdeleRingOf K)) :
    AutomorphicRepresentation.rt (finiteAdelicInclusion k) (φ ∘ e) = φ ∘ e ↔ k ∈ stab φ := by
  constructor
  · intro h g
    have := congrFun h (e.symm g)
    simpa [AutomorphicRepresentation.rt, hf] using this
  · intro h
    funext g
    simp only [AutomorphicRepresentation.rt, Function.comp_apply, map_mul, hf]
    exact h _

theorem lev_iff (hf : ∀ h, e (finiteAdelicInclusion h) = (1, h)) (φ : Fa K n) :
    IsOpen {k | AutomorphicRepresentation.rt (finiteAdelicInclusion k) (φ ∘ e) = φ ∘ e} ↔ ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ := by
  rw [← lev_iff']
  have : {k | AutomorphicRepresentation.rt (finiteAdelicInclusion k) (φ ∘ e) = φ ∘ e} = ((stab φ : Subgroup (GF K n)) : Set (GF K n)) :=
    Set.ext fun k => fix_iff hf φ k
  rw [this]

theorem kf_iff (hc : ∀ h, e (jArch h) = (c h, 1)) (hk : ∀ h, h ∈ UnitaryMatrices n (InfiniteAdeleSpace K) ↔ c h ∈ ArchimedeanMaximalCompactGL K n) (φ : Fa K n) :
    FiniteDimensional ℂ (Submodule.span ℂ {ψ | ∃ k ∈ UnitaryMatrices n (InfiniteAdeleSpace K), ψ = AutomorphicRepresentation.rt (jArch k) (φ ∘ e)}) ↔
      IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) φ := by
  have s : {ψ | ∃ k ∈ UnitaryMatrices n (InfiniteAdeleSpace K), ψ = AutomorphicRepresentation.rt (jArch k) (φ ∘ e)} =
      (pr e).toLinearMap '' ((fun k => rt k φ) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n)) := by
    have t : ∀ k, AutomorphicRepresentation.rt (jArch k) (φ ∘ e) = (pr e).toLinearMap (rt ((c k, 1) : GK K n) φ) := by
      intro k
      funext g
      show φ (e (g * jArch k)) = φ (e g * (c k, 1))
      rw [map_mul, hc]
    ext ψ
    constructor
    · rintro ⟨k, hk', rfl⟩
      exact ⟨_, ⟨_, ⟨c k, (hk k).1 hk', rfl⟩, rfl⟩, (t k).symm⟩
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨c.symm y, (hk _).2 (by rwa [c.apply_symm_apply]), ?_⟩
      rw [t, c.apply_symm_apply]
  rw [s, ← Submodule.map_span, fd_map]
  rfl

theorem mod_iff (hc : ∀ h, e (jArch h) = (c h, 1)) {C : ℝ} (hC : 0 < C)
    (ht : ∀ h, height h ≤ C * ArchimedeanWhittakerTheory.ht (c h) ∧ ArchimedeanWhittakerTheory.ht (c h) ≤ C * height h) (φ : Fa K n) :
    (∀ g, ∃ (B : ℝ) (N : ℕ), ∀ h, ‖(φ ∘ e) (g * jArch h)‖ ≤ B * height h ^ N) ↔ Mod φ := by
  have hA : ∀ y : ArchimedeanGL₃ K n, 0 ≤ ArchimedeanWhittakerTheory.ht y := fun y => by
    unfold ArchimedeanWhittakerTheory.ht
    positivity
  have hh : ∀ h : GL (Fin n) (InfiniteAdeleSpace K), 0 ≤ height h := fun h =>
    le_of_mul_le_mul_left (by simpa using (hA (c h)).trans (ht h).2) hC
  constructor
  · intro H g
    obtain ⟨B, N, hB⟩ := H (e.symm g)
    refine ⟨|B| * C ^ N, N, fun y => ?_⟩
    have a := hB (c.symm y)
    rw [Function.comp_apply, map_mul, hc, e.apply_symm_apply, c.apply_symm_apply] at a
    have b := (ht (c.symm y)).1
    rw [c.apply_symm_apply] at b
    calc _ ≤ B * height (c.symm y) ^ N := a
      _ ≤ |B| * height (c.symm y) ^ N := mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg (hh _) N)
      _ ≤ |B| * (C * ArchimedeanWhittakerTheory.ht y) ^ N := by
        have := pow_le_pow_left₀ (hh _) b N
        gcongr
      _ = _ := by rw [mul_pow, mul_assoc]
  · intro H g
    obtain ⟨B, N, hB⟩ := H (e g)
    refine ⟨|B| * C ^ N, N, fun h => ?_⟩
    have a := hB (c h)
    have b := (ht h).2
    rw [Function.comp_apply, map_mul, hc]
    calc _ ≤ B * ArchimedeanWhittakerTheory.ht (c h) ^ N := a
      _ ≤ |B| * ArchimedeanWhittakerTheory.ht (c h) ^ N := mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg (hA _) N)
      _ ≤ |B| * (C * height h) ^ N := by
        have := pow_le_pow_left₀ (hA (c h)) b N
        gcongr
      _ = _ := by rw [mul_pow, mul_assoc]

theorem capelliFinite_comp_iff (hP : ∀ P : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop,
      (AtInf fun 𝕜 _ j => P 𝕜 (e.toMulEquiv.toMonoidHom.comp j)) ↔ AtI P) (φ : Fa K n) :
    (∃ U : Submodule ℂ (AdelicFunction K n), FiniteDimensional ℂ U ∧ (φ ∘ e) ∈ U ∧
      AtInf fun _ _ j => ∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U) ↔ IsCapelliFinite φ := by
  have tr : ∀ (U : Submodule ℂ (Fa K n)), (AtInf fun _ _ j => ∀ u, ∀ ψ ∈ U.map (pr e).toLinearMap, capelli j u ψ ∈ U.map (pr e).toLinearMap) ↔
      AtI fun _ _ j => ∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U := by
    intro U
    rw [← hP]
    have m : ∀ f : Fa K n, (f ∘ e) ∈ U.map (pr e).toLinearMap ↔ f ∈ U := by
      intro f
      constructor
      · rintro ⟨f', hf', h⟩
        have : f' = f := (pr e).injective h
        exact this ▸ hf'
      · exact fun h => ⟨f, h, rfl⟩
    have q : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n),
        (∀ u, ∀ ψ ∈ U.map (pr e).toLinearMap, capelli j u ψ ∈ U.map (pr e).toLinearMap) ↔
        ∀ u, ∀ ψ ∈ U, capelli (e.toMulEquiv.toMonoidHom.comp j) u ψ ∈ U := by
      intro 𝕜 _ j
      have cc : ∀ u (ψ : Fa K n), capelli j u (ψ ∘ e) = capelli (e.toMulEquiv.toMonoidHom.comp j) u ψ ∘ e :=
        fun u ψ => capelli_comp j e.toMulEquiv.toMonoidHom u ψ
      constructor
      · intro h u ψ hψ
        have := h u (ψ ∘ e) ((m ψ).2 hψ)
        rw [cc] at this
        exact (m _).1 this
      · rintro h u _ ⟨ψ, hψ, rfl⟩
        show capelli j u (ψ ∘ e) ∈ _
        rw [cc]
        exact (m _).2 (h u ψ hψ)
    unfold AtInf
    exact forall_congr' fun w => and_congr (forall_congr' fun a => q _ _)
      (forall_congr' fun a => imp_congr_right fun _ => q _ _)
  constructor
  · rintro ⟨U, h1, h2, h3⟩
    have hU : U = (U.map (pr e).symm.toLinearMap).map (pr e).toLinearMap := by
      rw [← Submodule.map_comp]
      simp
    refine ⟨U.map (pr e).symm.toLinearMap, ?_, ?_, ?_⟩
    · exact (fd_map e _).1 (hU ▸ h1)
    · exact ⟨_, h2, (pr e).symm_apply_apply φ⟩
    · rw [← tr, ← hU]
      exact h3
  · rintro ⟨U, h1, h2, h3⟩
    exact ⟨U.map (pr e).toLinearMap, (fd_map e _).2 h1, ⟨φ, h2, rfl⟩, (tr U).2 h3⟩

end data

section cusp
variable {e : RamanujanSelberg.G K n ≃ₜ* GK K n}

theorem csp_of_cusp_comp (hE : RamanujanSelberg.IsAdelicModelComparison e) (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ) = rationalToAdelicGL₄ K _ γ)
    {φ : Fa K n} (hφ : AutomorphicRepresentation.HasVanishingConstantTerms (φ ∘ e)) : IsCuspidalFunction φ := by
  intro x
  rintro U ⟨c, ⟨b, hb⟩, rfl⟩ ν E ⟨hν, hF, -, -⟩ g
  obtain ⟨μ, a1, a2, a3⟩ := GT.Cus.transfer (Phi c hE) (Phi_add c hE) (PS K n (c.val + 1))
    ((Γ1 K (Fin n)).subgroupOf _) (Phi_mem c hE h1) ν E hν hF
  refine (a3.setIntegral_preimage_emb (Phi c hE).measurableEmbedding _ E).symm.trans ?_
  have hc : c.val + 1 < n := by
    have := Fin.lt_def.1 hb
    omega
  refine Eq.trans ?_ (hφ (c.val + 1) (by omega) hc μ _ a2 (e.symm (g.1 * x)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show φ (e (RamanujanSelberg.uni y) * g.1 * x) = φ (e (RamanujanSelberg.uni y * e.symm (g.1 * x)))
  rw [map_mul, e.apply_symm_apply, mul_assoc]

theorem g1_zero (hE : RamanujanSelberg.IsAdelicModelComparison e) (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ) = rationalToAdelicGL₄ K _ γ)
    {φ : Fa K n} (hc : Continuous φ) (hi : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g)
    (h0 : SymplecticTransfer.Cuspidal (Γ1 K (Fin n)) (𝒩 K (Fin n)) (res1 φ))
    (c b : Fin n) (hb : c < b) (μ : Measure (RamanujanSelberg.Blk n (c.val + 1) → RamanujanSelberg.Ad K)) [μ.IsAddHaarMeasure]
    (D : Set (RamanujanSelberg.Blk n (c.val + 1) → RamanujanSelberg.Ad K)) (hD : IsAddFundamentalDomain (PS K n (c.val + 1)) D μ) (y : G1 K (Fin n)) :
    ∫ x in D, φ (e (RamanujanSelberg.uni x) * y.1) ∂μ = 0 := by
  obtain ⟨ν, E, q⟩ := exQ (K := K) c
  have h0 := h0 _ (wt_mem c b hb) ν E q y
  obtain ⟨hν, hF, -, -⟩ := q
  obtain ⟨μ₀, a1, a2, a3⟩ := GT.Cus.transfer (Phi c hE) (Phi_add c hE) (PS K n (c.val + 1))
    ((Γ1 K (Fin n)).subgroupOf _) (Phi_mem c hE h1) ν E hν hF
  have f0 : ∫ x in Phi c hE ⁻¹' E, φ (e (RamanujanSelberg.uni x) * y.1) ∂μ₀ = 0 :=
    (a3.setIntegral_preimage_emb (Phi c hE).measurableEmbedding (fun u => res1 φ (u.1 * y)) E).trans h0
  refine ((RamanujanSelberg.sanDom K n (c.val + 1)).2 μ₀ μ _ D a2 hD).2.2 _ (hc.comp ((e.continuous.comp uni_cont).mul continuous_const))
    (fun a x => ?_) f0
  show φ (e (RamanujanSelberg.uni ((fun p => algebraMap K (RamanujanSelberg.Ad K) (a p)) + x)) * y.1) = φ (e (RamanujanSelberg.uni x) * y.1)
  rw [uni_add, map_mul, ← map_uni (algebraMap K (RamanujanSelberg.Ad K)) a, h1, mul_assoc]
  exact hi _ _

theorem cusp_of (hE : RamanujanSelberg.IsAdelicModelComparison e) (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ) = rationalToAdelicGL₄ K _ γ)
    {φ : Fa K n} (hc : Continuous φ) (hi : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g) (hφ : IsCuspidalFunction φ) : AutomorphicRepresentation.HasVanishingConstantTerms (φ ∘ e) := by
  intro i i0 i1 μ _ D hD g
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have ha : scA (aI (tG (e g))) * (pj (e g)).1 = e g := adelicScalar_mul_normOneProj _
  have hz : ∀ x : GK K n, rt (scA (aI (tG (e g)))) φ x = φ (x * scA (aI (tG (e g)))) := fun _ => rfl
  have := g1_zero hE h1 (φ := rt (scA (aI (tG (e g)))) φ) (hc.comp (continuous_id.mul continuous_const))
    (fun γ x => by rw [hz, hz, mul_assoc]; exact hi _ _) (hφ _)
    ⟨m, by omega⟩ ⟨m + 1, i1⟩ (Fin.mk_lt_mk.2 (by omega)) μ D hD (pj (e g))
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show φ (e (RamanujanSelberg.uni x * g)) = φ (e (RamanujanSelberg.uni x) * (pj (e g)).1 * scA (aI (tG (e g))))
  rw [map_mul, ← ha, mul_assoc, ← adelicScalar_comm]
  simp only [ha]

end cusp
end Eb
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin capelli)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open Eb
namespace Eb
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {e : RamanujanSelberg.G K n ≃ₜ* GK K n}
  {c : GL (Fin n) (InfiniteAdeleSpace K) ≃* ArchimedeanGL₃ K n} {l : (Fin n → Fin n → InfiniteAdeleSpace K) ≃L[ℝ] ArchimedeanMatrixAlgebra₂ K n}

def IsSmoothForFintypeNorm (a : Fintype {w : InfinitePlace K // w.IsReal}) (b : Fintype {w : InfinitePlace K // w.IsComplex})
    (Φ : (Fin n → Fin n → InfiniteAdeleSpace K) → ℂ) (s : Set (Fin n → Fin n → InfiniteAdeleSpace K)) : Prop :=
  letI := a
  letI := b
  ContDiffOn ℝ ∞ Φ s

theorem CD_iff_CD (a a' : Fintype {w : InfinitePlace K // w.IsReal}) (b b' : Fintype {w : InfinitePlace K // w.IsComplex})
    (Φ : (Fin n → Fin n → InfiniteAdeleSpace K) → ℂ) (s : Set (Fin n → Fin n → InfiniteAdeleSpace K)) : IsSmoothForFintypeNorm a b Φ s ↔ IsSmoothForFintypeNorm a' b' Φ s := by
  rw [Subsingleton.elim a a', Subsingleton.elim b b']

theorem contDiffOn_of_isSmoothForFintypeNorm {a b} {Φ : (Fin n → Fin n → InfiniteAdeleSpace K) → ℂ} {s : Set (Fin n → Fin n → InfiniteAdeleSpace K)} (h : IsSmoothForFintypeNorm a b Φ s) :
    ContDiffOn ℝ ∞ Φ s :=
  (CD_iff_CD a AutomorphicRepresentationsGL.instFintypeRP b AutomorphicRepresentationsGL.instFintypeCP Φ s).1 h

theorem isSmoothForFintypeNorm_of_contDiffOn {a b} {Φ : (Fin n → Fin n → InfiniteAdeleSpace K) → ℂ} {s : Set (Fin n → Fin n → InfiniteAdeleSpace K)} (h : ContDiffOn ℝ ∞ Φ s) :
    IsSmoothForFintypeNorm a b Φ s :=
  (CD_iff_CD AutomorphicRepresentationsGL.instFintypeRP a AutomorphicRepresentationsGL.instFintypeCP b Φ s).1 h

theorem smooth_finite_comp_iff (hc : ∀ h, e (jArch h) = (c h, 1)) (hf : ∀ h, e (finiteAdelicInclusion h) = (1, h)) (hr : ∀ h, rI (c h) = l h.val)
    (hu : ∀ x, IsUnit (Matrix.of x).det ↔ l x ∈ Set.range (rI (K := K) (n := n)))
    (hk : ∀ h, h ∈ UnitaryMatrices n (InfiniteAdeleSpace K) ↔ c h ∈ ArchimedeanMaximalCompactGL K n) (φ : Fa K n) : SmFin (φ ∘ e) ↔ Fin' φ := by
  constructor
  · intro h
    refine ⟨(smooth_comp_iff hc hr hu φ).1 fun g => ?_, (lev_iff hf φ).1 h.level, (kf_iff hc hk φ).1 h.compactFinite⟩
    obtain ⟨Φ, hΦ, hh⟩ := h.smooth g
    exact ⟨Φ, contDiffOn_of_isSmoothForFintypeNorm hΦ, hh⟩
  · intro h
    refine ⟨(lev_iff hf φ).2 h.lev, fun g => ?_, (kf_iff hc hk φ).2 h.kf⟩
    obtain ⟨Φ, hΦ, hh⟩ := (smooth_comp_iff hc hr hu φ).2 h.sm g
    exact ⟨Φ, isSmoothForFintypeNorm_of_contDiffOn hΦ, hh⟩

theorem rational_invariant_comp_iff (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ) = rationalToAdelicGL₄ K _ γ) (φ : Fa K n) :
    (∀ (γ : GL (Fin n) K) g, (φ ∘ e) (GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g) = (φ ∘ e) g) ↔
      ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g := by
  constructor
  · intro h γ g
    have a := h γ (e.symm g)
    rw [Function.comp_apply, Function.comp_apply, map_mul, h1, e.apply_symm_apply] at a
    exact a
  · intro h γ g
    rw [Function.comp_apply, Function.comp_apply, map_mul, h1]
    exact h _ _

theorem continuous_of_smooth_finite {φ : Fa K n} (h : Fin' φ) : Continuous φ := by
  obtain ⟨U, hU, hx⟩ := h.lev
  exact cont_of h.sm hU hx

end Eb

theorem e1 : E1 := by
  intro h0 K _ _ n e hE φ
  obtain ⟨c, l, hc, hf, hr, hu, hk, ⟨C, hC, ht⟩, -, -, -, hP⟩ := h0 K n e hE
  have h1 := (RamanujanSelberg.isoB K n e hE).1
  have sf := smooth_finite_comp_iff hc hf hr hu hk φ
  have iv := rational_invariant_comp_iff h1 φ
  refine ⟨sf, ⟨fun h => ⟨⟨sf.1 h.toSmFin, iv.1 h.inv, (mod_iff hc hC ht φ).1 h.growth⟩, (capelliFinite_comp_iff hP φ).1 h.centreFinite⟩,
    fun ⟨p, z⟩ => { toSmFin := sf.2 p.toFin', inv := iv.2 p.inv, centreFinite := (capelliFinite_comp_iff hP φ).2 z,
                    growth := (mod_iff hc hC ht φ).2 p.mod }⟩, continuous_of_smooth_finite,
    fun p => ⟨csp_of_cusp_comp hE h1, cusp_of hE h1 (continuous_of_smooth_finite p.toFin') p.inv⟩⟩

end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)

theorem d5 : D5 := by
  intro u1 u2 u4 u5 u6 twP d0 decM convM mgB pair d3 d4 m1 K _ _ n hn V hV hZ
  have C : End.Ctx K n :=
    { fs := fun π => (u1 K n hn π).1
      sc := fun π h ψ hψ => u2 K n hn π h ψ hψ
      irr := fun π => u4 u1 K n hn π
      cm := fun π => (u5 u1 u2 u4 twP K n hn π).1
      ucc := fun π h => (u5 u1 u2 u4 twP K n hn π).2.2.1 h
      pd := (d3 u1 u2 decM convM mgB pair K n hn).1
      d3 := (d3 u1 u2 decM convM mgB pair K n hn).2
      d4 := d4 u1 u2 mgB pair K n hn
      int := fun μ D h φ ψ a b c => (pair mgB K n hn μ D h φ ψ a b c).1
      inv := fun μ D h φ ψ a b c => (pair mgB K n hn μ D h φ ψ a b c).2.1
      m1 := m1 u1 u6 K n hn }
  obtain ⟨om, hom⟩ := d0 K n hn V hV.1 fun φ h => ⟨(hV.2 φ h).1, hZ φ h⟩
  obtain ⟨y, hy⟩ := (twP K n hn 0 V).2.2 om hV.1.2.1 hom
  obtain ⟨π, e⟩ := End.core C ((twP K n hn y V).1 hV) hy
  refine ⟨π.twAbs ((-y : ℝ) : ℂ), ?_⟩
  rw [(u1 K n hn π).2.2.2.2 (-y), ← e, (twP K n hn y V).2.1]
end AutomorphicRepComparison
end
end
section
namespace AutomorphicRepComparison
theorem dnI : CuspidalModuleIsFiniteVectors := d5 u1 u2 u4 u5 u6 twP d0 decM_holds convM_holds mgB pair d3 d4 m1
theorem upR : UpR := asUp e0 e1 e2 u1 u2 u4 twP u5
theorem dnR : DnR := asDn e0 e1 e2 dnI
theorem ofR : FiniteVectorModuleTransfer := asOf e0 e1 e2 u1 u2 u4 u5 u6 twP
theorem langlands (h : A2I) : AutomorphicRepresentation.Langlands := langlandsFromModuleComparison_holds e0 e1 e2 e3 dnR ofR h
end AutomorphicRepComparison
end
