import Gln.ArtinConjecture.GaloisFields.Families.MinimalModels.ReductionOfComplexes
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.LatticeBasis
import Gln.ArtinConjecture.GaloisFields.Families.FreeLimit.ReductionRelations
import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.UniquenessAndRelations
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open ArtinGaloisProofs.CochainHomotopyLifting ArtinGaloisProofs.CochainModelStabilisers
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MinimalComplexReduction
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {𝔞' 𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}

abbrev LevelFunctionRep₂ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n cc : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) :=
  FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)

abbrev LevelCochainComplex₅ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n cc : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) :=
  LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)

theorem reduction_smul_factor (h : 𝔞' ≤ 𝔞) (r : LevelWeightDiamondAlgebra D c n ⧸ 𝔞') (m : LatticeCoefficientModule D c W0 n 𝔞') :
    coefficientModuleReduction W0 h (r • m) = Ideal.Quotient.factor h r • coefficientModuleReduction W0 h m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [TensorProduct.smul_tmul', latticeQuotientMap_tmul, latticeQuotientMap_tmul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem reduction_baseChange (h : 𝔞' ≤ 𝔞) (f : DescendedBasicLattice c W0 →ₗ[c.O] DescendedBasicLattice c W0) (m : LatticeCoefficientModule D c W0 n 𝔞') :
    coefficientModuleReduction W0 h (LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞') f m) = LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) f (coefficientModuleReduction W0 h m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [LinearMap.baseChange_tmul, latticeQuotientMap_tmul, latticeQuotientMap_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem reduction_scAct (h : 𝔞' ≤ 𝔞) (r : DworkFamily.St.Ql B.p) (g : PadicGeneralLinearProduct D) (m : LatticeCoefficientModule D c W0 n 𝔞') :
    coefficientModuleReduction W0 h (scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞') r g m) = scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) r g (coefficientModuleReduction W0 h m) := by
  unfold scAct
  split_ifs
  · exact reduction_baseChange h _ m
  · simp

theorem reduction_normalizedActionOnCoefficients (h : 𝔞' ≤ 𝔞) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (m : LatticeCoefficientModule D c W0 n 𝔞') :
    coefficientModuleReduction W0 h (normalizedActionOnCoefficients D c W0 n 𝔞' w π m) = normalizedActionOnCoefficients D c W0 n 𝔞 w π (coefficientModuleReduction W0 h m) := by
  unfold normalizedActionOnCoefficients
  split_ifs
  · exact reduction_scAct h _ _ m
  · simp

theorem reduction_positiveMonoidAction (h : 𝔞' ≤ 𝔞) (x : FiniteAdelicGL₁₁ D) (m : LatticeCoefficientModule D c W0 n 𝔞') :
    coefficientModuleReduction W0 h (positiveMonoidAction D c W0 n 𝔞' x m) = positiveMonoidAction D c W0 n 𝔞 x (coefficientModuleReduction W0 h m) := by
  unfold positiveMonoidAction
  rw [LinearMap.smul_apply, LinearMap.smul_apply, reduction_smul_factor, reduction_scAct, Ideal.Quotient.factor_mk]

abbrev ScalarReductionKernel (h : 𝔞' ≤ 𝔞) : Type := {a : LevelWeightDiamondAlgebra D c n ⧸ 𝔞' // Ideal.Quotient.factor h a = 0}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
def fRed (h : 𝔞' ≤ 𝔞) (hT : TwAt D c W0 n 𝔞' cc) :
    Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc) →+ Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) :=
  AddMonoidHom.mk' (fun f => ⟨fun g => coefficientModuleReduction W0 h (f.1 g), fun u g => by
      show coefficientModuleReduction W0 h (f.1 (g * u)) = _
      rw [f.2 u g, qM_coefficientModuleRep₂ hT h]⟩)
    fun f f' => Subtype.ext (funext fun g => map_add (coefficientModuleReduction W0 h) (f.1 g) (f'.1 g))

theorem fRed_smul (h : 𝔞' ≤ 𝔞) (hT : TwAt D c W0 n 𝔞' cc) (r : LevelWeightDiamondAlgebra D c n ⧸ 𝔞')
    (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc)) :
    fRed h hT (r • f) = Ideal.Quotient.factor h r • fRed h hT f :=
  (by first | simpa using (Subtype.ext (funext fun g => reduction_smul_factor h r (f.1 g))) | exact_mod_cast (Subtype.ext (funext fun g => reduction_smul_factor h r (f.1 g))) | (convert (Subtype.ext (funext fun g => reduction_smul_factor h r (f.1 g))) using 1 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (apply (Subtype.ext (funext fun g => reduction_smul_factor h r (f.1 g))) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | exact fun _ => (Subtype.ext (funext fun g => reduction_smul_factor h r (f.1 g))) | exact ((Subtype.ext (funext fun g => reduction_smul_factor h r (f.1 g))) :) | exact (Subtype.ext (funext fun g => reduction_smul_factor h r (f.1 g))).symm)

def spread {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M)
    (z : FiniteAdelicGL₁₁ D ⧸ U → M) : Fu D U ρ :=
  ⟨fun g => ρ ⟨g⁻¹ * (g : FiniteAdelicGL₁₁ D ⧸ U).out, QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm⟩ (z g), fun u g => by
    have hq : ((g * (u : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = (g : FiniteAdelicGL₁₁ D ⧸ U) := QuotientGroup.eq.2 (by simp)
    show ρ _ (z _) = ρ u⁻¹ (ρ _ (z _))
    rw [← Module.End.mul_apply (f := ρ u⁻¹), ← map_mul]
    simp only [hq]
    congr 2
    exact Subtype.ext (by simp [mul_assoc])⟩

theorem spread_eq {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D))
    (ρ : Representation R U M) (f : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) :
    f.1 g = ρ ⟨g⁻¹ * (g : FiniteAdelicGL₁₁ D ⧸ U).out, QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm⟩ (f.1 (g : FiniteAdelicGL₁₁ D ⧸ U).out) := by
  generalize hu : (⟨g⁻¹ * (g : FiniteAdelicGL₁₁ D ⧸ U).out, QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm⟩ : U) = u
  have hg : (g : FiniteAdelicGL₁₁ D ⧸ U).out = g * u := by subst hu; simp
  rw [hg, f.2 u g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem fRed_surj (h : 𝔞' ≤ 𝔞) (hT : TwAt D c W0 n 𝔞' cc) : Function.Surjective (fRed h hT) := fun f => by
  refine ⟨spread _ _ fun q => Function.surjInv (latticeQuotientMap_surjective₂ (W0 := W0) h) (f.1 q.out), Subtype.ext (funext fun g => ?_)⟩
  (try (show coefficientModuleReduction W0 h (coefficientModuleRep D c W0 n 𝔞' cc _ _) = _))
  rw [qM_coefficientModuleRep₂ hT h, Function.surjInv_eq (latticeQuotientMap_surjective₂ (W0 := W0) h)]
  exact (spread_eq _ _ f g).symm

theorem fRed_ker (h : 𝔞' ≤ 𝔞) (hT : TwAt D c W0 n 𝔞' cc) [Fintype (ScalarReductionKernel h)]
    (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc)) (hf : fRed h hT f = 0) :
    ∃ F : ScalarReductionKernel h → Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞' cc),
      f = ∑ a : ScalarReductionKernel h, a.1 • F a := by
  let co := fun (q : FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D n cc) t => (bA W0 𝔞').repr (f.1 q.out) t
  have hco : ∀ q t, Ideal.Quotient.factor h (co q t) = 0 := fun q t => by
    have h0 : coefficientModuleReduction W0 h (f.1 q.out) = 0 := (by first | simpa using (congrFun (congrArg Subtype.val hf) q.out) | exact_mod_cast (congrFun (congrArg Subtype.val hf) q.out) | (convert (congrFun (congrArg Subtype.val hf) q.out) using 1 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (apply (congrFun (congrArg Subtype.val hf) q.out) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | exact fun _ => (congrFun (congrArg Subtype.val hf) q.out) | exact ((congrFun (congrArg Subtype.val hf) q.out) :) | exact (congrFun (congrArg Subtype.val hf) q.out).symm)
    rw [← repr_latticeQuotientMap h, h0, map_zero]
    rfl
  refine ⟨fun a => spread _ _ fun q => ∑ t, if co q t = a.1 then bA W0 𝔞' t else 0, Subtype.ext (funext fun g => ?_)⟩
  rw [Submodule.coe_sum, Finset.sum_apply, spread_eq _ _ f g]
  simp only [Submodule.coe_smul, Pi.smul_apply, spread, ← map_smul, ← map_sum]
  congr 1
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine ((bA W0 𝔞').sum_repr _).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [Finset.sum_eq_single (⟨co _ t, hco _ t⟩ : ScalarReductionKernel h)]
  · rw [if_pos rfl]
  · exact fun a _ ha => if_neg fun e => ha (Subtype.ext e.symm)
  · exact fun ha => absurd (Finset.mem_univ _) ha

def redCm (h : 𝔞' ≤ 𝔞) (hT : TwAt D c W0 n 𝔞' cc) (hfin : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞')) :
    Red (Ideal.Quotient.factor h) (LevelCochainComplex₅ D c W0 n cc 𝔞') (LevelCochainComplex₅ D c W0 n cc 𝔞) where
  hq := Ideal.Quotient.factor_surjective h
  π j := AddMonoidHom.mk' (fun y σ => fRed h hT (y σ)) fun y z => funext fun σ => map_add (fRed h hT) (y σ) (z σ)
  smul j r y := funext fun σ => fRed_smul h hT r (y σ)
  surj j y := ⟨fun σ => Function.surjInv (fRed_surj h hT) (y σ),
    funext fun σ => Function.surjInv_eq (fRed_surj h hT) (y σ)⟩
  ker j y hy := by
    haveI : Fintype (ScalarReductionKernel h) := Fintype.ofFinite _
    choose F hF using fun σ => fRed_ker h hT (y σ) (congrFun hy σ)
    have e : y = ∑ a : ScalarReductionKernel h, a.1 • (show (LevelCochainComplex₅ D c W0 n cc 𝔞').X j from fun σ => F σ a) := by
      funext σ
      refine (hF σ).trans ?_
      exact (Finset.sum_apply σ Finset.univ fun a : ScalarReductionKernel h => a.1 •
        (fun σ => F σ a : (Fin j → GL (Fin D.N) D.K) → _)).symm
    rw [e]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem_smul (RingHom.mem_ker.2 a.2) Submodule.mem_top
  comm i j y := funext fun σ => Subtype.ext (funext fun g =>
    (ArtinGaloisProofs.FreeComplexLimit.relC_differential W0 cc h i j (y := y) (y' := fun σ => fRed h hT (y σ)) (fun _ _ => rfl) σ g).symm)

def CompatibleWithReduction (h : 𝔞' ≤ 𝔞) (hT : TwAt D c W0 n 𝔞' cc) (ψ' : LevelFunctionRep₂ D c W0 n cc 𝔞' ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞')
    (ψ : LevelFunctionRep₂ D c W0 n cc 𝔞 ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞) : Prop :=
  ∀ f, fRed h hT (Rep.fn D ψ' f) = Rep.fn D ψ (fRed h hT f)

theorem CompatibleWithReduction.rel {h : 𝔞' ≤ 𝔞} {hT : TwAt D c W0 n 𝔞' cc} (hfin : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞'))
    {ψ' : LevelFunctionRep₂ D c W0 n cc 𝔞' ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞'} {ψ : LevelFunctionRep₂ D c W0 n cc 𝔞 ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞} (hψ : CompatibleWithReduction h hT ψ' ψ) :
    IsReductionOfChainMap (redCm h hT hfin) (redCm h hT hfin) (cochainMapOfHom D ψ') (cochainMapOfHom D ψ) := (by first | simpa using! (fun _ y => funext fun σ => hψ (y σ)) | (convert (fun _ y => funext fun σ => hψ (y σ)) using 2 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (fun _ y => funext fun σ => hψ (y σ)) using 3 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (fun _ y => funext fun σ => hψ (y σ)) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (have hh := (fun _ y => funext fun σ => hψ (y σ)); simp_all; done) | with_unfolding_all exact (fun _ y => funext fun σ => hψ (y σ)))

theorem galMapI_rel {h : 𝔞' ≤ 𝔞} {hT : TwAt D c W0 n 𝔞' cc} (hfin : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞')) {γ : DworkFamily.St.AbsGaloisRat}
    {hγ' : GalK D γ⁻¹} {φ' : Rep.res (gK D γ⁻¹ hγ') (LevelFunctionRep₂ D c W0 n cc 𝔞') ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞'}
    {φ : Rep.res (gK D γ⁻¹ hγ') (LevelFunctionRep₂ D c W0 n cc 𝔞) ⟶ LevelFunctionRep₂ D c W0 n cc 𝔞}
    (hφ : ∀ f, fRed h hT (φ'.hom.toLinearMap f) = φ.hom.toLinearMap (fRed h hT f)) :
    IsReductionOfChainMap (redCm h hT hfin) (redCm h hT hfin) (galMapI D c W0 n 𝔞' cc γ hγ' φ') (galMapI D c W0 n 𝔞 cc γ hγ' φ) :=
  (by first | simpa using! (fun _ y => funext fun σ => hφ (y fun i => gK D γ⁻¹ hγ' (σ i))) | (convert (fun _ y => funext fun σ => hφ (y fun i => gK D γ⁻¹ hγ' (σ i))) using 2 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (fun _ y => funext fun σ => hφ (y fun i => gK D γ⁻¹ hγ' (σ i))) using 3 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (fun _ y => funext fun σ => hφ (y fun i => gK D γ⁻¹ hγ' (σ i))) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (have hh := (fun _ y => funext fun σ => hφ (y fun i => gK D γ⁻¹ hγ' (σ i))); simp_all; done) | with_unfolding_all exact (fun _ y => funext fun σ => hφ (y fun i => gK D γ⁻¹ hγ' (σ i))))

end ArtinGaloisProofs.MinimalComplexReduction
