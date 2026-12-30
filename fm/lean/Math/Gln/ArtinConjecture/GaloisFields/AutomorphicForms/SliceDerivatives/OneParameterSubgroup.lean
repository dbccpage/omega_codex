import Gln.ArtinConjecture.GaloisFields.Statements.Slices.LocalSlicePieces
set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped Classical RestrictedProduct
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem restrictedProduct_firstCountable : FirstCountableTopology (Πʳ v : RamanujanSelberg.Pl k, [v.adicCompletion k, v.adicCompletionIntegers k]) := by
  have hopen : ∀ v : RamanujanSelberg.Pl k, IsOpen (v.adicCompletionIntegers k : Set (v.adicCompletion k)) := fun v => AutomorphicRepresentationsGL.int_open v
  constructor
  intro x
  set S : Set (RamanujanSelberg.Pl k) := {v | x.1 v ∈ v.adicCompletionIntegers k}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.2 x.2
  let x' : Πʳ v : RamanujanSelberg.Pl k, [v.adicCompletion k, v.adicCompletionIntegers k]_[𝓟 S] :=
    ⟨x.1, eventually_principal.2 fun v hv => hv⟩
  have hx : RestrictedProduct.inclusion _ _ hS x' = x := rfl
  rw [← hx, RestrictedProduct.nhds_eq_map_inclusion hopen hS]
  haveI : FirstCountableTopology (Πʳ v : RamanujanSelberg.Pl k, [v.adicCompletion k, v.adicCompletionIntegers k]_[𝓟 S]) :=
    (RestrictedProduct.isEmbedding_coe_of_principal (S := S)).firstCountableTopology
  infer_instance

theorem finiteAdeleRing_firstCountable : FirstCountableTopology (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := restrictedProduct_firstCountable

theorem adeleRing_firstCountable : FirstCountableTopology (RamanujanSelberg.Ad k) := by
  haveI := finiteAdeleRing_firstCountable (k := k)
  haveI : FirstCountableTopology (InfiniteAdeleRing k) :=
    inferInstanceAs (FirstCountableTopology ((v : InfinitePlace k) → v.Completion))
  exact inferInstanceAs (FirstCountableTopology (InfiniteAdeleRing k × IsDedekindDomain.FiniteAdeleRing (𝓞 k) k))

instance fcG : FirstCountableTopology (RamanujanSelberg.G k r) := by
  haveI := adeleRing_firstCountable (k := k)
  haveI : FirstCountableTopology (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) :=
    inferInstanceAs (FirstCountableTopology (Fin r → Fin r → RamanujanSelberg.Ad k))
  haveI : FirstCountableTopology (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))).symm.isEmbedding.firstCountableTopology
  exact Units.isEmbedding_embedProduct.firstCountableTopology

instance cGQ : Countable (RationalGeneralLinear k r) := by
  haveI : Countable (Matrix (Fin r) (Fin r) k) := inferInstanceAs (Countable (Fin r → Fin r → k))
  haveI : Countable (GL (Fin r) k) := Function.Injective.countable (f := fun x : GL (Fin r) k => x.val) Units.val_injective
  exact Set.Countable.to_subtype (Set.countable_range _)

theorem borelSpace_unipotentAdelic : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩
theorem borelG : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩

variable [IsTotallyComplex k]

def ec (a : LieAlgebraBasisIndex k r) (s : ℝ) : RamanujanSelberg.G k r := complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((s : ℂ) • a.X)).unit

theorem oneParameterSubgroup_add (a : LieAlgebraBasisIndex k r) (s t : ℝ) : ec a (s + t) = ec a s * ec a t := by
  unfold ec; rw [← map_mul]; congr 1; ext1
  simp only [IsUnit.unit_spec, Units.val_mul]
  rw [← Matrix.exp_add_of_commute]
  · congr 1; push_cast; rw [add_smul]
  · exact ((Commute.refl a.X).smul_left _).smul_right _

theorem oneParameterSubgroup_zero₂ (a : LieAlgebraBasisIndex k r) : ec a 0 = 1 := by
  unfold ec; rw [← map_one (complexPlaceInclusion₂ (r := r) a.1)]; congr 1; ext1
  simp

theorem der_cons (a : LieAlgebraBasisIndex k r) (d : List (LieAlgebraBasisIndex k r)) (h : RamanujanSelberg.G k r → ℂ) (y : RamanujanSelberg.G k r) :
    der (a :: d) h y = deriv (fun s : ℝ => der d h (y * ec a s)) 0 := rfl

theorem coe_ec_eq_one_add_map_exp_sub_one (a : LieAlgebraBasisIndex k r) (s : ℝ) : (ec a s).val = 1 + (((NormedSpace.exp ((s : ℂ) • a.X) : Matrix (Fin r) (Fin r) ℂ) - 1).map
    (fun z => ((Pi.single (M := fun w : InfinitePlace k => w.Completion) a.1
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex a.1)).symm z), 0) :
        InfiniteAdeleRing k × IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := rfl

theorem exp_cont (X : Matrix (Fin r) (Fin r) ℂ) : Continuous (fun s : ℝ => (NormedSpace.exp ((s : ℂ) • X) : Matrix (Fin r) (Fin r) ℂ)) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)

theorem continuous_ec₃ (a : LieAlgebraBasisIndex k r) : Continuous (ec a) := by
  have hv : Continuous (fun s => (ec a s).val) := by
    simp_rw [coe_ec_eq_one_add_map_exp_sub_one]
    refine continuous_const.add (((exp_cont a.X).sub continuous_const).matrix_map ?_)
    refine Continuous.prodMk (continuous_single _ |>.comp ?_) continuous_const
    exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex a.1)).symm.continuous
  have hinv : ∀ s, (ec a s)⁻¹ = ec a (-s) := fun s => by
    rw [inv_eq_iff_mul_eq_one, ← oneParameterSubgroup_add, add_neg_cancel, oneParameterSubgroup_zero₂]
  refine Units.continuous_iff.2 ⟨hv, ?_⟩
  simp_rw [hinv]
  exact hv.comp continuous_neg

end ArtinGaloisProofs.SliceDerivativeRegularity
