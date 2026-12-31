import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.FiniteDifferences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.TwistsAndSmoothing GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

instance : MeasurableSpace (GL (Fin n) (EE k)) := borel _
instance : BorelSpace (GL (Fin n) (EE k)) := ⟨rfl⟩
instance : SecondCountableTopology (GL (Fin n) (EE k)) :=
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) (EE k)) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
  sc_units _
instance : LocallyCompactSpace (GL (Fin n) (EE k)) := Units.isOpenEmbedding_val.locallyCompactSpace

variable [AdeleTopologyProperties k] (ν : Measure (GL (Fin n) (EE k))) [IsLocallyFiniteMeasure ν] [SFinite ν] (w : GL (Fin n) (EE k) → ℂ)

def cv (φ : G k n → ℂ) (g : G k n) : ℂ := ∫ y, φ (g * jE y) * w y ∂ν

variable {w} (C : AdelicGLComponentProperties k n) (hw : Continuous w) (hs : HasCompactSupport w) {φ : G k n → ℂ} (hφ : Continuous φ)
include C hw hs hφ

theorem itg (g : G k n) : Integrable (fun y => φ (g * jE y) * w y) ν :=
  Continuous.integrable_of_hasCompactSupport ((hφ.comp (continuous_const.mul C.cont.2.1)).mul hw)
    (hs.mul_left (f := fun y => φ (g * jE y)))

theorem continuous_cv₃ : Continuous (cv ν w φ) := by
  have : cv ν w φ = fun g => ∫ y in tsupport w, φ (g * jE y) * w y ∂ν := funext fun g =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]).symm
  rw [this]
  exact continuous_parametric_integral_of_continuous (f := fun g y => φ (g * jE y) * w y)
    ((hφ.comp (continuous_fst.mul (C.cont.2.1.comp continuous_snd))).mul (hw.comp continuous_snd)) hs

theorem avg_cv_eq_integral {ι : Type} [Fintype ι] (V : AdelicAverageProperties k ι) {u : (ι → Ad k) → G k n} (uc : Continuous u) (g) :
    avg (fun x => cv ν w φ (u x * g)) = ∫ y, avg (fun x => φ (u x * (g * jE y))) * w y ∂ν := by
  have := V.prob
  have c0 : Continuous (Function.uncurry fun (y : GL (Fin n) (EE k)) (x : ι → Ad k) => φ (u x * (g * jE y))) :=
    hφ.comp ((uc.comp continuous_snd).mul (continuous_const.mul (C.cont.2.1.comp continuous_fst)))
  have c1 : Continuous fun y : GL (Fin n) (EE k) => ∫ x in Set.univ.pi fun _ => D0 k, ‖φ (u x * (g * jE y))‖ ∂muP k ι := by
    have := V.cont _ (fun (y : GL (Fin n) (EE k)) x => ((‖φ (u x * (g * jE y))‖ : ℝ) : ℂ)) (continuous_ofReal.comp c0.norm)
    refine (continuous_re.comp this).congr fun y => ?_
    show (avg _).re = _
    rw [avg, integral_complex_ofReal, ofReal_re]
  have i1 : ∀ y, Integrable (fun x => φ (u x * (g * jE y)) * w y) ((muP k ι).restrict (Set.univ.pi fun _ => D0 k)) := fun y =>
    Integrable.mul_const (V.int (fun x => φ (u x * (g * jE y))) (hφ.comp (uc.mul continuous_const))) _
  have hf : Integrable (Function.uncurry fun x y => φ (u x * (g * jE y)) * w y)
      (((muP k ι).restrict (Set.univ.pi fun _ => D0 k)).prod ν) := by
    have hm : Continuous (Function.uncurry fun x y => φ (u x * (g * jE y)) * w y) := (hφ.comp ((uc.comp continuous_fst).mul
      (continuous_const.mul (C.cont.2.1.comp continuous_snd)))).mul (hw.comp continuous_snd)
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨.of_forall i1, ?_⟩
    simp only [Function.uncurry, norm_mul, integral_mul_const]
    exact Continuous.integrable_of_hasCompactSupport (c1.mul hw.norm) (hs.norm.mul_left (f := fun y => ∫ x in _, _ ∂_))
  have e2 : ∀ y, (∫ x in Set.univ.pi fun _ => D0 k, φ (u x * (g * jE y)) ∂muP k ι) * w y =
    ∫ x in Set.univ.pi fun _ => D0 k, φ (u x * (g * jE y)) * w y ∂muP k ι := fun y => (integral_mul_const _ _).symm
  simp only [avg, cv, mul_assoc, e2]
  exact integral_integral_swap hf

theorem In_convolution_of_In (hc : SymmetricFunctions.St_cos) (ha : AdelicAnalysis.St_avg) {η : (Ad k)ˣ →* ℂ} {S : Set (Pl k)} {a : Sys k} (h : In η S a φ) :
    In η S a (cv ν w φ) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨fun γ g hγ => by simp only [cv, mul_assoc, h1 γ _ hγ], fun i hi hi' g => ?_⟩, fun z g => ?_, fun v hv => ?_⟩
  · rw [avg_cv_eq_integral ν C hw hs hφ (ha k (Blk n i)) cont_uni g]
    simp [h2 i hi hi']
  · simp only [cv, mul_assoc, h3, integral_const_mul]
  obtain ⟨c1, c2, c3⟩ := h4 v hv
  have cm : ∀ h y, finitePlaceEmbedding v h * jE y = jE y * finitePlaceEmbedding v h := fun h y => comm1 C ((C.jE y).2 v) h
  refine ⟨c1, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [cv, mul_assoc, cm]
    simp only [← mul_assoc, c2 x hx]
  · have F := orb_fin hc v i ϖ hϖ hi
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ F]
    simp only [cv]
    rw [← integral_finsetSum _ (fun h _ => itg ν C hw hs hφ _), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have := c3 ϖ hϖ i hi (g * jE y)
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ F] at this
    simp only []
    rw [← Finset.sum_mul, ← mul_assoc, ← this]
    simp only [mul_assoc, cm]

theorem Lev_convolution_of_Lev {M : (Ad k)ˣ} (h : Lev Set.univ M φ) : Lev Set.univ M (cv ν w φ) := fun y' g hy' => by
  have h1 : glInfiniteComponent y' = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy'.1))
  simp only [cv]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only []
  rw [mul_assoc, comm2 C h1, ← mul_assoc, h y' _ hy']

end GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof
