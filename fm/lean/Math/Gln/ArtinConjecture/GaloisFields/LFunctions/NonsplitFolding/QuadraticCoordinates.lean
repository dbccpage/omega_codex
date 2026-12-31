import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitFolding.UnipotentChart
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.UnitriangularEntries
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.a5y_fold
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.SupercuspidalFixedPlace
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne norm_e deltaUnitriangular_apply)
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n : ℕ}

theorem re_ex (z : Q.x.K) : ∃ a, Q.e.f a = (z + Q.σ z) / 2 :=
  (Q.fix _).1 (by rw [map_div₀, map_add, σσ, map_ofNat, add_comm])

theorem im_ex (z : Q.x.K) : ∃ a, Q.e.f a = (z - Q.σ z) / (2 * Q.δv) :=
  (Q.fix _).1 (by rw [map_div₀, map_sub, map_mul, σσ, map_ofNat, σδ, mul_neg, div_neg, ← neg_div, neg_sub])

def pR (z : Q.x.K) : Q.y.K := (re_ex Q z).choose
theorem embedding_pR_eq_add_sigma_div_two (z : Q.x.K) : Q.e.f (pR Q z) = (z + Q.σ z) / 2 := (re_ex Q z).choose_spec
def pI (z : Q.x.K) : Q.y.K := (im_ex Q z).choose
theorem embedding_pI_eq_sub_sigma_div (z : Q.x.K) : Q.e.f (pI Q z) = (z - Q.σ z) / (2 * Q.δv) := (im_ex Q z).choose_spec

theorem realPart_add_delta_mul_imagPart (z : Q.x.K) : Q.e.f (pR Q z) + Q.δv * Q.e.f (pI Q z) = z := by
  have h := two_δ_ne Q
  have h2 : (2 : Q.x.K) ≠ 0 := left_ne_zero_of_mul h
  have hd : Q.δv ≠ 0 := right_ne_zero_of_mul h
  rw [embedding_pR_eq_add_sigma_div_two, embedding_pI_eq_sub_sigma_div]
  field_simp
  ring

theorem pR_embedding_add_delta_mul (a b : Q.y.K) : pR Q (Q.e.f a + Q.δv * Q.e.f b) = a := by
  have h2 : (2 : Q.x.K) ≠ 0 := left_ne_zero_of_mul (two_δ_ne Q)
  apply Q.e.f.injective
  rw [embedding_pR_eq_add_sigma_div_two, map_add, map_mul, σe, σe, σδ]
  field_simp
  ring

theorem pI_add_delta_mul (a b : Q.y.K) : pI Q (Q.e.f a + Q.δv * Q.e.f b) = b := by
  have h := two_δ_ne Q
  have h2 : (2 : Q.x.K) ≠ 0 := left_ne_zero_of_mul h
  have hd : Q.δv ≠ 0 := right_ne_zero_of_mul h
  apply Q.e.f.injective
  rw [embedding_pI_eq_sub_sigma_div, map_add, map_mul, σe, σe, σδ]
  field_simp
  ring

theorem cont_left (p : Q.x.K → Q.y.K) (h : Continuous fun z => Q.e.f (p z)) : Continuous p := by
  refine continuous_iff_continuousAt.2 fun z => Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨d, hd, hz⟩ := Metric.continuousAt_iff.1 h.continuousAt (ε ^ 2) (pow_pos hε 2)
  refine ⟨d, hd, fun w hw => ?_⟩
  have := hz hw
  rw [dist_eq_norm, ← map_sub, norm_e] at this
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le this

theorem continuous_pR : Continuous (pR Q) := cont_left Q _ (by
  simp only [embedding_pR_eq_add_sigma_div_two]; exact (continuous_id.add Q.cont).div_const _)
theorem continuous_pI : Continuous (pI Q) := cont_left Q _ (by
  simp only [embedding_pI_eq_sub_sigma_div]; exact (continuous_id.sub Q.cont).div_const _)
theorem pR_embedding (a : Q.y.K) : pR Q (Q.e.f a) = a := by simpa using pR_embedding_add_delta_mul Q a 0

def comb : ((Tri n → Q.y.K) × (Tri n → Q.y.K)) ≃+ (Tri n → Q.x.K) where
  toFun w p := Q.e.f (w.1 p) + Q.δv * Q.e.f (w.2 p)
  invFun z := (fun p => pR Q (z p), fun p => pI Q (z p))
  left_inv w := Prod.ext (funext fun _ => pR_embedding_add_delta_mul Q _ _) (funext fun _ => pI_add_delta_mul Q _ _)
  right_inv z := funext fun _ => realPart_add_delta_mul_imagPart Q _
  map_add' a b := funext fun p => by simp; ring

theorem comb_cont : Continuous (comb Q (n := n)) := continuous_pi fun p =>
  (Q.e.cont.comp ((continuous_apply p).comp continuous_fst)).add
    (continuous_const.mul (Q.e.cont.comp ((continuous_apply p).comp continuous_snd)))

theorem comb_symm_cont : Continuous (comb Q (n := n)).symm :=
  (continuous_pi fun p => (continuous_pR Q).comp (continuous_apply p)).prodMk
    (continuous_pi fun p => (continuous_pI Q).comp (continuous_apply p))

theorem comb_map : ∃ c : ℝ≥0, c ≠ 0 ∧ ((pm (n := n) Q.Dy).prod (pm Q.Dy)).map (comb Q) = c • pm Q.Dx := by
  have := Q.Dx.haar
  have := Q.Dy.haar
  let μ := (pm (n := n) Q.Dy).prod (pm (n := n) Q.Dy)
  have hμ : μ.IsAddHaarMeasure := by
    have : BorelSpace Q.y.K := ⟨rfl⟩
    have : SecondCountableTopology Q.y.K := inferInstanceAs (SecondCountableTopology (AdelicSymplecticBasics.Fv _ _))
    have : MeasurableAdd (Tri n → Q.y.K) := inferInstance
    have i2 : (pm (n := n) Q.Dy).IsAddHaarMeasure := inferInstance
    exact Measure.prod.instIsAddHaarMeasure _ _
  have := (comb Q (n := n)).isAddHaarMeasure_map μ (comb_cont Q) (comb_symm_cont Q)
  refine ⟨_, ?_, Measure.isAddLeftInvariant_eq_smul (μ.map (comb Q)) (pm Q.Dx)⟩
  exact (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map (comb Q)) (pm Q.Dx)).ne'

theorem upG_uM (u : Tri n → Q.y.K) : upG Q (uM u) = uM fun p => Q.e.f (u p) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show Q.e.f ((uM u).val i j) = (uM fun p => Q.e.f (u p)).val i j
  rw [unipotentChart_val₂, unipotentChart_val₂, Matrix.add_apply, Matrix.add_apply, map_add]
  by_cases h : i = j <;> by_cases l : i < j <;> simp [ArtinGaloisProofs.SupercuspidalFixedPlace.nM, Matrix.one_apply, h, l]

def pG (b : Tri n → Q.y.K) : Q.x.G n := uM fun p => Q.δv * Q.e.f (b p)

theorem quadraticUnipotentElement_val (b : Tri n → Q.y.K) : (pG Q b).val = Q.unipotentQuotientRepresentative b := by
  refine Matrix.ext fun i j => ?_
  rw [pG, unipotentChart_val₂, deltaUnitriangular_apply, Matrix.add_apply]
  by_cases h : i = j <;> by_cases l : i < j <;> simp [ArtinGaloisProofs.SupercuspidalFixedPlace.nM, Matrix.one_apply, h, l]

theorem upG_uM_mul_pG (u b : Tri n → Q.y.K) :
    upG Q (uM u) * pG Q b = uM (comb Q (u, lT (uM u) b)) := by
  rw [pG, ← uM_co_add_lT_eq_mul (by rw [upG_uM]; exact uniT_uM _)]
  refine congrArg uM (funext fun p => ?_)
  show co (upG Q (uM u)).val p + lT (upG Q (uM u)) _ p = _
  rw [upG_uM, coords_unipotentChart]
  refine congrArg (fun t => Q.e.f (u p) + t) ?_
  rw [← upG_uM]
  show ∑ t, (upG Q (uM u)).val p.1.1 t * ArtinGaloisProofs.SupercuspidalFixedPlace.nM (fun p => Q.δv * Q.e.f (b p)) t p.1.2 =
    Q.δv * Q.e.f (∑ t, (uM u).val p.1.1 t * ArtinGaloisProofs.SupercuspidalFixedPlace.nM b t p.1.2)
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  show Q.e.f ((uM u).val p.1.1 t) * _ = _
  rw [map_mul]
  by_cases l : t < p.1.2 <;> simp [ArtinGaloisProofs.SupercuspidalFixedPlace.nM, l] <;> ring

theorem fold_int : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : Q.x.G n → ℂ, Continuous f → ∀ g : Q.x.G n,
    Integrable (fun w => f (uM w * g)) (pm Q.Dx) →
      ∫ b, (∫ u, f (upG Q (uM u) * pG Q b * g) ∂pm Q.Dy) ∂pm Q.Dy = c * ∫ w, f (uM w * g) ∂pm Q.Dx := by
  have := Q.Dx.haar
  have := Q.Dy.haar
  obtain ⟨c, c0, hc⟩ := comb_map Q (n := n)
  refine ⟨((c : ℝ) : ℂ), by exact_mod_cast c0, fun f hfc g hi => ?_⟩
  simp only [upG_uM_mul_pG]
  set P : (Tri n → Q.y.K) × (Tri n → Q.y.K) → ℂ := fun w => f (uM (comb Q w) * g) with hP
  have hFc : Continuous fun w => f (uM w * g) := hfc.comp (continuous_unipotentChart.mul continuous_const)
  have hiP : Integrable P ((pm Q.Dy).prod (pm Q.Dy)) := by
    have h := hi.smul_measure (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top
    rw [show (c : ℝ≥0∞) • pm Q.Dx = ((pm (n := n) Q.Dy).prod (pm Q.Dy)).map (comb Q) from hc.symm] at h
    exact h.comp_measurable (comb_cont Q).measurable
  have hS : Continuous fun w : (Tri n → Q.y.K) × (Tri n → Q.y.K) => lT (uM w.1) w.2 := by
    refine continuous_pi fun p => ?_
    unfold lT co
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum _ fun t _ => Continuous.mul ?_ ?_
    · exact (continuous_apply t).comp ((continuous_apply p.1.1).comp
        ((Units.continuous_val (M := Matrix (Fin n) (Fin n) Q.y.K)).comp ((continuous_unipotentChart (x := Q.y) (n := n)).comp continuous_fst)))
    · unfold ArtinGaloisProofs.SupercuspidalFixedPlace.nM
      simp only [of_apply]
      split_ifs <;> fun_prop
  have hm : MeasurePreserving (fun w : (Tri n → Q.y.K) × (Tri n → Q.y.K) => (w.1, lT (uM w.1) w.2))
      ((pm Q.Dy).prod (pm Q.Dy)) ((pm Q.Dy).prod (pm Q.Dy)) :=
    MeasurePreserving.skew_product (g := fun u b => lT (uM u) b) (MeasurePreserving.id _) hS.measurable
      (.of_forall fun u => map_leftTranslate_pi Q.Dy (uniT_uM u))
  have hiS := hm.integrable_comp_of_integrable hiP
  show ∫ b, (∫ u, P (u, lT (uM u) b) ∂pm Q.Dy) ∂pm Q.Dy = _
  rw [← integral_integral_swap (f := fun u b => P (u, lT (uM u) b)) hiS,
    integral_integral (f := fun u b => P (u, lT (uM u) b)) hiS]
  have h2 : ∫ w, P (w.1, lT (uM w.1) w.2) ∂(pm Q.Dy).prod (pm Q.Dy) = ∫ w, P w ∂(pm Q.Dy).prod (pm Q.Dy) := by
    conv_rhs => rw [← hm.map_eq]
    rw [integral_map hm.measurable.aemeasurable]
    exact (hFc.comp (comb_cont Q)).aestronglyMeasurable
  rw [h2, ← integral_map (φ := comb Q) (f := fun w => f (uM w * g)) (comb_cont Q).measurable.aemeasurable
    hFc.aestronglyMeasurable, hc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

theorem up_cont : Continuous (Matrix.GeneralLinearGroup.map (n := Fin n) Q.e.f) :=
  Continuous.units_map _ (continuous_id.matrix_map Q.e.cont)

theorem up_preimage {C : Set (Q.x.G n)} (hC : IsCompact C) :
    IsCompact (upG Q (r := n) ⁻¹' C) := by
  let p : Matrix (Fin n) (Fin n) Q.x.K → Matrix (Fin n) (Fin n) Q.y.K := fun M => M.map (pR Q)
  have hp : Continuous p := continuous_id.matrix_map (continuous_pR Q)
  have hE : IsClosedEmbedding (Units.embedProduct (Matrix (Fin n) (Fin n) Q.y.K)) := Units.isClosedEmbedding_embedProduct
  have h1 : IsCompact ((p '' (Units.val '' C)) ×ˢ (MulOpposite.op '' (p '' (Units.val '' (Inv.inv '' C))))) :=
    ((hC.image Units.continuous_val).image hp).prod
      ((((hC.image continuous_inv).image Units.continuous_val).image hp).image MulOpposite.continuous_op)
  refine (hE.isCompact_preimage h1).of_isClosed_subset (hC.isClosed.preimage (up_cont Q)) fun h hh => ⟨?_, ?_⟩
  · exact ⟨_, ⟨_, hh, rfl⟩, Matrix.ext fun i j => pR_embedding Q _⟩
  · exact ⟨_, ⟨_, ⟨_, ⟨_, hh, rfl⟩, rfl⟩, Matrix.ext fun i j => pR_embedding Q _⟩, rfl⟩

end ArtinGaloisProofs.a5y_fold
