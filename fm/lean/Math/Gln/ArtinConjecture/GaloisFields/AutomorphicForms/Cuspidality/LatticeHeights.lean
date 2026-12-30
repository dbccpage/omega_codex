import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.CuspHeights
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter Module Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange TwistedTraceFormula.C
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage)
open AutomorphicCohomology (GfN eN KfN gray)
open ArtinGalois.ArchimedeanStandardDatum (A0 LatticeDatumChoices₃ GiN SymmetricSpaceGL₂ eH)
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.CuspConditionTotallyComplex
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
instance rpE : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)⟩
theorem card_complexPlaces_pos₆ : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  rcases LocalHarmonicAnalysis.FlathNumberField.nonempty_realPlace_or_complexPlace₂ E with h | h
  · exact absurd h (not_nonempty_iff.2 inferInstance)
  · exact Fintype.card_pos_iff.2 h
theorem wI0 (i : AutomorphicRepresentationsGL.CP E) : ArtinGalois.ArchimedeanStandardDatum.wI (A0 E n) i = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
theorem sw0 (i : AutomorphicRepresentationsGL.CP E) (g : GL (Fin (n + 1)) ℂ) : ArtinGalois.ArchimedeanStandardDatum.conjAtIndex (A0 E n) i g = g := by
  have : (A0 E n).φ i = AutomorphicRepresentationsGL.coE (ArtinGalois.ArchimedeanStandardDatum.wI (A0 E n) i) := by
    rw [show ArtinGalois.ArchimedeanStandardDatum.wI (A0 E n) i = i from wI0 i]; rfl
  unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex
  rw [if_pos this]
  rfl
theorem adelicSplit_fst_apply (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (i : AutomorphicRepresentationsGL.CP E) : (eH E n x).1 i = x.1.2 i := by
  refine (ArtinGalois.ArchimedeanStandardDatum.archimedeanConjugation_apply (A0 E n) 1 x.1 i).trans ?_
  show 1 * _ * 1⁻¹ = _
  rw [one_mul, inv_one, mul_one, sw0, wI0]
theorem inf_symm (y : (A0 E n).ArchGeneralLinear × FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1))) (i : AutomorphicRepresentationsGL.CP E) : ((eH E n).symm y).1.2 i = y.1 i := by
  rw [← adelicSplit_fst_apply]; simp
theorem fin_symm (y : (A0 E n).ArchGeneralLinear × FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1))) : ((eH E n).symm y).2 = UnitaryTraceFormula.e0 E (n + 1) y.2 := rfl
abbrev gE (η : GL (Fin (n + 1)) E) (m : ℤ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ m
theorem two_inf {N : ℕ} (w : AutomorphicRepresentationsGL.CP E) : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin N)).1.2 w =
    GeneralLinearGroup.scalar (Fin N) (Units.mk0 (2 : ℂ) two_ne_zero) := by
  have e : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  exact congrArg (GeneralLinearGroup.scalar (Fin N)) (Units.ext e)
theorem eH_gE_eq_map_mul_scalar_two_zpow (η : GL (Fin (n + 1)) E) (m : ℤ) (c : AutomorphicRepresentationsGL.CP E) :
    (eH E n (gE η m)).1 c = GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE c) η *
      GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ m := by
  rw [adelicSplit_fst_apply]
  show (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η).1.2 c * ((AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))).1.2 c) ^ m = _
  rw [two_inf]
  rfl
theorem gam_ent (η : GL (Fin (n + 1)) E) (m : ℤ) (i : AutomorphicRepresentationsGL.CP E) (a c : Fin (n + 1)) :
    ((eH E n (gE η m)).1 i).val a c = AutomorphicRepresentationsGL.coE i (η.val a c) * (2 : ℂ) ^ m := by
  rw [eH_gE_eq_map_mul_scalar_two_zpow]
  have hz : (GeneralLinearGroup.scalar (Fin (n + 1)) (Units.mk0 (2 : ℂ) two_ne_zero)) ^ m =
      GeneralLinearGroup.scalar (Fin (n + 1)) ((Units.mk0 (2 : ℂ) two_ne_zero) ^ m) := (map_zpow _ _ _).symm
  rw [hz, Units.val_mul]
  have hv : ∀ v : ℂˣ, (GeneralLinearGroup.scalar (Fin (n + 1)) v).val = diagonal fun _ => (v : ℂ) := fun v => rfl
  rw [hv, Matrix.mul_diagonal, Units.val_zpow_eq_zpow_val]
  rfl
section lat
variable [LG (GiN E n)] [LG (GfN E n)] (d : LatticeDatumChoices₃ E n)
theorem gam_cases {γ : GiN E n × GfN E n} (hγ : γ ∈ latticeImage d.g) : ∃ (η : GL (Fin (n + 1)) E) (m : ℤ), γ = eH E n (gE η m) := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hγ
  obtain ⟨p, rfl⟩ := Soft.mem_Gam.1 hh
  exact ⟨p.1, p.2, rfl⟩
theorem gE_mem (η : GL (Fin (n + 1)) E) (m : ℤ) : eH E n (gE η m) ∈ latticeImage d.g :=
  Subgroup.mem_map.2 ⟨gE η m, Soft.mem_Gam.2 ⟨(η, m), rfl⟩, rfl⟩
end lat
section ht
open TwistedTraceFormula.C.MinorNorms in
theorem deg_cont {N : ℕ} (h1 : DegreeInvariance) (W : Submodule E (Fin N → E)) : Continuous fun x : AdelicGeneralLinear E N => deg x W := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨B, hBd⟩ : ∃ B, B = columnMatrix₄ (fun j => ((Module.finBasis E W j : W) : Fin N → E)) := ⟨_, rfl⟩
  have hB : HasNonzeroMaximalMinor B := hBd ▸ AntidiagonalForm.nz_columnMatrix_of_linearIndependent ((Module.finBasis E W).linearIndependent.map' W.subtype (Submodule.ker_subtype W))
  have dd : ∀ y : AdelicGeneralLinear E N, deg y W = degB y B := fun y => by rw [hBd]; rfl
  let f : AdelicGeneralLinear E N → ℝ := fun x => degB ((x.1, x0.2) : AdelicGeneralLinear E N) B
  have c2 : Continuous f := by
    have e : f = fun x => -(∑ w : AutomorphicRepresentationsGL.CP E, Real.log (auxiliaryConstruction₅ (((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w)))) -
        ∑ᶠ v : AdelicSymplecticBasics.Pl E, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x0.2) B) := by
      funext x
      simp [f, degB, nuC_eq_gramDet]
    rw [e]
    refine Continuous.sub (Continuous.neg (continuous_finsetSum _ fun w _ => ?_)) continuous_const
    refine Continuous.log ((FundamentalDomainFolding.continuous_grm_inv_mul _).comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))) fun x => ?_
    exact (gramDet_inv_mul_pos _ _ (nz_map _ hB)).ne'
  let z : AdelicGeneralLinear E N → AdelicGeneralLinear E N := fun x => ((1, 1), x0.2⁻¹ * x.2)
  have cz : Continuous z := continuous_const.prodMk (continuous_const.mul continuous_snd)
  have z1 : Tendsto z (𝓝 x0) (𝓝 1) := by
    have := cz.tendsto x0
    have e : z x0 = 1 := by simp [z]
    rwa [e] at this
  have ev := z1.eventually (MatrixEntryBounds₄.ev_near (K := E) (N := N))
  refine (c2.continuousAt).congr (ev.mono fun x hx => ?_)
  have mk : z x ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N := Subgroup.subset_closure ⟨fun w => one_mem _, fun w => one_mem _, fun v => ?_⟩
  · have e : x = ((x.1, x0.2) : AdelicGeneralLinear E N) * z x := by
      refine Prod.ext ?_ ?_
      · show x.1 = x.1 * 1
        simp
      · show x.2 = x0.2 * (x0.2⁻¹ * x.2)
        simp
    have := (h1 E N ((x.1, x0.2) : AdelicGeneralLinear E N)).2.2.1 (z x) mk W
    rw [← e] at this
    show degB ((x.1, x0.2) : AdelicGeneralLinear E N) B = deg x W
    rw [← dd, this]
  · refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
    · exact (hx.2 a b).1 v
    · exact (hx.2 a b).2 v
def ht (j : Fin n) (x : GiN E n × GfN E n) : ℝ :=
  gray (deg ((eH E n).symm x)) (standardFlagSubspace E (n + 1) (j.val + 1))
open AutomorphicCohomology.HeightDegreeRational in
theorem ht_gam (hG : AutomorphicCohomology.GraysonHeightProperties) (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (j : Fin n) (η : GL (Fin (n + 1)) E) (m : ℤ)
    (y : GiN E n × GfN E n) : ht j (eH E n (gE η m) * y) =
      gray (deg ((eH E n).symm y)) ((standardFlagSubspace E (n + 1) (j.val + 1)).map (eg η).symm.toLinearMap) := by
  unfold ht
  rw [map_mul, ContinuousMulEquiv.symm_apply_apply]
  set x := (eH E n).symm y
  obtain ⟨w0, w1⟩ := std_ne (K := E) (N := n + 1) (k := j.val + 1) (by omega) (by omega)
  have d0 : ∀ U, deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x) U = deg x (U.map (eg η).symm.toLinearMap) := fun U => by
    have := deg_gam h1 h2 η (AutomorphicRepresentationsGL.aI (Real.log 2)) 0 x U
    simpa using this
  have dm := fun U => deg_gam h1 h2 η (AutomorphicRepresentationsGL.aI (Real.log 2)) m x U
  have c4 := (hG E (Fin (n + 1) → E) (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x)) (adelicDegreeFunction h2 (gE η m * x))).2.2.2.1
    (m * LocallySymmetricDeRham.UpperTriangularParabolicGL2.LL (AutomorphicRepresentationsGL.aI (Real.log 2) : AutomorphicRepresentationsGL.IdeleGroup₃ E)) (fun U => by
      show deg _ U = deg _ U + _
      rw [dm, d0]; ring) _ w0 w1
  rw [show deg (gE η m * x) = (adelicDegreeFunction h2 (gE η m * x)).deg from rfl, c4]
  show gray (deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x)) _ = _
  rw [show deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x) = fun U => deg x (U.map (eg η).symm.toLinearMap) from funext d0]
  exact grayson_map (deg x) (eg η).symm _
theorem par_zero (η : GL (Fin (n + 1)) E) (m : ℤ) (j : ℕ)
    (hP : ∀ i, (eH E n (gE η m)).1 i ∈ AutomorphicCohomology.parJ ℂ (n + 1) j) (a c : Fin (n + 1)) (ha : j ≤ (a : ℕ)) (hc : (c : ℕ) < j) :
    η.val a c = 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 (card_complexPlaces_pos₆ (E := E))
  have lt : decide (j ≤ (c : ℕ)) < decide (j ≤ (a : ℕ)) := by
    rw [decide_eq_false (by omega), decide_eq_true ha]; exact Bool.false_lt_true
  have h := (hP i).1 lt
  rw [gam_ent] at h
  exact (mul_eq_zero.1 h).elim (fun h => (map_eq_zero _).1 h) (fun h => absurd h (zpow_ne_zero _ two_ne_zero))
theorem czInv [LG (GiN E n)] [LG (GfN E n)] (d : LatticeDatumChoices₃ E n) (hG : AutomorphicCohomology.GraysonHeightProperties) (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) :
    ∀ γ ∈ latticeImage d.g, ∀ (j : Fin n), (∀ i, γ.1 i ∈ AutomorphicCohomology.parJ ℂ (n + 1) (j.val + 1)) → ∀ x, ht j (γ * x) = ht j x := by
  intro γ hγ j hP x
  obtain ⟨η, m, rfl⟩ := gam_cases d hγ
  rw [ht_gam hG h1 h2, AutomorphicCohomology.HeightDegreeRational.stab_of (by omega) (fun a c ha hc => par_zero η m _ hP a c ha hc)]
  rfl
theorem ht_lip (hG : AutomorphicCohomology.GraysonHeightProperties) (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (Q : Set (GiN E n × GfN E n)) (hQ : IsCompact Q) :
    ∃ C, ∀ (j : Fin n) x, ∀ q ∈ Q, |ht j (x * q) - ht j x| ≤ C := by
  have hQ' := hQ.image (eH E n).symm.continuous
  obtain ⟨B, B0, hB⟩ := Ch.lip_cpt h1 (hQ'.union hQ'.inv)
  refine ⟨4 * ((n + 1) * B), fun j x q hq => ?_⟩
  have hz : (eH E n).symm q ∈ (eH E n).symm '' Q := ⟨q, hq, rfl⟩
  have bnd : ∀ U, |deg ((eH E n).symm x * (eH E n).symm q) U - deg ((eH E n).symm x) U| ≤ (n + 1) * B := fun U => by
    have a1 := hB _ (.inl hz) ((eH E n).symm x) U
    have a3 := hB ((eH E n).symm q)⁻¹ (.inr (Set.mem_inv.2 (by rw [inv_inv]; exact hz))) ((eH E n).symm x * (eH E n).symm q) U
    rw [mul_inv_cancel_right] at a3
    have r : (finrank E U : ℝ) ≤ n + 1 := by
      have := Submodule.finrank_le U
      rw [Module.finrank_fin_fun] at this
      exact_mod_cast this
    have r0 : (0 : ℝ) ≤ finrank E U := by positivity
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨w0, w1⟩ := AutomorphicCohomology.HeightDegreeRational.std_ne (K := E) (N := n + 1) (k := j.val + 1) (by omega) (by omega)
  unfold ht
  rw [map_mul]
  exact (hG E _ (adelicDegreeFunction h2 ((eH E n).symm x)) (adelicDegreeFunction h2 ((eH E n).symm x * (eH E n).symm q))).2.2.1 _ bnd _ w0 w1
theorem ht_right (h1 : DegreeInvariance) (j : Fin n) {k : GiN E n} (hk : k ∈ (SymmetricSpaceGL₂ E n).K) {u : GfN E n} (hu : u ∈ KfN E n)
    (x : GiN E n × GfN E n) : ht j (x.1 * k, x.2 * u) = ht j x := by
  have hm : ((x.1 * k, x.2 * u) : GiN E n × GfN E n) = x * (k, u) := rfl
  have hκK : (eH E n).symm (k, u) ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E (n + 1) := Subgroup.subset_closure ⟨fun w => isEmptyElim w, fun w => by
      rw [inf_symm]
      exact hk w (Set.mem_univ w), fun v => by
      have := (Subgroup.mem_iInf.1 hu) v
      exact this⟩
  unfold ht
  rw [hm, map_mul]
  have e : deg ((eH E n).symm x * (eH E n).symm (k, u)) = deg ((eH E n).symm x) :=
    funext fun W => (h1 E (n + 1) _).2.2.1 _ hκK W
  rw [e]
theorem ht_meas [LG (GiN E n)] (h1 : DegreeInvariance) (j : Fin n) (y : GfN E n) : Measurable fun x => ht j (x, y) := by
  have cU : ∀ U, Continuous fun x : GiN E n => deg ((eH E n).symm (x, y)) U := fun U =>
    (deg_cont h1 U).comp ((eH E n).symm.continuous.comp (Continuous.prodMk_left y))
  unfold ht gray
  simp only [sInf_image', sSup_image']
  refine Measurable.sub (Measurable.iInf fun U => ?_) (Measurable.iSup fun U => ?_)
  · exact (((cU _).sub (cU _)).div_const _).measurable
  · exact (((cU _).sub (cU _)).div_const _).measurable
end ht
end ArtinGaloisProofs.CuspConditionTotallyComplex
