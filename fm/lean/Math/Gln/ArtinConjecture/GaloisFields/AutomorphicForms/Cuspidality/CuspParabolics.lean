import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.LatticeHeights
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
open AutomorphicCohomology.ParabolicIwasawaData (MM Blk blk_inv cut Hyp para iwG ex_A0 ctr)
open AutomorphicCohomology.StandardSubspaceScaling (dG aG fI)
open AutomorphicCohomology.GraysonHeightFlagChain (chain step)
open AutomorphicCohomology.ParabolicHeightDegree (eg grayson_comp_map std_ne deg_gam)
open AutomorphicCohomology.CuspRegionCut (blk_tri mem_maximalParabolic_iff cs cs_one cs_mem blk_cs cut_one)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem grayson_rational_mul_eq_map_symm (hG : AutomorphicCohomology.GraysonHeightProperties) (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (η : GL (Fin (n + 1)) E) (m : ℤ) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))
    (W : Submodule E (Fin (n + 1) → E)) (w0 : W ≠ ⊥) (w1 : W ≠ ⊤) :
    gray (deg (gE η m * x)) W = gray (deg x) (W.map (eg η).symm.toLinearMap) := by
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
  exact grayson_comp_map (deg x) (eg η).symm _
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable [LG (GiN E n)] [LG (GfN E n)]
theorem hypN (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)) :
    @Hyp (A0 E n).I _ (n + 1) _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.measurableSpace_archGroup (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL₂ E n) :=
  @Hyp.mk (A0 E n).I _ (n + 1) _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.measurableSpace_archGroup (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL₂ E n)
    (fun k => (Sym.pi_mem_K _ _ _ _).trans (forall_congr' fun i => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact)) (fun x i => rfl)
    (by rw [Sym.pi_g]; simp [complexGLSymmetricSpace]) hL
def pp (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)) (σ : Finset (Fin n)) : ParabolicData (SymmetricSpaceGL₂ E n) :=
  @para (A0 E n).I _ (n + 1) _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.measurableSpace_archGroup (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL₂ E n) (hypN hL) (cs σ)
    (@iwG (A0 E n).I _ (n + 1) _ _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.measurableSpace_archGroup (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL₂ E n) (hypN hL))
theorem ex_eq (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)) (σ : Finset (Fin n)) (t : ℝ) :
    (SymmetricSpaceGL₂ E n).ex (pp hL σ).A0 t = fun _ => dG (fun a => t * (cut (cs σ) a : ℝ)) :=
  funext fun i => Units.ext ((@ex_A0 (A0 E n).I _ (n + 1) (cs σ) _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.measurableSpace_archGroup (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL₂ E n) (hypN hL) t i).trans rfl)
theorem adelicSplit_symm_diagonal (f : Fin (n + 1) → ℝ) : (eH E n).symm ((fun _ => dG f : GiN E n), (1 : GfN E n)) = aG E f :=
  Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext fun w => inf_symm _ w)) (by rw [fin_symm]; exact map_one _)
theorem kap_mem {k : GiN E n} (hk : k ∈ (SymmetricSpaceGL₂ E n).K) : (eH E n).symm (k, (1 : GfN E n)) ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E (n + 1) :=
  Subgroup.subset_closure ⟨fun w => isEmptyElim w, fun w => by rw [inf_symm]; exact (Sym.pi_mem_K _ _ _ _).1 hk w, fun v => by
    rw [fin_symm, map_one, map_one]; exact one_mem _⟩
theorem red (h1 : DegreeInvariance) (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)) (σ : Finset (Fin n)) (x : GiN E n × GfN E n) :
    ∃ Y : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), (∀ w, Blk (cs σ) (Y.1.2 w).val) ∧ deg ((eH E n).symm x) = deg Y ∧
      ∀ t, deg ((eH E n).symm ((pp hL σ).flow t x)) = deg (Y * aG E (fun a => t * (cut (cs σ) a : ℝ))) := by
  have hs := ((pp hL σ).iw x.1).choose_spec
  set p0 := ((pp hL σ).iw x.1).choose
  have hq := hs.2.choose_spec
  set kk := (pp hL σ).kk x.1 with hkk
  have hk : kk ∈ (SymmetricSpaceGL₂ E n).K := hq.1
  have e0 : x.1 = p0 * kk := hq.2
  have dK : ∀ y : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), deg (y * (eH E n).symm (kk, (1 : GfN E n))) = deg y :=
    fun y => funext fun W => (h1 E (n + 1) y).2.2.1 _ (kap_mem hk) W
  refine ⟨(eH E n).symm (p0, x.2), fun w => by rw [inf_symm]; exact hs.1 w, ?_, fun t => ?_⟩
  · have e : x = (p0, x.2) * (kk, (1 : GfN E n)) := Prod.ext e0 (mul_one _).symm
    conv_lhs => rw [e, map_mul]
    exact dK _
  · set a := (SymmetricSpaceGL₂ E n).ex (pp hL σ).A0 t with ha
    have f1 : (pp hL σ).flow t x = (p0, x.2) * (a, (1 : GfN E n)) * (kk, (1 : GfN E n)) := by
      refine Prod.ext ?_ (show x.2 = x.2 * 1 * 1 by simp)
      show x.1 * kk⁻¹ * a * kk = p0 * a * kk
      rw [e0, mul_inv_cancel_right]
    rw [f1, map_mul, dK, map_mul, ha, ex_eq, adelicSplit_symm_diagonal]
theorem czPar (d : LatticeDatumChoices₃ E n) (hG : AutomorphicCohomology.GraysonHeightProperties) (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hL : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)) :
    ∃ pp : Finset (Fin n) → ParabolicData (SymmetricSpaceGL₂ E n),
    (∀ (j : Fin n) x, x ∈ (pp {j}).P ↔ ∀ i, x i ∈ AutomorphicCohomology.parJ ℂ (n + 1) (j.val + 1)) ∧
    (∀ σ : Finset (Fin n), σ.Nonempty → ∀ x, x ∈ (pp σ).P ↔ ∀ j ∈ σ, x ∈ (pp {j}).P) ∧
    (∀ j, (pp {j}).IsContracting) ∧
    (∀ σ, ∀ j ∈ σ, ∀ x t, 0 ≤ t → ht j x + t ≤ ht j ((pp σ).flow t x)) ∧
    ∀ j j', j ≠ j' → ∀ γ ∈ latticeImage d.g, ∀ x t, 0 ≤ t → 0 < ht j x → 0 < ht j' (γ * x) →
      ht j' (γ * x) ≤ ht j' (γ * (pp {j}).flow t x) := by
  refine ⟨pp hL, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x
    show (∀ i, Blk (cs {j}) (x i).val) ↔ _
    rw [cs_one]
    exact forall_congr' fun i => (mem_maximalParabolic_iff _).symm
  · intro σ hσ x
    show (∀ i, Blk (cs σ) (x i).val) ↔ ∀ j ∈ σ, ∀ i, Blk (cs {j}) (x i).val
    exact ⟨fun h j hj i => blk_cs.1 (h i) j hj, fun h i => blk_cs.2 fun j hj => h j hj i⟩
  · intro j t ht0 y y' Z hZ i1 i2
    exact @ctr (A0 E n).I _ (n + 1) (cs {j}) _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.measurableSpace_archGroup (A0 E n)) ‹LG (GiN E n)› (SymmetricSpaceGL₂ E n) (hypN hL) t ht0 y y' Z hZ i1 i2
  · intro σ j hj x t ht0
    obtain ⟨Y, hY, e1, e2⟩ := red h1 hL σ x
    unfold ht
    rw [e1, e2 t]
    have hm : j.val + 1 ∈ cs σ := Finset.mem_image.2 ⟨j, hj, rfl⟩
    have := chain (K := E) (N := n + 1) hG h2 (cs σ) (fun m hm => cs_mem hm) ht0 Y hY (cs σ) subset_rfl _ hm
    rw [if_pos hm] at this
    have c1 : (1 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := by exact_mod_cast card_complexPlaces_pos₆ (E := E)
    nlinarith
  · intro j j' hne γ hγ x t ht0 a1 a2
    obtain ⟨η, m, rfl⟩ := gam_cases d hγ
    obtain ⟨Y, hY, e1, e2⟩ := red h1 hL {j} x
    obtain ⟨v0, v1⟩ := std_ne (K := E) (N := n + 1) (k := j.val + 1) (by omega) (by omega)
    obtain ⟨w0, w1⟩ := std_ne (K := E) (N := n + 1) (k := j'.val + 1) (by omega) (by omega)
    set W := (standardFlagSubspace E (n + 1) (j'.val + 1)).map (eg η).symm.toLinearMap with hW
    have fr : finrank E W = j'.val + 1 := (LinearEquiv.finrank_map_eq _ _).trans (Ch.rk_std (by omega))
    have u0 : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at fr; omega
    have u1 : W ≠ ⊤ := fun h => by rw [h, finrank_top, Module.finrank_fin_fun] at fr; omega
    have hE : ∀ z, ht j' (eH E n (gE η m) * z) = gray (deg ((eH E n).symm z)) W := fun z => by
      unfold ht
      rw [map_mul, ContinuousMulEquiv.symm_apply_apply]
      exact grayson_rational_mul_eq_map_symm hG h1 h2 η m _ _ w0 w1
    rw [hE] at a2
    rw [hE, hE, e2 t, e1]
    rw [e1] at a2
    unfold ht at a1
    rw [e1] at a1
    have cmp := (hG E (Fin (n + 1) → E) (adelicDegreeFunction h2 Y) (adelicDegreeFunction h2 Y)).1 _ W v0 v1 u0 u1 a1 a2
    have hY' : ∀ w, Blk {j.val + 1} (Y.1.2 w).val := fun w => by rw [← cs_one]; exact hY w
    rw [cs_one, cut_one]
    exact (step hG h2 (by omega) ht0 Y hY' W u0 u1 cmp.symm).1
end ArtinGaloisProofs.CuspConditionTotallyComplex
