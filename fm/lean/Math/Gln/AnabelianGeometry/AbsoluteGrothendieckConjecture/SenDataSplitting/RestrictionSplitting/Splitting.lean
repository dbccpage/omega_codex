import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.EigensectionsGenerate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GluingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.GluingToSplitting

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem idempotent_column_eq_sum_eigenvectors (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* Cp) (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hι : ∀ a, S.ι a = io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a)) (D : senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
    (N : leafBundle S L Y) (hR : leafBundleRealizesSenData D C C' N) (hN : leafBundleDecomposes N) : ∃ XX : Finset Cp,
    ∀ n : ℕ, L.n0 ≤ n → ∀ m : Fin (D.R + D.R),
      ∃ (k : ℕ) (f : Fin k → PowerSeries Cp) (y : Fin k → Cp) (u : Fin k → Fin D.R → PowerSeries Cp),
        (∀ j, IsHolomorphicOverRadius (fun a : Fin S.h → ℤ_[p] => S.be (toV p a)) ((p : ℝ) ^ n * ‖S.vr‖) (f j) ∧ y j ∈ XX ∧
          ∀ i, IsHolomorphicOverRadius (fun a : Fin S.h → ℤ_[p] => S.be (toV p a)) ((p : ℝ) ^ n * ‖S.vr‖) (u j i) ∧
            ThetaConnection (D.T.map (curveSubstitutionHom Y)) (u j) i = (1 + PowerSeries.C (y j) * PowerSeries.X) * u j i) ∧
        (fun i : Fin D.R => curveSubstitutionHom Y (senBlockIdempotent Y.sF D.T C (Fin.castAdd D.R i) m)) = ∑ j, f j • u j := by
  obtain ⟨XX, hX⟩ := exists_eq_sum_smul_eigensections N hN
  obtain ⟨-, -, eqv, he, hna, -⟩ := hR
  refine ⟨XX, fun n hn m => ?_⟩
  have hr := Y.rho_mem n
  have hw : (fun b => N.B.e (Y.rho n) b (eqv.symm m)) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) := by
    refine ⟨fun b => N.B.e_mem _ hr _ _, funext fun b => ?_⟩
    have h := congrFun (congrFun (N.B.e_idem _ hr) b) (eqv.symm m)
    rw [Matrix.mul_apply] at h
    rw [Matrix.mulVec, dotProduct]
    exact h
  obtain ⟨k, f, y, u, hu, hdec⟩ := hX _ hr _ hw
  refine ⟨k, fun j => curveSubstitutionHom Y (f j), y, fun j i => curveSubstitutionHom Y ((u j ∘ eqv.symm) (Fin.castAdd D.R i)),
    fun j => ⟨?_, (hu j).2.1, fun i => ⟨?_, ?_⟩⟩, funext fun i => ?_⟩
  · beta_reduce
    rw [curveSubstHom_apply]
    exact holR_subst hF io hio hι n hn _ (hu j).1
  · beta_reduce
    rw [curveSubstHom_apply]
    exact holR_subst hF io hio hι n hn _ ((hu j).2.2.1.1 _)
  · refine theta_eigenvector_curveSubstitutionHom D.T C C' n hn (u j ∘ eqv.symm) (fun b => (hu j).2.2.1.1 _) (y j) ?_ ?_ i
    · have h := (hu j).2.2.1.2
      rw [he _ hr, Matrix.submatrix_mulVec_equiv] at h
      funext b
      simpa using congrFun h (eqv.symm b)
    · have h := (hu j).2.2.2
      rw [hna _ hr _ (hu j).2.2.1] at h
      funext b
      simpa using congrFun h (eqv.symm b)
  · have h := congrArg (curveSubstitutionHom Y) (congrFun hdec (eqv.symm (Fin.castAdd D.R i)))
    rw [he _ hr] at h
    simpa [map_sum] using h

theorem exists_split_of_leafBundleDecomposes (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* Cp) (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hι : ∀ a, S.ι a = io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a)) (D : senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
    (N : leafBundle S L Y) (hR : leafBundleRealizesSenData D C C' N) (hN : leafBundleDecomposes N) :
    ∃ x w, Split p (fun a : Fin S.h → ℤ_[p] => S.be (toV p a)) (D.T.map (curveSubstitutionHom Y)) x w := by
  obtain ⟨XX, hX⟩ := idempotent_column_eq_sum_eigenvectors hF io hio hι D C C' N hR hN
  obtain ⟨-, -, eqv, he, -, -⟩ := hR
  refine AbsoluteGrothendieck.W71.Ch.gluing_of_discFunctionProperties hF Cp io S.h D.R _ _ (C.map (curveSubstitutionHom Y)) XX hio (be_toV_eq_sum_single io hι)
    (fun i j => ⟨?_, ?_⟩) ?_ (fun r0 => ?_)
  · rw [Matrix.map_apply, curveSubstHom_apply]
    exact hol_subst hF io hio hι Y _ fun r hr => D.T_mem r hr i j
  · rw [Matrix.map_apply, curveSubstHom_apply]
    refine hol_subst hF io hio hι Y _ fun r hr => ?_
    have h := N.B.e_mem r hr (eqv.symm (Fin.natAdd D.R i)) (eqv.symm (Fin.castAdd D.R j))
    rwa [he r hr, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, senBlockIdempotent_natAdd_castAdd] at h
  · have hr := Y.rho_mem L.n0
    have h := N.B.e_idem _ hr
    rw [he _ hr, Matrix.submatrix_mul_equiv] at h
    have h2 : senBlockIdempotent Y.sF D.T C * senBlockIdempotent Y.sF D.T C = senBlockIdempotent Y.sF D.T C := by
      refine Matrix.ext fun a b => ?_
      simpa using congrFun (congrFun h (eqv.symm a)) (eqv.symm b)
    have h3 := congrArg (curveSubstitutionHom Y).mapMatrix (one_sub_mul_eq_smul_of_idempotent _ _ _ h2)
    rw [map_mul, map_sub, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h3
    rw [h3]
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, curveSubstHom_sF,
      Matrix.map_apply]
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (r0 / ‖S.vr‖) hp1
    have hvr : 0 < ‖S.vr‖ := norm_pos_iff.2 S.baseElementNeZero
    have h1 : (p : ℝ) ^ M ≤ (p : ℝ) ^ max M L.n0 := pow_le_pow_right₀ hp1.le (le_max_left _ _)
    rw [div_lt_iff₀ hvr] at hM
    refine ⟨(p : ℝ) ^ max M L.n0 * ‖S.vr‖, hM.le.trans (mul_le_mul_of_nonneg_right h1 hvr.le), ?_⟩
    rintro v ⟨k, rfl | rfl⟩
    · have h := hX _ (le_max_right M L.n0) (Fin.castAdd D.R k)
      simp only [senBlockIdempotent_castAdd_castAdd] at h
      exact h
    · have h := hX _ (le_max_right M L.n0) (Fin.natAdd D.R k)
      have e : (fun i : Fin D.R => curveSubstitutionHom Y (senBlockIdempotent Y.sF D.T C (Fin.castAdd D.R i) (Fin.natAdd D.R k))) =
          Pi.single k PowerSeries.X := by
        funext i
        rw [senBlockIdempotent_castAdd_natAdd, Matrix.smul_apply, smul_eq_mul, map_mul, curveSubstHom_sF, Matrix.one_apply, Pi.single_apply]
        split_ifs <;> simp
      rwa [e] at h

theorem senBundleRestrictionSplitsEmb_of_discFunctionProperties (hF : FunAuxiliaryStatement p) : SenBundleRestrictionSplitsEmb p := by
  intro Fr S io hio hι _ _ L Y D C C' N hR hN
  refine ⟨levelCurve₂ Y L.n0, xi_const Y _ le_rfl, subst_curve_sF Y _ le_rfl, subst_curve_uF Y _ le_rfl,
    fun a => subst_curve_ua Y _ le_rfl _ (toV_lat a), ?_⟩
  have h := exists_split_of_leafBundleDecomposes hF io hio hι D C C' N hR hN
  have e : (⇑(curveSubstitutionHom Y) : S.PS → PowerSeries Fr.Cp) =
      fun f : S.PS => (MvPowerSeries.subst (levelCurve₂ Y L.n0) f : PowerSeries Fr.Cp) := funext curveSubstHom_apply
  rwa [e] at h

end
end AbsoluteGrothendieck.W71.Ti
