import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.ConjugationNorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem mem_ab (v : (places k).V) : v.1 ∈ above v := Finset.mem_insert_self _ _
theorem mem_ab' (v : (places k).V) : conjOf v.1 ∈ above v :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem not_ab {v : (places k).V} {u : RamanujanSelberg.Pl k} (h : u ∉ above v) : u ≠ v.1 ∧ u ≠ conjOf v.1 := by
  simp only [above, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact h

theorem conjGLEquiv_sub_one_apply (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) {N : ℕ} (X : GL (Fin N) ((conjOf w).adicCompletion k)) (i j : Fin N) :
    ((io g w X).val - 1) i j = E g.c g.hc w ((X.val - 1) i j) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, conjGLEquiv_val_apply, map_sub, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem val_nat (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (m : ℕ) :
    Valued.v ((m : ℕ) : w.adicCompletion k) = Valued.v ((m : ℕ) : (conjOf w).adicCompletion k) := by
  rw [← map_natCast (E g.c g.hc w) m, val_E]

theorem valued_absNorm_pow_mul_conjEquiv_symm_le_one (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (a : ℕ) (x : w.adicCompletion k) (h : ‖x‖ ≤ (((LocalCorrespondence.lf w).q : ℕ) : ℝ) ^ a) :
    Valued.v ((((Ideal.absNorm w.asIdeal ^ a : ℕ)) : (conjOf w).adicCompletion k) * (E g.c g.hc w).symm x) ≤ 1 := by
  have := valued_absNorm_pow_mul_le_one (conjOf w) a ((E g.c g.hc w).symm x) (by
    rw [norm_conjEquiv_symm, ArtinGaloisProofs.g1true.absNorm_conjOf]
    exact h)
  rwa [ArtinGaloisProofs.g1true.absNorm_conjOf] at this

theorem adelicBounds_of_splitLocalBounds (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (hw : conjOf v.1 ≠ v.1)
    (Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (v.1.adicCompletion k) → ℂ) (B : ℝ) (a : ℕ)
    (y : ℕ → ℝ) (hP : SplitLocalBounds (x := LocalCorrespondence.lf v.1) Φν B a y) :
    LocalFactorBounds n g (fun s => Φν (cpt v.1 s).val) v B a y := by
  have hq : (places k).q v = Ideal.absNorm v.1.asIdeal := rfl
  have hw' : v.1 ≠ conjOf v.1 := fun e => hw e.symm
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hP
  refine ⟨fun s _ => hP1 _, fun s u hs hu => ?_, fun s hs hne => ?_, fun s hs hne r hr h1 h2 _ => ?_⟩
  · obtain ⟨hu1, hu2⟩ := hu _ (mem_ab v)
    obtain ⟨hu3, hu4⟩ := hu _ (mem_ab' v)
    rw [hq] at hu2 hu4
    show Φν (cpt v.1 (g.act s u)).val = Φν (cpt v.1 s).val
    rw [act_w, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
    apply hP2
    · exact cong_of _ _ hu1 a hu2
    · refine cong_of _ _ (io_mem_KO g _ hu3) a fun i j => ?_
      rw [conjGLEquiv_sub_one_apply, val_E, val_nat g]
      exact hu4 i j
  · obtain ⟨_, z0, hz1, hz2⟩ := hP3 _ hne
    refine ⟨mkZ g _ hw z0⁻¹, centralIdele_mul_conj_eq_one g _ hw _, fun u hu => ?_, two_fst _ _ _, fun u hu i j => ?_⟩
    · exact two_ne _ _ _ _ (not_ab hu).1 (not_ab hu).2
    · rw [hq]
      rcases Finset.mem_insert.1 hu with rfl | hu'
      · rw [localComponent_scalar_mul, Matrix.smul_apply, centralIdele_apply_eq_inv, inv_inv]
        exact valued_absNorm_pow_mul_le_one _ a _ (hz1 i j)
      · rw [Finset.mem_singleton.1 hu', localComponent_scalar_mul, Matrix.smul_apply]
        show Valued.v (_ * ((two v.1 _ _).2 (conjOf v.1) • (cpt (conjOf v.1) s).val i j)) ≤ 1
        rw [twoPlaceAdele_apply_conjOf _ hw, localComponent_conjOf_eq_of_inS g _ hs, io_symm_val_apply, smul_eq_mul, ← map_mul]
        refine valued_absNorm_pow_mul_conjEquiv_symm_le_one g _ a _ ?_
        simpa [Matrix.coe_units_inv, Units.val_inv_eq_inv_val] using hz2 i j
  · have hS : ArtinGalois.KA.lowMinor (cpt (conjOf v.1) s).val r hr =
        (E g.c g.hc _).symm (ArtinGalois.KA.lowMinor (cpt v.1 s).val⁻¹ r hr) := by
      rw [localComponent_conjOf_eq_of_inS g _ hs, io_symm_val_eq_map, Matrix.coe_units_inv]
      exact lowMinor_map (E g.c g.hc _).symm.toRingHom _ r hr
    show ∏ u ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), _ ≤ y r ∧
      (a = 0 → ∏ u ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), _ ≤ 1)
    rw [Finset.prod_pair hw', hS, norm_conjEquiv_symm]
    refine ⟨hP4 _ hne r hr h1 h2, fun ha => ?_⟩
    subst ha
    obtain ⟨_, z0, hz1, hz2⟩ := hP3 _ hne
    have A1 := lowMinor_le_one _ (((z0 : _) : v.1.adicCompletion k) • (cpt v.1 s).val)
      (fun i j => by have := hz1 i j; rwa [pow_zero] at this) r hr
    have A2 := lowMinor_le_one _ (((z0 : _) : v.1.adicCompletion k)⁻¹ • (cpt v.1 s).val⁻¹)
      (fun i j => by have := hz2 i j; rwa [pow_zero] at this) r hr
    rw [lowMinor_smul, norm_mul, norm_pow] at A1 A2
    have hz : ‖((z0 : _) : v.1.adicCompletion k)‖ ≠ 0 := norm_ne_zero_iff.2 z0.ne_zero
    calc _ = (‖((z0 : _) : v.1.adicCompletion k)‖ ^ r * ‖ArtinGalois.KA.lowMinor (cpt v.1 s).val r hr‖) *
          (‖((z0 : _) : v.1.adicCompletion k)⁻¹‖ ^ r *
            ‖ArtinGalois.KA.lowMinor (cpt v.1 s).val⁻¹ r hr‖) := by
          rw [norm_inv, inv_pow]
          field_simp
      _ ≤ 1 * 1 := mul_le_mul A1 A2 (by positivity) zero_le_one
      _ = 1 := one_mul 1

end ArtinGaloisProofs.SplitOutsideComparison
