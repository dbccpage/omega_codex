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
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open AutomorphicCohomology.FlagLinearMap
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem sc2_eq {N : ℕ} (z : ℤ) : sc2 E (N := N) z = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ z := by
  have e : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  refine Prod.ext (Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (funext fun w => ?_)) ?_
  · have e1 : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin N)).1.2 w =
        GeneralLinearGroup.scalar (Fin N) (Units.mk0 (2 : ℂ) two_ne_zero) := by
      exact congrArg (GeneralLinearGroup.scalar (Fin N)) (Units.ext e)
    show (Units.mk0 (2 : ℂ) two_ne_zero ^ z) • (1 : GL (Fin N) ℂ) = ((AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin N)).1.2 w) ^ z
    rw [e1, ← map_zpow, LocallySymmetricDeRham.UpperTriangularParabolicGL2.scal_eq]
  · show (1 : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = ((AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin N)).2) ^ z
    have e2 : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin N)).2 = 1 := map_one (GeneralLinearGroup.scalar (Fin N))
    rw [e2, _root_.one_zpow]
theorem rk_ne {W : Submodule E (Fin (n + 1) → E)} {r : ℕ} (h : finrank E W = r) (h1 : 1 ≤ r) (h2 : r < n + 1) : W ≠ ⊥ ∧ W ≠ ⊤ := by
  constructor
  · rintro rfl
    rw [finrank_bot] at h; omega
  · rintro rfl
    rw [finrank_top, Module.finrank_fin_fun] at h; omega
theorem grayson_rational_mul_eq_map (hG : AutomorphicCohomology.GraysonHeightProperties) (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) (η : GL (Fin (n + 1)) E) (m : ℤ) (y : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))
    {W : Submodule E (Fin (n + 1) → E)} (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) :
    gray (deg (gE η m * y)) W = gray (deg y) (W.map (lq η).toLinearMap) := by
  have e : gE η m * y = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * (sc2 E m * y) := by rw [sc2_eq, mul_assoc]
  have r := rk_lq η W
  have a0 : W.map (lq η).toLinearMap ≠ ⊥ := fun h => h0 ((map_eq_bot_iff (Submodule.orderIsoMapComap (lq η))).1 h)
  have a1 : W.map (lq η).toLinearMap ≠ ⊤ := fun h => h1 ((map_eq_top_iff (Submodule.orderIsoMapComap (lq η))).1 h)
  rw [e, gray_deg_ratG_mul d1, gray_deg_sc2_mul hG d1 d2 y m _ a0 a1]
theorem rk_s (j : Fin n) : finrank E (standardFlagSubspace E (n + 1) (j.val + 1)) = j.val + 1 := Ch.rk_std (by omega)
theorem height_rational_mul_eq_grayson (hG : AutomorphicCohomology.GraysonHeightProperties) (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) (j : Fin n) (η : GL (Fin (n + 1)) E) (m : ℤ) (x : GiN E n × GfN E n) :
    ht j (eH E n (gE η m) * x) = gray (deg ((eH E n).symm x)) ((standardFlagSubspace E (n + 1) (j.val + 1)).map (lq η).toLinearMap) := by
  obtain ⟨a, b⟩ := rk_ne (rk_s (E := E) j) (by omega) (by omega)
  unfold ht
  have e : (eH E n).symm (eH E n (gE η m) * x) = gE η m * (eH E n).symm x := by
    rw [map_mul, ContinuousMulEquiv.symm_apply_apply]
  rw [e]
  exact grayson_rational_mul_eq_map hG d1 d2 η m _ a b
theorem gam_par {i : ℕ} (η : GL (Fin (n + 1)) E) (m : ℤ)
    (h : (standardFlagSubspace E (n + 1) i).map (lq η).toLinearMap = standardFlagSubspace E (n + 1) i) (c : (A0 E n).I) :
    (eH E n (gE η m)).1 c ∈ AutomorphicCohomology.parJ ℂ (n + 1) i := by
  have e := eH_gE_eq_map_mul_scalar_two_zpow (n := n) η m c
  rw [e]
  refine mul_mem ?_ (zpow_mem ?_ m)
  · obtain ⟨a, b⟩ := blockTriangular_and_inv_of_stabilizes η h
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · show AutomorphicRepresentationsGL.coE c (η.val x y) = 0
      rw [a hxy, map_zero]
    · rw [← map_inv]
      show AutomorphicRepresentationsGL.coE c ((η⁻¹).val x y) = 0
      rw [b hxy, map_zero]
  · refine ⟨?_, ?_⟩
    · exact Matrix.blockTriangular_diagonal _
    · rw [← map_inv]
      exact Matrix.blockTriangular_diagonal _
theorem czRed [LG (GiN E n)] [LG (GfN E n)] (d : LatticeDatumChoices₃ E n) (hG : AutomorphicCohomology.GraysonHeightProperties) (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) :
    (∀ (j : Fin n), ∀ γ ∈ latticeImage d.g, ∀ x, 0 < ht j x → 0 < ht j (γ * x) → ∀ i, γ.1 i ∈ AutomorphicCohomology.parJ ℂ (n + 1) (j.val + 1)) ∧
    (∀ (σ : Finset (Fin n)) T x, 0 ≤ T → (∀ j ∈ σ, ∃ γ ∈ latticeImage d.g, T < ht j (γ * x)) →
      ∃ γ ∈ latticeImage d.g, ∀ j ∈ σ, T < ht j (γ * x)) ∧
    ∀ T, ∃ Q, IsCompact Q ∧ ∀ x, (∀ (j : Fin n), ∀ γ ∈ latticeImage d.g, ht j (γ * x) ≤ T) → ∃ γ ∈ latticeImage d.g, ∃ q ∈ Q, x = γ * q := by
  refine ⟨fun j γ hγ x h1 h2 => ?_, fun σ T x hT h => ?_, fun T => ?_⟩
  · obtain ⟨η, m, rfl⟩ := gam_cases d hγ
    rw [height_rational_mul_eq_grayson hG d1 d2] at h2
    set y := (eH E n).symm x with hy
    set W := standardFlagSubspace E (n + 1) (j.val + 1) with hW
    have r0 : finrank E W = j.val + 1 := rk_s j
    have r1 : finrank E (W.map (lq η).toLinearMap) = j.val + 1 := (rk_lq η W).trans r0
    obtain ⟨a0, a1⟩ := rk_ne r0 (by omega) (by omega)
    obtain ⟨b0, b1⟩ := rk_ne r1 (by omega) (by omega)
    have e : W.map (lq η).toLinearMap = W := by
      rcases (hG E (Fin (n + 1) → E) (adelicDegreeFunction d2 y) (adelicDegreeFunction d2 y)).1 W _ a0 a1 b0 b1 h1 h2 with h | h
      · exact (Submodule.eq_of_le_of_finrank_eq h (by rw [r0, r1])).symm
      · exact Submodule.eq_of_le_of_finrank_eq h (by rw [r0, r1])
    exact fun c => gam_par η m e c
  · set y := (eH E n).symm x with hy
    have h' : ∀ j ∈ σ, ∃ η : GL (Fin (n + 1)) E, T < gray (deg y) ((standardFlagSubspace E (n + 1) (j.val + 1)).map (lq η).toLinearMap) := by
      intro j hj
      obtain ⟨γ, hγ, hT'⟩ := h j hj
      obtain ⟨η, m, rfl⟩ := gam_cases d hγ
      rw [height_rational_mul_eq_grayson hG d1 d2] at hT'
      exact ⟨η, hT'⟩
    choose! η hη using h'
    set F : Fin n → Submodule E (Fin (n + 1) → E) := fun j => (standardFlagSubspace E (n + 1) (j.val + 1)).map (lq (η j)).toLinearMap with hF
    have rF : ∀ j, finrank E (F j) = j.val + 1 := fun j => (rk_lq (η j) _).trans (rk_s j)
    obtain ⟨ζ, hζ⟩ := flag_lq σ (fun j : Fin n => j.val + 1) F (fun j _ => rF j) (fun i hi i' hi' hle => by
      obtain ⟨a0, a1⟩ := rk_ne (rF i) (by omega) (by omega)
      obtain ⟨b0, b1⟩ := rk_ne (rF i') (by omega) (by omega)
      rcases (hG E (Fin (n + 1) → E) (adelicDegreeFunction d2 y) (adelicDegreeFunction d2 y)).1 (F i) (F i') a0 a1 b0 b1
        (lt_of_le_of_lt hT (hη i hi)) (lt_of_le_of_lt hT (hη i' hi')) with h | h
      · exact h
      · refine (Submodule.eq_of_le_of_finrank_eq h ?_).ge
        rw [rF, rF]; exact le_antisymm (by
          have := Submodule.finrank_mono h
          rwa [rF, rF] at this) hle)
    refine ⟨_, gE_mem d ζ 0, fun j hj => ?_⟩
    rw [height_rational_mul_eq_grayson hG d1 d2, hζ j hj]
    exact hη j hj
  · obtain ⟨Ω, hΩ, hc⟩ := exists_set_ratG_mul_mem_of_gray_le (E := E) (N := n + 1) hG d1 d2 (by omega) T
    refine ⟨eH E n '' Ω, hΩ.image (eH E n).continuous, fun x hx => ?_⟩
    obtain ⟨η, z, hm⟩ := hc ((eH E n).symm x) fun W h0 h1 => by
      have p1 : 1 ≤ finrank E W := Nat.one_le_iff_ne_zero.2 fun h => h0 (Submodule.finrank_eq_zero.1 h)
      have p2 : finrank E W < n + 1 := by
        have := Submodule.finrank_lt h1
        rwa [Module.finrank_fin_fun] at this
      obtain ⟨ζ, hζ⟩ := flag_lq ({()} : Finset Unit) (fun _ => finrank E W) (fun _ => W) (fun _ _ => rfl) (fun _ _ _ _ _ => le_rfl)
      have e0 := hζ () (Finset.mem_singleton_self _)
      have := hx ⟨finrank E W - 1, by omega⟩ _ (gE_mem d ζ 0)
      rw [height_rational_mul_eq_grayson hG d1 d2] at this
      have e1 : finrank E W - 1 + 1 = finrank E W := by omega
      simp only [e1] at this
      rwa [e0] at this
    rw [sc2_eq, ← mul_assoc] at hm
    refine ⟨(eH E n (gE η z))⁻¹, inv_mem (gE_mem d η z), _, ⟨_, hm, rfl⟩, ?_⟩
    have e : eH E n (gE η z * (eH E n).symm x) = eH E n (gE η z) * x := by
      rw [map_mul _ (gE η z), ContinuousMulEquiv.apply_symm_apply]
    show x = (eH E n (gE η z))⁻¹ * eH E n (gE η z * (eH E n).symm x)
    rw [e, inv_mul_cancel_left]
end ArtinGaloisProofs.CuspConditionTotallyComplex
