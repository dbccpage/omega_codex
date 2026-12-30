import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.Constants

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentityComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem main : AdelicBasicFactsHold → ReductionTheory.St_right → ReductionTheory.St_trans → GodementJacquet.BandVolumeFinite → St_hpR → St_Acv → HeckeTranslatePureFormPairing → LaplaceTransformBands → RankinSelbergIntegrandIntegrable → SeriesPureFormPairing := by
  intro K _ _ _ hR hA h5p hbands h5i k _ _ _ _ m X h0 φ hφ β hB hD hV hPure hSat hβ0 g hg hcase a b
  obtain ⟨Cφ, hφb⟩ := hφ.bdd
  obtain ⟨iA, sA⟩ := Apart K hR hA h0 X hB hD hV g hg φ hφ.cont Cφ hφb a b
  obtain ⟨iB, sB⟩ := hasSum_band_series K hR h0 X hB hD g hg φ hφ.cont Cφ hφb a b
  have hsub : bd (fun h => (X.A (uh h * g) - X.B (uh h * g)) * φ h) a b =
      bd (fun h => X.A (uh h * g) * φ h) a b - bd (fun h => X.B (uh h * g) * φ h) a b := by
    unfold bd; simp only [sub_mul]; exact integral_sub iA iB
  rw [hsub, sub_eq_zero]
  have hes : β.esymm m = β.prod := by have := esymm_card β; rwa [hSat.1] at this
  have hP : ∀ h, φ (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) = β.prod * φ h := fun h => by
    have := hSat.2.2 X.ϖ hB.unif m le_rfl h
    rw [hecke_cen X.v X.ϖ φ hSat.2.1, Nat.sub_self, mul_zero, pow_zero, one_mul, hes] at this
    exact this
  have hP0 : β.prod ≠ 0 := Multiset.prod_ne_zero hβ0
  obtain ⟨C0, -, hF⟩ := hpF K hR X hB g hg.2
  have hφi : IsInvariantRationalUnipotentFromRow m φ := fun γ h _ => hφ.inv γ h
  have tA : ∀ j : ℕ, X.α ^ j * bd (fun h => hp (ep X.v X.ϖ) m j X.Φ (uh h * g) * φ h) a b =
      X.α ^ j * ((√(q X.v) ^ j : ℂ)⁻¹ * hs (fun i => β.esymm i) m j *
        bd (fun h => X.Φ (uh h * g) * φ h) (a + j * Real.log (q X.v)) (b + j * Real.log (q X.v))) := fun j => by
    rw [(h5p k m X h0 φ hφ β hB hD hPure hSat hβ0 g hg j a b).1]
  have tB : ∀ j : ℕ, bd (fun h => hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g) * φ h) a b =
      β.prod⁻¹ * (√(q X.v) ^ j * (hs (fun i => (β.map (·⁻¹)).esymm i) m j *
        bd (fun h => X.Φ (uh h * g) * φ h) (a - (j + m) * Real.log (q X.v)) (b - (j + m) * Real.log (q X.v)))) := by
    intro j
    have e1 : (fun h => hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g) * φ h) =
        fun h => β.prod⁻¹ * (hp (ep' X.v X.ϖ) m j X.Φ (uh (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * g) * φ (h * finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ))) := funext fun h => by
      rw [hP]; field_simp
    have e2 : ∀ f : G k m → ℂ, bd (fun h => β.prod⁻¹ * f h) a b = β.prod⁻¹ * bd f a b := fun f => by
      unfold bd; exact integral_const_mul _ _
    have e3 := bshift K (fun h => hp (ep' X.v X.ϖ) m j X.Φ (uh h * g) * φ h) ((hF j).2.1.mul hφ.cont).measurable
      (fun γ h hγ => by
        show hp (ep' X.v X.ϖ) m j X.Φ (uh (rat γ * h) * g) * φ (rat γ * h) = _
        have h1 : hp (ep' X.v X.ϖ) m j X.Φ (uh (rat γ * h) * g) = hp (ep' X.v X.ϖ) m j X.Φ (uh h * g) := (hF j).2.2.1 γ h hγ
        rw [h1, hφi γ h hγ]) (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) a b
    rw [e1, e2, e3, logDet_diagonal_uniformiser K X.v X.ϖ hB.unif, (h5p k m X h0 φ hφ β hB hD hPure hSat hβ0 g hg j _ _).2]
    have ea : ∀ a : ℝ, a + -(m * Real.log (q X.v)) - j * Real.log (q X.v) = a - (j + m) * Real.log (q X.v) := fun a => by ring
    rw [ea, ea, mul_assoc]
  rcases hcase with hI | ⟨hn, hz⟩
  · have zA : (fun j => X.α ^ j * bd (fun h => hp (ep X.v X.ϖ) m j X.Φ (uh h * g) * φ h) a b) = fun _ => 0 :=
      funext fun j => by rw [tA, hI]; simp
    rw [zA] at sA
    simp only [tB, hI, mul_zero] at sB
    rw [sA.unique hasSum_zero, sB.unique hasSum_zero]
  · obtain ⟨γ0, hinj, hγ0⟩ := enum β m hn hSat.1
    have hq := (K.q1 k).1 X.v
    have hq0 : 0 < q X.v := by linarith
    have hw : 0 < Real.log (q X.v) := Real.log_pos (by linarith)
    have hsq : ((√(q X.v) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hq0).ne'
    have hc0 : X.α / ((√(q X.v) : ℝ) : ℂ) ≠ 0 := div_ne_zero hB.α0 hsq
    have hmem : ∀ j, γ0 j ∈ β := fun j => by rw [← hγ0]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
    obtain ⟨-, -, HE⟩ := hbands (G k m) (qm k m m) lnd (fun h => X.Φ (uh h * g) * φ h) (Real.log (q X.v)) m
      (fun j => X.α / ((√(q X.v) : ℝ) : ℂ) * γ0 j) h0 (logDet_continuous K.ln).measurable hw
      (fun i j h => hinj (mul_left_cancel₀ hc0 h))
      (fun j => mul_ne_zero hc0 (fun h => hβ0 (h ▸ hmem j)))
      (h5i k m X φ h0 hB hD hV hφ.cont hφ.bdd g hg)
      (fun j y hy => by
        have := hz (γ0 j) (hmem j) (1 / 2 - y) (by
          rw [qs, cpow_neg_half_sub_eq_exp_mul_inv_sqrt _ hq0, ← hy]; field_simp)
        have e : (1 / 2 - y - 1 / 2 : ℂ) = -y := by ring
        rw [e] at this
        exact this) a b
    simp only [fin1 β m γ0 hγ0, fin2 β m γ0 hγ0, fin3 β m hSat.1 γ0 hγ0] at HE
    rw [← sA.tsum_eq, ← sB.tsum_eq]
    simp only [tA, tB, alg X.α _ β.prod hB.α0 hsq hP0]
    rw [tsum_mul_left]
    refine Eq.trans (tsum_congr fun j => ?_) (HE.trans ?_)
    · rw [div_pow]
      show _ = _ * _ * bd (fun h => X.Φ (uh h * g) * φ h) (a + j * Real.log (q X.v)) (b + j * Real.log (q X.v))
      rw [div_eq_mul_inv]; ring
    · congr 1
      refine tsum_congr fun j => ?_
      show _ * _ * bd (fun h => X.Φ (uh h * g) * φ h) (a - (j + m) * Real.log (q X.v)) (b - (j + m) * Real.log (q X.v)) = _
      ring

end GeneralLinearForms.Proofs₂.BandIdentityComparison
